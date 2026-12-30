//! Conditions that give a program its meaning: modes, negation, termination.
//! See "Static conditions" in `docs/semantics.md`.

use std::collections::{BTreeMap, BTreeSet};

use crate::core::*;
use crate::diag::Diag;
use crate::kernel::arith::Poly;

/// Checks the program and sorts the body of each clause, so that every
/// condition comes after the ones that give a value to its inputs.
pub fn check(program: &mut Program) -> Result<(), Vec<Diag>> {
    let mut diags = Vec::new();
    recursion(program, &mut diags);
    if !diags.is_empty() {
        return Err(diags);
    }
    let modes = Modes::new(program);
    for (name, pred) in &mut program.preds {
        let inputs = pred.inputs();
        for c in &mut pred.clauses {
            let mut known = BTreeSet::new();
            // A relation that can be called to list its tuples needs an order
            // that works without its inputs. It also works with them.
            if !modes.lists_tuples(name) {
                c.head[..inputs].iter().for_each(|t| t.vars(&mut known));
            }
            // In the body only: a pattern such as `f(x + 1)` is a condition too.
            let (order, stuck) = modes.order(&c.body, &mut known);
            let place = if c.name.is_empty() {
                format!("fact {name}")
            } else {
                format!("rule {name}, case {}", c.name)
            };
            if let Some(l) = stuck.first() {
                diags.push(not_determined(&place, c, l, &known));
            } else {
                let mut all = BTreeSet::new();
                c.head.iter().for_each(|t| t.vars(&mut all));
                if let Some(v) = all.difference(&known).next() {
                    let what = describe(&c.vars, *v);
                    diags.push(
                        Diag::new(c.span, format!("{place}: nothing gives a value to {what}"))
                            .help("add a condition that determines it"),
                    );
                }
            }
            c.body = order.into_iter().map(|i| c.body[i].clone()).collect();
        }
    }
    for g in &program.givens {
        let mut known = BTreeSet::new();
        let (_, stuck) = modes.order(&g.statement.hyps, &mut known);
        let free = (0..g.statement.vars.len()).find(|v| !known.contains(v));
        if let Some(v) = free.or(stuck.first().map(|_| 0)) {
            diags.push(
                Diag::new(
                    g.span,
                    format!(
                        "given {}: the premises do not list the values of {}",
                        g.name,
                        describe(&g.statement.vars, v)
                    ),
                )
                .help("a hypothesis is checked on the data: start from an `input`"),
            );
        }
    }
    if diags.is_empty() { Ok(()) } else { Err(diags) }
}

fn describe(vars: &[Var], v: usize) -> String {
    match vars[v].name.as_str() {
        "" => "an intermediate result".into(),
        n => format!("`{n}`"),
    }
}

fn not_determined(place: &str, c: &Clause, l: &Lit, known: &BTreeSet<usize>) -> Diag {
    let mut vars: Vec<usize> = l.var_set().difference(known).copied().collect();
    vars.sort_by_key(|v| c.vars[*v].name.is_empty());
    let what = vars.first().map_or("a value".into(), |v| describe(&c.vars, *v));
    let (message, help) = match l {
        Lit::Not(p, _) => (
            format!("{place}: {what} has no value when `not {p}(...)` is checked"),
            "a negation cannot find values: add a condition that gives them",
        ),
        Lit::Atom(p, _) => (
            format!("{place}: {what} has no value when `{p}` is called"),
            "the arguments of a rule are inputs: they must be known before the call",
        ),
        _ => (
            format!("{place}: a condition does not give a single value to {what}"),
            "add a condition that determines it",
        ),
    };
    Diag::new(c.span, message).help(help)
}

// --- Modes ---

/// Tells which conditions can be evaluated, given the variables already known.
pub struct Modes {
    /// Relations that can list all their tuples, without any input.
    listable: BTreeSet<String>,
    inputs: BTreeMap<String, usize>,
}

impl Modes {
    pub fn new(program: &Program) -> Modes {
        let mut modes = Modes {
            listable: BTreeSet::new(),
            inputs: program.preds.iter().map(|(n, p)| (n.clone(), p.inputs())).collect(),
        };
        for (n, p) in &program.preds {
            if matches!(p.kind, Kind::Input | Kind::Fact) {
                modes.listable.insert(n.clone());
            }
        }
        // A rule is listable when its cases only need listable relations. A
        // recursive one is not: without its inputs, nothing would get smaller.
        let recursive = recursive(program);
        let recursive = |n: &str| recursive.contains(n);
        loop {
            let more: Vec<String> = program
                .preds
                .iter()
                .filter(|(n, p)| {
                    p.kind == Kind::Rule && !modes.listable.contains(*n) && !recursive(n)
                })
                .filter(|(_, p)| p.clauses.iter().all(|c| modes.lists(c)))
                .map(|(n, _)| n.clone())
                .collect();
            if more.is_empty() {
                return modes;
            }
            modes.listable.extend(more);
        }
    }

    /// Does a call to this relation always give plain values?
    pub fn lists_tuples(&self, pred: &str) -> bool {
        self.listable.contains(pred)
    }

    fn lists(&self, c: &Clause) -> bool {
        let mut known = BTreeSet::new();
        let (_, stuck) = self.order(&c.body, &mut known);
        stuck.is_empty() && (0..c.vars.len()).all(|v| known.contains(&v))
    }

    /// The order in which the conditions can be evaluated, and those that never
    /// can. `known` is extended with the variables they determine.
    fn order<'a>(
        &self,
        body: &'a [Lit],
        known: &mut BTreeSet<usize>,
    ) -> (Vec<usize>, Vec<&'a Lit>) {
        let mut left: Vec<usize> = (0..body.len()).collect();
        let mut order = Vec::new();
        while let Some(at) = left.iter().position(|i| self.ready(&body[*i], known)) {
            let i = left.remove(at);
            body[i].vars(known);
            order.push(i);
        }
        (order, left.into_iter().map(|i| &body[i]).collect())
    }

    /// Can this condition be evaluated now? If so, it gives a value to all its
    /// variables.
    pub fn ready(&self, l: &Lit, known: &BTreeSet<usize>) -> bool {
        let is_known = |t: &Term| {
            let mut vars = BTreeSet::new();
            t.vars(&mut vars);
            vars.is_subset(known)
        };
        match l {
            Lit::Atom(p, args) => {
                self.listable.contains(p) || args[..self.inputs[p]].iter().all(is_known)
            }
            Lit::Not(_, args) => args.iter().all(is_known),
            Lit::Eq(a, b) => is_known(a) || is_known(b),
            Lit::Ne(a, b) => is_known(a) && is_known(b),
            Lit::Cmp(op, a, b) => {
                let vars = l.var_set();
                let unknown: Vec<&usize> = vars.difference(known).collect();
                match unknown.as_slice() {
                    [] => true,
                    // One unknown, not multiplied by anything but a number.
                    [x] if *op == Cmp::Eq => {
                        let poly =
                            Poly::of(a).zip(Poly::of(b)).and_then(|(a, b)| a.add_scaled(&b, -1));
                        poly.is_some_and(|p| {
                            let with_x: Vec<_> =
                                p.terms().filter(|(m, _)| m.contains(x)).map(|(m, _)| m).collect();
                            matches!(with_x.as_slice(), [m] if m.len() == 1)
                        })
                    }
                    _ => false,
                }
            }
        }
    }
}

// --- Negation and termination ---

/// The relations that each relation calls directly.
fn calls(program: &Program) -> BTreeMap<&str, BTreeSet<&str>> {
    let callees = |p: &Pred| -> BTreeSet<&str> {
        p.clauses
            .iter()
            .flat_map(|c| &c.body)
            .filter_map(|l| match l {
                Lit::Atom(q, _) | Lit::Not(q, _) => {
                    program.preds.get_key_value(q).map(|(k, _)| k.as_str())
                }
                _ => None,
            })
            .collect()
    };
    program.preds.iter().map(|(n, p)| (n.as_str(), callees(p))).collect()
}

fn reachable<'a>(graph: &BTreeMap<&'a str, BTreeSet<&'a str>>, from: &str) -> BTreeSet<&'a str> {
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut todo: Vec<&str> = graph[from].iter().copied().collect();
    while let Some(p) = todo.pop() {
        if seen.insert(p) {
            todo.extend(&graph[p]);
        }
    }
    seen
}

/// The relations, after the ones they depend on. Those that call each other are
/// in the same group.
pub fn dependency_order(program: &Program) -> Vec<Vec<String>> {
    let graph = calls(program);
    // Relations that call each other reach the same set; otherwise, a relation
    // reaches strictly more than the ones it calls.
    let mut groups: BTreeMap<BTreeSet<&str>, Vec<String>> = BTreeMap::new();
    for name in graph.keys() {
        let mut all = reachable(&graph, name);
        all.insert(name);
        groups.entry(all).or_default().push(name.to_string());
    }
    let mut groups: Vec<_> = groups.into_iter().collect();
    groups.sort_by_key(|(all, _)| all.len());
    groups.into_iter().map(|(_, names)| names).collect()
}

/// The relations that call themselves, directly or not.
pub fn recursive(program: &Program) -> BTreeSet<String> {
    let graph = calls(program);
    let names = graph.keys().filter(|n| reachable(&graph, n).contains(*n));
    names.map(|n| n.to_string()).collect()
}

/// Chooses one input argument for each relation of the group, so that every call
/// inside the group receives a strictly smaller term than the caller had. The
/// size of that term then bounds the number of calls.
fn decreasing<'a>(
    program: &'a Program,
    group: &'a [String],
    chosen: &mut BTreeMap<&'a str, usize>,
) -> bool {
    let Some(name) = group.get(chosen.len()) else { return true };
    (0..program.preds[name].inputs()).any(|i| {
        chosen.insert(name, i);
        let fits = chosen.keys().all(|caller| {
            program.preds[*caller].clauses.iter().all(|c| {
                c.body.iter().all(|l| match l {
                    Lit::Atom(callee, args) => chosen
                        .get(callee.as_str())
                        .is_none_or(|j| args[*j].strictly_inside(&c.head[chosen[caller]])),
                    _ => true,
                })
            })
        });
        let found = fits && decreasing(program, group, chosen);
        if !found {
            chosen.remove(name.as_str());
        }
        found
    })
}

fn recursion(program: &Program, diags: &mut Vec<Diag>) {
    let graph = calls(program);
    for (name, pred) in &program.preds {
        for c in &pred.clauses {
            for l in &c.body {
                let Lit::Not(q, _) = l else { continue };
                if q == name || reachable(&graph, q).contains(name.as_str()) {
                    diags.push(
                        Diag::new(
                            c.span,
                            format!(
                                "rule {name}, case {}: `{name}` depends on its own negation",
                                c.name
                            ),
                        )
                        .help(format!(
                            "`not {q}(...)` needs `{q}` to be complete before `{name}` starts"
                        )),
                    );
                }
            }
        }
    }
    if !diags.is_empty() {
        return;
    }
    let recursive = recursive(program);
    for group in dependency_order(program) {
        if !recursive.contains(&group[0]) || decreasing(program, &group, &mut BTreeMap::new()) {
            continue;
        }
        let name = &group[0];
        let others: Vec<String> = group[1..].iter().map(|n| format!("`{n}`")).collect();
        let through = match others.len() {
            0 => String::new(),
            _ => format!(" through {}", others.join(", ")),
        };
        let message = format!("rule {name}: cannot show that the recursion{through} stops");
        diags.push(Diag::new(program.preds[name].span, message).help(
            "one argument must get smaller at each call: take a value apart in the conclusion, \
             such as `[x, ..rest]`, and make the call on one of its parts",
        ));
    }
}
