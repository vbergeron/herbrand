//! Shows the facts and the goal with the names of the user. A variable without a
//! name is written as what it stands for: `n - 2`, `total(r)` or `l.qty`.

use std::collections::{BTreeSet, HashMap};

use super::{Node, Runner};
use crate::core::*;
use crate::kernel::Measure;
use crate::kernel::arith::Poly;
use crate::linear;
use crate::search::isolate;

pub(super) struct View<'a> {
    program: &'a Program,
    texts: HashMap<usize, String>,
    values: HashMap<usize, Expr>,
    /// The facts that only say what a variable stands for.
    definitions: Vec<Lit>,
}

impl View<'_> {
    pub(super) fn knows(&self, v: usize) -> bool {
        self.texts.contains_key(&v) || self.values.contains_key(&v)
    }

    fn name(&self, v: usize) -> String {
        match (self.texts.get(&v), self.values.get(&v)) {
            (Some(text), _) => text.clone(),
            (None, Some(e)) => self.program.show_expr(e, false, &|v| self.name(v)),
            _ => "_".into(),
        }
    }

    fn term(&self, t: &Term) -> String {
        self.program.show(t, &|v| self.name(v))
    }

    fn lit(&self, l: &Lit) -> String {
        let l = match l {
            Lit::Cmp(op, a, b) => Lit::Cmp(*op, self.expand(a), self.expand(b)),
            _ => l.clone(),
        };
        self.program.show_lit(&l, &|v| self.name(v))
    }

    fn expand(&self, e: &Expr) -> Expr {
        match e {
            Expr::Term(Term::Var(v)) => match (self.texts.get(v), self.values.get(v)) {
                (None, Some(value)) => value.clone(),
                _ => e.clone(),
            },
            Expr::Term(_) => e.clone(),
            Expr::Bin(op, a, b) => {
                Expr::Bin(*op, Box::new(self.expand(a)), Box::new(self.expand(b)))
            }
        }
    }

    /// Finds what more variables stand for, until nothing changes.
    fn define(&mut self, literals: &[Lit]) {
        loop {
            let before = self.definitions.len();
            for l in literals {
                let unknown: Vec<usize> =
                    l.var_set().into_iter().filter(|v| !self.knows(*v)).collect();
                let [v] = unknown[..] else { continue };
                match l {
                    Lit::Atom(p, args)
                        if self.program.preds[p].promise != Promise::None
                            && args.last() == Some(&Term::Var(v)) =>
                    {
                        let n = args.len() - 1;
                        let mut inputs = BTreeSet::new();
                        args[..n].iter().for_each(|a| a.vars(&mut inputs));
                        if inputs.contains(&v) {
                            continue;
                        }
                        let text = self.lit(&Lit::Atom(p.clone(), args[..n].to_vec()));
                        // Not yet known to be equal: each result needs a name of its own.
                        if self.texts.values().any(|t| *t == text) {
                            continue;
                        }
                        self.texts.insert(v, text);
                    }
                    Lit::Cmp(Cmp::Eq, a, b) => {
                        let value = isolate(a, b, v).map(|e| self.expand(&e));
                        let Some(value) = value.as_ref().and_then(Poly::of) else { continue };
                        self.values.insert(v, tidy(&value));
                    }
                    _ => continue,
                }
                self.definitions.push(l.clone());
            }
            if self.definitions.len() == before {
                return;
            }
        }
    }
}

/// A sum written with the constant last, and without negative factors.
fn tidy(p: &Poly) -> Expr {
    let bin = |op, a, b| Expr::Bin(op, Box::new(a), Box::new(b));
    let mut parts: Vec<(i128, Expr)> = Vec::new();
    for (m, k) in p.terms() {
        let product = m.iter().map(|v| Expr::var(*v)).reduce(|a, b| bin(Arith::Mul, a, b));
        parts.push(match product {
            None => (k, Expr::int(k.abs())),
            Some(p) if k.abs() == 1 => (k, p),
            Some(p) => (k, bin(Arith::Mul, Expr::int(k.abs()), p)),
        });
    }
    // The constant comes first in a polynomial.
    if p.terms().next().is_some_and(|(m, _)| m.is_empty()) {
        parts.rotate_left(1);
    }
    let first = parts.iter().position(|(k, _)| *k > 0);
    let mut sum = match first {
        Some(i) => parts.remove(i).1,
        None => Expr::int(0),
    };
    for (k, e) in parts {
        sum = bin(if k > 0 { Arith::Add } else { Arith::Sub }, sum, e);
    }
    sum
}

impl<'a> Runner<'a> {
    pub(super) fn view(&self, node: &Node) -> View<'a> {
        self.view_with(node, &[])
    }

    /// `more` are literals that may define some variables too.
    fn view_with(&self, node: &Node, more: &[Lit]) -> View<'a> {
        let program = self.program();
        let mut view =
            View { program, texts: HashMap::new(), values: HashMap::new(), definitions: vec![] };
        for (name, t) in &node.names {
            if let Term::Var(v) = t {
                view.texts.entry(*v).or_insert_with(|| name.clone());
            }
        }
        let mut fields: Vec<(String, &Term)> =
            node.names.iter().map(|(n, t)| (n.clone(), t)).collect();
        while let Some((path, t)) = fields.pop() {
            let Term::Con(c, args) = t else { continue };
            let Some(TypeDef::Record(declared)) = program.types.get(c) else { continue };
            for ((f, _), a) in declared.fields.iter().zip(args) {
                let path = format!("{path}.{f}");
                if let Term::Var(v) = a {
                    view.texts.entry(*v).or_insert_with(|| path.clone());
                }
                fields.push((path, a));
            }
        }
        view.define(node.sequent.hyps());
        view.define(more);
        view.define(node.sequent.goals());
        view
    }

    pub(super) fn show_term(&self, node: &Node, t: &Term) -> String {
        format!("`{}`", self.view(node).term(t))
    }

    pub(super) fn show_call(&self, node: &Node, p: &str, inputs: &[Term]) -> String {
        self.quote(node, &Lit::Atom(p.into(), inputs.to_vec()))
    }

    pub(super) fn quote(&self, node: &Node, l: &Lit) -> String {
        self.quote_with(node, l, &[])
    }

    pub(super) fn quote_with(&self, node: &Node, l: &Lit, more: &[Lit]) -> String {
        format!("`{}`", self.view_with(node, more).lit(l))
    }

    /// Gives a name to the variables that are still unknown to the user.
    pub(super) fn name_rest(&self, node: &mut Node) {
        loop {
            let view = self.view(node);
            let mut vars = BTreeSet::new();
            let s = &node.sequent;
            s.hyps().iter().chain(s.goals()).for_each(|l| l.vars(&mut vars));
            let Some(v) = vars.into_iter().find(|v| node.known(*v) && !view.knows(*v)) else {
                return;
            };
            let free = |n: &String| !node.names.contains_key(n);
            let name = (1..).map(|i| format!("x{i}")).find(free).expect("endless");
            node.names.insert(name, Term::Var(v));
        }
    }

    /// The facts and the goal, one per line.
    pub(super) fn show(&self, node: &Node) -> String {
        let s = &node.sequent;
        let view = self.view(node);
        let trivial = |l: &Lit| match l {
            Lit::Atom(..) => view.program.goes_without_saying(l),
            Lit::Eq(a, b) => a == b,
            Lit::Cmp(_, a, b) => {
                // A false one is the reason why the branch is impossible.
                l.var_set().is_empty() && linear::stated(&[], l, &Some).is_some()
                    || Poly::of(a).is_some() && Poly::of(a) == Poly::of(b)
            }
            _ => false,
        };
        let mut facts: Vec<String> = Vec::new();
        for (i, h) in s.hyps().iter().enumerate() {
            if trivial(h) || view.definitions.contains(h) {
                continue;
            }
            let mut text = view.lit(h);
            if s.is_below(i) {
                text += "      (smaller)";
            }
            if !facts.contains(&text) {
                facts.push(text);
            }
        }
        if let Some((Measure::Data(_) | Measure::Int(_), bound)) = s.induction()
            && !matches!(bound, Term::Con(_, args) if args.is_empty())
        {
            let name = &self.law.name;
            facts.push(format!("`{name}` for anything smaller than {}", view.term(bound)));
        }
        if facts.is_empty() {
            facts.push("nothing".into());
        }
        let goals = |all: bool| -> Vec<String> {
            let shown = |l: &&Lit| all || !view.definitions.contains(l);
            let text = |l: &Lit| match l {
                Lit::Atom(p, args) if view.definitions.contains(l) => {
                    let call = Lit::Atom(p.clone(), args[..args.len() - 1].to_vec());
                    format!("{} has a result", view.lit(&call))
                }
                _ => view.lit(l),
            };
            s.goals().iter().filter(shown).map(text).collect()
        };
        let mut goal = match goals(false) {
            shown if shown.is_empty() => goals(true),
            shown => shown,
        };
        // An argument outside of the type that a relation expects: this is a goal too.
        for l in s.ex_types() {
            let Lit::Cmp(op, Expr::Term(Term::Var(v)), zero) = l else { continue };
            let Some(value) = view.values.get(v) else { continue };
            let l = Lit::Cmp(*op, view.expand(value), zero.clone());
            let open = l.var_set().iter().any(|v| !node.known(*v));
            if !open && linear::entails(s.hyps(), &l).is_none() {
                goal.push(view.lit(&l));
            }
        }
        format!("facts\n  {}\ngoal\n  {}", facts.join("\n  "), goal.join("\n  "))
    }
}
