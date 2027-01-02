//! Small random worlds, and a search for a counterexample in them.
//!
//! Herbrand does not do this: it proves, or says what is left to prove. The tests use it to
//! check that nothing false is proved, and that an example which is said to be false is.
#![allow(dead_code)]

use std::collections::BTreeSet;

use herbrand::core::*;
use herbrand::eval::{Evaluator, GaveUp, Random, Values, World, lower_first};
use herbrand::statics::Modes;

const CALLS: usize = 20_000;

struct Search<'a> {
    program: &'a Program,
    evaluator: Evaluator<'a>,
    modes: Modes,
}

/// Looks for a world and values that satisfy the hypotheses but not the conclusion. Finding
/// nothing proves nothing.
pub fn counterexample(program: &Program, s: &Statement) -> Option<Counterexample> {
    let (evaluator, modes) = (Evaluator::new(program), Modes::new(program));
    Search { program, evaluator, modes }.counterexample(s)
}

impl Search<'_> {
    fn counterexample(&self, s: &Statement) -> Option<Counterexample> {
        let mut random = Random(0x2545_f491_4f6c_dd1d);
        let mut lits: Vec<&Lit> = s.hyps.iter().chain(&s.goals).collect();
        let preds = self.program.preds.values();
        lits.extend(preds.flat_map(|p| &p.clauses).flat_map(|c| &c.body));
        let mut numbers = BTreeSet::from([0, 1, 2]);
        for c in self.program.preds.values().flat_map(|p| &p.clauses) {
            constants(&Lit::Atom(String::new(), c.head.clone()), &mut numbers);
        }
        lits.iter().for_each(|l| constants(l, &mut numbers));
        let near: BTreeSet<i128> = numbers.iter().flat_map(|n| [n - 1, *n, n + 1]).collect();
        let mut numbers: Vec<i128> = near.iter().copied().collect();
        // The product of two negative numbers is often forgotten.
        numbers.extend(near.iter().map(|n| -n).filter(|n| !near.contains(n)));
        let inputs = self.relevant_inputs(s);
        for round in 0..6_000 {
            // Small worlds first: they make better explanations.
            let mut sample = Gen {
                program: self.program,
                numbers: &numbers,
                random: &mut random,
                size: 1 + (round / 1_000).min(2),
            };
            let world = sample.world(&inputs, round / 600);
            if let Ok(true) = self.evaluator.is_world(&world)
                && let Ok(Some(values)) = self.violation(&world, s, &mut sample)
            {
                return Some(Counterexample { values, world });
            }
        }
        None
    }

    /// The inputs that the statement depends on, directly or through a `given`.
    fn relevant_inputs(&self, s: &Statement) -> BTreeSet<String> {
        let preds = |lits: &mut dyn Iterator<Item = &Lit>| {
            let mut seen = BTreeSet::new();
            let mut todo: Vec<String> = lits.filter_map(relation).collect();
            while let Some(p) = todo.pop() {
                if seen.insert(p.clone()) {
                    let body = self.program.preds[&p].clauses.iter().flat_map(|c| &c.body);
                    todo.extend(body.filter_map(relation));
                }
            }
            seen
        };
        let of = |s: &Statement| preds(&mut s.hyps.iter().chain(&s.goals));
        let mut all = of(s);
        loop {
            let before = all.len();
            for g in &self.program.givens {
                let linked = of(&g.statement);
                if !linked.is_disjoint(&all) {
                    all.extend(linked);
                }
            }
            if all.len() == before {
                all.retain(|p| self.program.preds[p].kind == Kind::Input);
                return all;
            }
        }
    }

    fn violation(
        &self,
        world: &World,
        s: &Statement,
        sample: &mut Gen,
    ) -> Result<Option<Values>, GaveUp> {
        let mut left = s.all_hyps();
        let mut solutions = vec![Values::new()];
        loop {
            let Some(first) = solutions.first() else { return Ok(None) };
            let known: BTreeSet<usize> = first.keys().copied().collect();
            if let Some(i) = self.modes.next(&left, &known) {
                let l = left.remove(i);
                let mut next = Vec::new();
                for v in solutions {
                    next.extend(self.evaluator.solutions(
                        world,
                        std::slice::from_ref(&l),
                        v,
                        CALLS,
                    )?);
                }
                next.truncate(50);
                solutions = next;
            } else if let Some(v) = (0..s.vars.len()).find(|v| !known.contains(v)) {
                // Nothing determines this variable: pick a value.
                for values in &mut solutions {
                    values.insert(v, sample.value(&s.vars[v].ty, 0));
                }
            } else {
                break;
            }
        }
        let goals = s.all_goals();
        for v in solutions {
            if self.evaluator.solutions(world, &goals, v.clone(), CALLS)?.is_empty() {
                return Ok(Some(v));
            }
        }
        Ok(None)
    }
}

#[derive(Debug)]
pub struct Counterexample {
    pub values: Values,
    pub world: World,
}

impl Counterexample {
    /// Such as `c = person1, when client(person1, Vip)`.
    pub fn show(&self, program: &Program, s: &Statement) -> String {
        let show = |t: &Term| program.show(t, &|_| "_".into());
        let values: Vec<String> = self
            .values
            .iter()
            .filter(|(v, _)| **v < s.vars.len() && !s.vars[**v].name.is_empty())
            .map(|(v, t)| format!("{} = {}", s.vars[*v].name, show(t)))
            .collect();
        let tuples: Vec<String> = self
            .world
            .iter()
            .flat_map(|(p, ts)| ts.iter().map(move |t| (p, t)))
            .map(|(p, t)| format!("{p}({})", t.iter().map(show).collect::<Vec<_>>().join(", ")))
            .collect();
        let mut out = values.join(", ");
        if self.world.is_empty() {
            return out;
        }
        if !out.is_empty() {
            out += ", ";
        }
        if tuples.is_empty() {
            out + "with no data"
        } else {
            out + "with the data " + &tuples.join(", ")
        }
    }
}

fn constants(l: &Lit, out: &mut BTreeSet<i128>) {
    fn term(t: &Term, out: &mut BTreeSet<i128>) {
        match t {
            Term::Int(n) if n.unsigned_abs() < 1_000_000 => {
                out.insert(*n);
            }
            Term::Con(_, args) => args.iter().for_each(|a| term(a, out)),
            _ => {}
        }
    }
    fn expr(e: &Expr, out: &mut BTreeSet<i128>) {
        match e {
            Expr::Term(t) => term(t, out),
            Expr::Bin(_, a, b) => {
                expr(a, out);
                expr(b, out);
            }
        }
    }
    match l {
        Lit::Atom(_, a) | Lit::Not(_, a) => a.iter().for_each(|t| term(t, out)),
        Lit::Eq(a, b) | Lit::Ne(a, b) => {
            term(a, out);
            term(b, out);
        }
        Lit::Cmp(_, a, b) => {
            expr(a, out);
            expr(b, out);
        }
    }
}

fn relation(l: &Lit) -> Option<String> {
    match l {
        Lit::Atom(p, _) | Lit::Not(p, _) => Some(p.clone()),
        _ => None,
    }
}

/// Produces random values and worlds.
pub struct Gen<'a> {
    pub program: &'a Program,
    pub numbers: &'a [i128],
    pub random: &'a mut Random,
    /// Longest list, and number of values of each `symbol`.
    pub size: usize,
}

impl Gen<'_> {
    /// Random data for these inputs, with at most `most + 1` tuples each.
    pub fn world(&mut self, inputs: &BTreeSet<String>, most: usize) -> World {
        inputs
            .iter()
            .map(|n| {
                let p = &self.program.preds[n];
                let count = self.random.below(2 + most.min(2));
                let mut tuples: Vec<Vec<Term>> = Vec::new();
                for _ in 0..count {
                    let t = p.params.iter().map(|v| self.value(&v.ty, 0)).collect();
                    if !tuples.contains(&t) {
                        tuples.push(t);
                    }
                }
                (n.clone(), tuples.into_iter().collect())
            })
            .collect()
    }

    pub fn value(&mut self, ty: &Ty, depth: usize) -> Term {
        match ty {
            Ty::Int => Term::Int(self.numbers[self.random.below(self.numbers.len())]),
            Ty::Nat => {
                let some: Vec<i128> = self.numbers.iter().copied().filter(|n| *n >= 0).collect();
                Term::Int(some[self.random.below(some.len())])
            }
            Ty::List(item) => {
                let longest = self.size.saturating_sub(depth);
                let n = self.random.below(longest + 1);
                (0..n).fold(Term::Con(NIL.into(), vec![]), |rest, _| {
                    Term::Con(CONS.into(), vec![self.value(item, depth + 1), rest])
                })
            }
            Ty::Named(n) => match self.program.constructors(ty) {
                None => {
                    let i = 1 + self.random.below(self.size.min(2));
                    Term::Con(format!("{}{i}", lower_first(n)), vec![])
                }
                Some(cs) => {
                    let (c, types) = &cs[self.random.below(cs.len())];
                    let program = self.program;
                    let good = |args: &Vec<Term>| program.broken(c, args).is_none();
                    let args = || types.iter().map(|t| self.value(t, depth)).collect();
                    let found = std::iter::repeat_with(args).take(1000).find(good);
                    Term::Con(c.clone(), found.expect("some values satisfy the conditions"))
                }
            },
            Ty::Unknown(_) => unreachable!("types are known after the type checker"),
        }
    }
}
