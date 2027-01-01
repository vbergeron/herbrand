//! A reference evaluator, and a search for counterexamples in small worlds.
//!
//! It computes directly on the core language, so it can contradict both the
//! prover and the Prolog produced by the emitter.

use std::collections::{BTreeMap, BTreeSet};

use crate::core::*;
use crate::kernel::arith::Poly;
use crate::relation::{Relation, agrees};
use crate::statics::{Modes, recursive};

/// The tuples of each `input`.
pub type World = BTreeMap<String, Relation>;
pub type Values = BTreeMap<usize, Term>;
/// A tuple where some arguments are not known.
pub type Pattern = Vec<Option<Term>>;
pub type Touched = BTreeMap<String, BTreeSet<Pattern>>;

/// The evaluation could not be completed: overflow, or too much work.
#[derive(Debug)]
pub struct GaveUp;
type Res<T> = Result<T, GaveUp>;

pub struct Evaluator<'a> {
    program: &'a Program,
    modes: Modes,
}

/// Limits the work of one evaluation.
type Fuel = std::cell::Cell<usize>;

impl<'a> Evaluator<'a> {
    pub fn new(program: &'a Program) -> Self {
        Evaluator { program, modes: Modes::new(program) }
    }

    /// The tuples of a relation that agree with the arguments given.
    pub fn call(&self, world: &World, pred: &str, args: &[Option<Term>]) -> Res<Vec<Vec<Term>>> {
        self.tuples(world, pred, args, &Fuel::new(20_000))
    }

    /// The same, without a limit: for data that is there, and not for a search.
    pub fn call_all(
        &self,
        world: &World,
        pred: &str,
        args: &[Option<Term>],
    ) -> Res<Vec<Vec<Term>>> {
        self.tuples(world, pred, args, &Fuel::new(usize::MAX))
    }

    fn tuples(
        &self,
        world: &World,
        pred: &str,
        args: &[Option<Term>],
        fuel: &Fuel,
    ) -> Res<Vec<Vec<Term>>> {
        fuel.set(fuel.get().checked_sub(1).ok_or(GaveUp)?);
        let p = &self.program.preds[pred];
        let mut out: Vec<Vec<Term>> = Vec::new();
        let mut seen = BTreeSet::new();
        if p.kind == Kind::Input {
            let table = world.get(pred).into_iter();
            return Ok(table.flat_map(|t| t.agreeing(args)).cloned().collect());
        }
        for c in &p.clauses {
            let mut values = Values::new();
            let head = c.head.iter().zip(args);
            if !head.into_iter().all(|(h, a)| a.as_ref().is_none_or(|a| matches(h, a, &mut values)))
            {
                continue;
            }
            for v in self.solve(world, &c.conditions(), values, fuel)? {
                let tuple: Option<Vec<Term>> = c.head.iter().map(|h| value(h, &v)).collect();
                let tuple = tuple.expect("the static checks give a value to each argument");
                if agrees(args, &tuple) && seen.insert(tuple.clone()) {
                    out.push(tuple);
                }
            }
        }
        Ok(out)
    }

    /// All the ways to satisfy the conditions.
    fn solve(&self, world: &World, body: &[Lit], values: Values, fuel: &Fuel) -> Res<Vec<Values>> {
        if body.is_empty() {
            return Ok(vec![values]);
        }
        let known: BTreeSet<usize> = values.keys().copied().collect();
        let i = self.modes.next(body, &known).ok_or(GaveUp)?;
        let mut rest = body.to_vec();
        let l = rest.remove(i);
        let mut out = Vec::new();
        for v in self.literal(world, &l, values, fuel)? {
            out.extend(self.solve(world, &rest, v, fuel)?);
        }
        Ok(out)
    }

    /// Evaluates one condition that is ready.
    fn literal(&self, world: &World, l: &Lit, mut values: Values, fuel: &Fuel) -> Res<Vec<Values>> {
        let keep = |ok: bool, values: Values| Ok(if ok { vec![values] } else { vec![] });
        match l {
            Lit::Atom(p, args) => {
                let given: Vec<Option<Term>> = args.iter().map(|a| value(a, &values)).collect();
                let mut out = Vec::new();
                for t in self.tuples(world, p, &given, fuel)? {
                    let mut v = values.clone();
                    if args.iter().zip(&t).all(|(a, t)| matches(a, t, &mut v)) {
                        out.push(v);
                    }
                }
                Ok(out)
            }
            Lit::Not(p, args) => {
                let given: Vec<Option<Term>> = args.iter().map(|a| value(a, &values)).collect();
                keep(self.tuples(world, p, &given, fuel)?.is_empty(), values)
            }
            Lit::Eq(a, b) => {
                let ok = match (value(a, &values), value(b, &values)) {
                    (Some(a), _) => matches(b, &a, &mut values),
                    (_, Some(b)) => matches(a, &b, &mut values),
                    _ => return Err(GaveUp),
                };
                keep(ok, values)
            }
            Lit::Ne(a, b) => keep(value(a, &values) != value(b, &values), values),
            Lit::Cmp(op, a, b) => {
                let f = |v: usize| values.get(&v).cloned().unwrap_or(Term::Var(v));
                let left = Poly::of(&a.map(&f)).ok_or(GaveUp)?;
                let poly =
                    left.add_scaled(&Poly::of(&b.map(&f)).ok_or(GaveUp)?, -1).ok_or(GaveUp)?;
                if let Some(d) = poly.as_constant() {
                    let ok = match op {
                        Cmp::Eq => d == 0,
                        Cmp::Ne => d != 0,
                        Cmp::Lt => d < 0,
                        Cmp::Le => d <= 0,
                        Cmp::Gt => d > 0,
                        Cmp::Ge => d >= 0,
                    };
                    return keep(ok, values);
                }
                // One unknown is left: k * x + c = 0.
                let x = poly.vars().into_iter().next().ok_or(GaveUp)?;
                let (mut k, mut c) = (0, 0);
                for (m, n) in poly.terms() {
                    if m.is_empty() { c = n } else { k = n }
                }
                let divisible = c % k == 0;
                values.insert(x, Term::Int(-(c / k)));
                keep(divisible, values)
            }
        }
    }

    // --- Counterexamples ---

    /// Looks for a world and values that satisfy the hypotheses but not the
    /// conclusion. Finding nothing proves nothing.
    pub fn counterexample(&self, s: &Statement) -> Option<Counterexample> {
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
        // Rules that compute a lot would otherwise take minutes.
        let mut left: usize = 1_000_000;
        for round in 0..6_000 {
            if left == 0 {
                break;
            }
            // Small worlds first: they make better explanations.
            let mut sample = Gen {
                program: self.program,
                numbers: &numbers,
                random: &mut random,
                size: 1 + (round / 1_000).min(2),
            };
            let world = sample.world(&inputs, round / 600);
            if let Ok(true) = self.is_world(&world) {
                let calls = left.min(20_000);
                let fuel = Fuel::new(calls);
                if let Ok(Some(values)) = self.violation(&world, s, &mut sample, &fuel) {
                    return Some(Counterexample { values, world });
                }
                left -= calls - fuel.get();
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

    /// Can some small world satisfy every `given`?
    pub fn has_world(&self) -> bool {
        let numbers: Vec<i128> = (-3..=10).collect();
        let mut random = Random(0x2545_f491_4f6c_dd1d);
        let preds = self.program.preds.iter();
        let inputs = preds.filter(|(_, p)| p.kind == Kind::Input).map(|(n, _)| n.clone()).collect();
        let empty = World::new();
        matches!(self.is_world(&empty), Ok(true))
            || (0..5_000).any(|round| {
                let (program, numbers) = (self.program, numbers.as_slice());
                let mut sample = Gen { program, numbers, random: &mut random, size: 2 };
                let world = sample.world(&inputs, round / 500);
                matches!(self.is_world(&world), Ok(true))
            })
    }

    /// Does the data satisfy every `given`?
    pub fn is_world(&self, world: &World) -> Res<bool> {
        for g in &self.program.givens {
            if self.broken(world, &g.statement, 20_000)?.is_some() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Values for which a `given` does not hold, using at most this many calls.
    pub fn broken(&self, world: &World, given: &Statement, calls: usize) -> Res<Option<Values>> {
        let fuel = Fuel::new(calls);
        let goals = given.all_goals();
        for v in self.solve(world, &given.all_hyps(), Values::new(), &fuel)? {
            if self.solve(world, &goals, v.clone(), &fuel)?.is_empty() {
                return Ok(Some(v));
            }
        }
        Ok(None)
    }

    /// The tuples whose presence may have changed in each relation, when these tuples of the
    /// inputs were added or removed. An unknown argument stands for every value.
    ///
    /// This can contain too much, never too little: the other conditions of a rule are not
    /// looked at.
    pub fn touched(&self, changed: &World) -> Touched {
        let recursive = recursive(self.program);
        let mut all = Touched::new();
        let mut left: Vec<(String, Pattern)> = Vec::new();
        for (name, tuples) in changed {
            left.extend(
                tuples.iter().map(|t| (name.clone(), t.iter().cloned().map(Some).collect())),
            );
        }
        while let Some((name, tuple)) = left.pop() {
            let known = all.entry(name.clone()).or_default();
            // Everything is already there.
            if known.contains(&vec![None; tuple.len()]) || !known.insert(tuple.clone()) {
                continue;
            }
            for (caller, pred) in &self.program.preds {
                for (clause, l) in
                    pred.clauses.iter().flat_map(|c| c.body.iter().map(move |l| (c, l)))
                {
                    let Some(values) = agree(l, &name, &tuple) else { continue };
                    // A rule that calls itself could build larger and larger tuples.
                    let head = clause.head.iter();
                    let pattern = match recursive.contains(caller) {
                        true => head.map(|_| None).collect(),
                        false => head.map(|h| value(h, &values)).collect(),
                    };
                    left.push((caller.clone(), pattern));
                }
            }
        }
        all
    }

    /// Like [`Evaluator::broken`], when the `given` held before the change that touched
    /// these tuples. If it no longer holds, then one of its conditions became true or its
    /// conclusion became false, for a tuple that was touched: only these are tried.
    pub fn broken_by(
        &self,
        world: &World,
        given: &Statement,
        touched: &Touched,
        calls: usize,
    ) -> Res<Option<Values>> {
        let fuel = Fuel::new(calls);
        let (hyps, goals) = (given.all_hyps(), given.all_goals());
        let mut tried = BTreeSet::new();
        for l in hyps.iter().chain(&goals) {
            let Some(name) = relation(l) else { continue };
            for tuple in touched.get(&name).into_iter().flatten() {
                let Some(mut values) = agree(l, &name, tuple) else { continue };
                // What exists for the conclusion may now be something else.
                values.retain(|v, _| *v < given.vars.len());
                if !tried.insert(values.clone()) {
                    continue;
                }
                for v in self.solve(world, &hyps, values, &fuel)? {
                    if self.solve(world, &goals, v.clone(), &fuel)?.is_empty() {
                        return Ok(Some(v));
                    }
                }
            }
        }
        Ok(None)
    }

    fn violation(
        &self,
        world: &World,
        s: &Statement,
        sample: &mut Gen,
        fuel: &Fuel,
    ) -> Res<Option<Values>> {
        let mut left = s.all_hyps();
        let mut solutions = vec![Values::new()];
        loop {
            let Some(first) = solutions.first() else { return Ok(None) };
            let known: BTreeSet<usize> = first.keys().copied().collect();
            if let Some(i) = self.modes.next(&left, &known) {
                let l = left.remove(i);
                let mut next = Vec::new();
                for v in solutions {
                    next.extend(self.literal(world, &l, v, fuel)?);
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
            if self.solve(world, &goals, v.clone(), fuel)?.is_empty() {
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

fn relation(l: &Lit) -> Option<String> {
    match l {
        Lit::Atom(p, _) | Lit::Not(p, _) => Some(p.clone()),
        _ => None,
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

/// Matches a pattern with a value, giving values to its unknown variables.
/// The values of the variables when this condition is about this tuple. `None` if it cannot
/// be.
fn agree(l: &Lit, name: &str, tuple: &Pattern) -> Option<Values> {
    let (Lit::Atom(p, args) | Lit::Not(p, args)) = l else { return None };
    let mut values = Values::new();
    let same =
        |(a, t): (&Term, &Option<Term>)| t.as_ref().is_none_or(|t| matches(a, t, &mut values));
    (p == name && args.iter().zip(tuple).all(same)).then_some(values)
}

fn matches(pattern: &Term, t: &Term, values: &mut Values) -> bool {
    match (pattern, t) {
        (Term::Var(v), _) => match values.get(v) {
            Some(old) => old == t,
            None => {
                values.insert(*v, t.clone());
                true
            }
        },
        (Term::Con(c, xs), Term::Con(d, ys)) => {
            c == d && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| matches(x, y, values))
        }
        _ => pattern == t,
    }
}

/// `None` if a variable has no value yet.
fn value(t: &Term, values: &Values) -> Option<Term> {
    match t {
        Term::Var(v) => values.get(v).cloned(),
        Term::Int(_) => Some(t.clone()),
        Term::Con(c, args) => Some(Term::Con(
            c.clone(),
            args.iter().map(|a| value(a, values)).collect::<Option<_>>()?,
        )),
    }
}

/// A small generator with a fixed seed: the same program always gives the same
/// answers.
pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % n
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
                    let (c, args) = &cs[self.random.below(cs.len())];
                    Term::Con(c.clone(), args.iter().map(|t| self.value(t, depth)).collect())
                }
            },
            Ty::Unknown(_) => unreachable!("types are known after the type checker"),
        }
    }
}

pub fn lower_first(s: &str) -> String {
    s[..1].to_ascii_lowercase() + &s[1..]
}
