//! Finds arithmetic certificates: see [`eliminate`]. Not trusted: the kernel checks each of them.

mod equations;
mod fraction;
mod simplex;

use std::borrow::Cow;
use std::collections::BTreeSet;

use crate::core::{Cmp, Lit};
use crate::kernel::Evidence;
use crate::kernel::arith::{
    Certificate, Constraint, Monomial, Part, Poly, Used, constraint, product, times,
};

use simplex::{Answer, Table};

/// Times that the solution in fractions is excluded, before giving up.
const MAX_CUTS: usize = 10;

/// Products of constraints added to the hypotheses, for each of the two sorts.
const MAX_PRODUCTS: usize = 40;

/// A constraint, and how it was obtained.
struct Known {
    constraint: Constraint,
    part: Part,
}

fn known((used, l): (Used, &Lit)) -> Option<Known> {
    Some(Known { constraint: constraint(l)?, part: times(used, 1) })
}

/// A combination of the literals that has no solution.
fn refute(lits: &[(Used, &Lit)]) -> Option<Certificate> {
    let mut known: Vec<Known> = lits.iter().copied().filter_map(known).collect();
    eliminate(&known).or_else(|| {
        // Products cost more: only when there are some, and nothing else works.
        let before = known.len();
        multiply(&mut known);
        if known.len() > before { eliminate(&known) } else { None }
    })
}

/// Adds products of the constraints, when they say something about the products
/// of unknowns that already appear.
fn multiply(known: &mut Vec<Known>) {
    fn nonlinear(p: &Poly) -> impl Iterator<Item = &Monomial> {
        p.terms().map(|(m, _)| m).filter(|m| m.len() > 1)
    }
    let mut met: BTreeSet<Monomial> =
        known.iter().flat_map(|k| nonlinear(&k.constraint.poly)).cloned().collect();
    if met.is_empty() {
        return;
    }
    let degree = met.iter().map(Vec::len).max().unwrap_or(0);
    let base = known.len();
    // An equality `x = e` says what `x * y` is, for each `x * y` that appears.
    let mut done: BTreeSet<(usize, Monomial)> = BTreeSet::new();
    let mut todo: Vec<Monomial> = met.iter().cloned().collect();
    while let Some(m) = todo.pop() {
        for i in 0..base {
            if !known[i].constraint.equality {
                continue;
            }
            for x in known[i].constraint.poly.vars() {
                let Some(at) = m.iter().position(|y| *y == x) else { continue };
                let mut rest = m.clone();
                rest.remove(at);
                let by = Poly::monomial(&rest);
                let Some(poly) = known[i].constraint.poly.times(&by) else { continue };
                let small = poly.terms().all(|(m, _)| m.len() <= degree);
                if !small || known.len() >= base + MAX_PRODUCTS || !done.insert((i, rest)) {
                    continue;
                }
                let new = nonlinear(&poly).filter(|m| met.insert((*m).clone()));
                todo.extend(new.cloned());
                let part = Part { product: known[i].part.product.clone(), by };
                known.push(Known { constraint: Constraint { poly, equality: true }, part });
            }
        }
    }
    // Two inequalities. The second round gives products of three.
    let limit = known.len() + MAX_PRODUCTS;
    // The other unknowns could only give products that do not appear.
    let vars: BTreeSet<usize> = met.iter().flatten().copied().collect();
    let mut seen: Vec<Poly> = Vec::new();
    let mut first: Vec<usize> = Vec::new();
    for (i, Known { constraint, .. }) in known[..base].iter().enumerate() {
        let some = constraint.poly.vars();
        let related = !some.is_empty() && some.is_subset(&vars);
        if related && !constraint.equality && !seen.contains(&constraint.poly) {
            seen.push(constraint.poly.clone());
            first.push(i);
        }
    }
    let second = first.clone();
    for _ in 1..degree.min(3) {
        let from = known.len();
        for (n, i) in first.iter().enumerate() {
            // In the first round, each pair is met twice.
            let others = if first == second { &second[n..] } else { &second[..] };
            for j in others {
                if known.len() >= limit {
                    return;
                }
                let both = [known[*i].constraint.clone(), known[*j].constraint.clone()];
                let Some(constraint) = product(&both) else { continue };
                let products: Vec<&Monomial> = nonlinear(&constraint.poly).collect();
                let useful = !products.is_empty()
                    && products.iter().all(|m| met.iter().any(|n| divides(m, n)));
                if !useful {
                    continue;
                }
                let mut used = known[*i].part.product.clone();
                used.extend(&known[*j].part.product);
                let part = Part { product: used, by: Poly::constant(1) };
                known.push(Known { constraint, part });
            }
        }
        first = (from..known.len()).collect();
    }
}

/// Is `n` a multiple of `m`? Both are sorted.
fn divides(m: &Monomial, n: &Monomial) -> bool {
    let mut left = n.iter();
    m.iter().all(|x| left.any(|y| x == y))
}

/// The constraints, and the certificate being written.
struct System<'a> {
    known: &'a [Known],
    /// The lines of the certificate. What they say is among the constraints.
    lines: Certificate,
    /// What the solver works on: first one for each `known`, then some lines.
    constraints: Vec<(Cow<'a, Constraint>, Origin)>,
}

#[derive(Clone, Copy)]
enum Origin {
    Known(usize),
    Line(usize),
}

impl System<'_> {
    /// Adds the line that sums these constraints, and says whether it is absurd.
    fn add(&mut self, sum: &[(usize, i128)]) -> Option<bool> {
        let mut parts = Vec::new();
        let mut total = Constraint { poly: Poly::default(), equality: true };
        for (i, k) in sum {
            let (c, origin) = &self.constraints[*i];
            parts.push(match origin {
                Origin::Known(i) => {
                    let Part { product, by } = &self.known[*i].part;
                    let by = Poly::default().add_scaled(by, *k)?;
                    Part { product: product.clone(), by }
                }
                Origin::Line(i) => times(Used::Line(*i), *k),
            });
            total.poly = total.poly.add_scaled(&c.poly, *k)?;
            total.equality &= c.equality;
        }
        let rounded = total.rounded()?;
        let absurd = rounded.is_absurd();
        self.constraints.push((Cow::Owned(rounded), Origin::Line(self.lines.len())));
        self.lines.push(parts);
        Some(absurd)
    }

    /// The lines that the last one needs.
    fn certificate(self) -> Certificate {
        let mut lines = self.lines;
        let mut needed = vec![false; lines.len()];
        *needed.last_mut().expect("the last line is absurd") = true;
        for i in (0..lines.len()).rev() {
            if needed[i] {
                for used in lines[i].iter().flat_map(|p| &p.product) {
                    if let Used::Line(j) = used {
                        needed[*j] = true;
                    }
                }
            }
        }
        let place = |i: usize| needed[..i].iter().filter(|n| **n).count();
        for used in lines.iter_mut().flatten().flat_map(|p| &mut p.product) {
            if let Used::Line(i) = used {
                *i = place(*i);
            }
        }
        lines.into_iter().zip(&needed).filter(|(_, n)| **n).map(|(l, _)| l).collect()
    }
}

/// Shows that these constraints have no solution in integers.
///
/// The simplex method says whether they have one in fractions. If the one it finds is not made of
/// integers, the equations are tried alone: see [`equations`]. Then, some sums of the constraints
/// can be rounded, which excludes this solution (the cuts of Gomory), and the search starts again
/// with them.
fn eliminate(known: &[Known]) -> Option<Certificate> {
    let all = known.iter().enumerate();
    let mut system = System {
        known,
        lines: vec![],
        constraints: all.map(|(i, k)| (Cow::Borrowed(&k.constraint), Origin::Known(i))).collect(),
    };
    // What can be rounded alone is the cheapest to use.
    for (i, Known { constraint: c, .. }) in known.iter().enumerate() {
        let common = c.common()?;
        let useful = c.is_absurd() || common > 1 && c.poly.number() % common != 0;
        if useful && system.add(&[(i, 1)])? {
            return Some(system.certificate());
        }
    }
    let constraints: Vec<&Constraint> = system.constraints.iter().map(|(c, _)| &**c).collect();
    let mut table = Table::new(&constraints)?;
    for round in 0..MAX_CUTS {
        match table.solve()? {
            Answer::Impossible(sum) => {
                return system.add(&sum)?.then(|| system.certificate());
            }
            Answer::Possible => return None,
            Answer::Cuts(cuts) => {
                if round == 0
                    && let Some(sum) = equations::solve(known.iter().map(|k| &k.constraint))
                {
                    return system.add(&sum)?.then(|| system.certificate());
                }
                if cuts.is_empty() {
                    return None;
                }
                for sum in &cuts {
                    if system.add(sum)? {
                        return Some(system.certificate());
                    }
                    table.add(&system.constraints.last()?.0)?;
                }
            }
        }
    }
    None
}

fn numbered(hyps: &[Lit]) -> impl Iterator<Item = (Used, &Lit)> {
    hyps.iter().enumerate().map(|(i, h)| (Used::Hyp(i), h))
}

/// The same as [`absurd`], without products: cheap enough to ask about each case of a rule.
pub fn impossible(hyps: &[Lit]) -> Option<Certificate> {
    eliminate(&numbered(hyps).filter_map(known).collect::<Vec<_>>())
}

/// Shows a comparison from the equalities of the hypotheses only.
pub fn equal(hyps: &[Lit], goal: &Lit) -> Option<Evidence> {
    let equalities = numbered(hyps).filter(|(_, l)| matches!(l, Lit::Cmp(Cmp::Eq, ..)));
    show(&equalities.collect::<Vec<_>>(), goal)
}

/// Shows a comparison without reasoning: a hypothesis says the same thing, perhaps in another
/// order, or it is about known numbers. `expand` replaces the names by their values.
pub fn stated(hyps: &[Lit], goal: &Lit, expand: &dyn Fn(Poly) -> Option<Poly>) -> Option<Evidence> {
    let mut used: Vec<(Used, &Lit)> =
        numbered(hyps).filter(|(_, l)| matches!(l, Lit::Cmp(Cmp::Eq, ..))).collect();
    if let Some(wanted) = constraint(goal) {
        let value = expand(wanted.poly)?;
        if let Some(n) = value.as_constant() {
            // Facts that contradict each other do not count.
            if n > 0 || wanted.equality && n != 0 {
                return None;
            }
        } else {
            let opposite = Poly::default().add_scaled(&value, -1)?;
            let same = |l: &Lit| {
                constraint(l).filter(|c| c.equality == wanted.equality).is_some_and(|c| {
                    let found = expand(c.poly);
                    found.as_ref() == Some(&value)
                        || wanted.equality && found.as_ref() == Some(&opposite)
                })
            };
            let hyp = numbered(hyps).find(|(_, l)| same(l))?;
            if !wanted.equality {
                used.push(hyp);
            }
        }
    }
    show(&used, goal)
}

/// Shows that the hypotheses cannot hold together.
pub fn absurd(hyps: &[Lit]) -> Option<Certificate> {
    refute(&numbered(hyps).collect::<Vec<_>>())
}

/// Shows that a comparison follows from the hypotheses.
pub fn entails(hyps: &[Lit], goal: &Lit) -> Option<Evidence> {
    show(&numbered(hyps).collect::<Vec<_>>(), goal)
}

fn show(hyps: &[(Used, &Lit)], goal: &Lit) -> Option<Evidence> {
    let Lit::Cmp(op, a, b) = goal else { return None };
    let opposite = if *op == Cmp::Eq { vec![Cmp::Lt, Cmp::Gt] } else { vec![op.negated()] };
    let certificates = opposite.into_iter().map(|op| {
        let assumed = Lit::Cmp(op, a.clone(), b.clone());
        refute(&hyps.iter().copied().chain([(Used::Assumed, &assumed)]).collect::<Vec<_>>())
    });
    certificates.collect::<Option<_>>().map(Evidence::Arithmetic)
}
