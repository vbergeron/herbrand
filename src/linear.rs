//! Finds arithmetic certificates, by elimination of the unknowns one by one.
//! Not trusted: the kernel checks each certificate.

use std::collections::{BTreeMap, BTreeSet};

use crate::core::{Cmp, Lit};
use crate::kernel::Evidence;
use crate::kernel::arith::{
    Certificate, Constraint, Monomial, Part, Poly, Used, constraint, product, times,
};

/// Beyond this number of inequalities, give up.
const MAX_ROWS: usize = 400;

/// Products of constraints added to the hypotheses, for each of the two sorts.
const MAX_PRODUCTS: usize = 40;

#[derive(Clone)]
struct Row {
    coeffs: BTreeMap<Monomial, i128>,
    equality: bool,
    /// The combination of the initial constraints that gives this row.
    from: BTreeMap<usize, i128>,
}

impl Row {
    /// `self * a + other * b`
    fn combine(&self, a: i128, other: &Row, b: i128) -> Option<Row> {
        fn sum<K: Ord + Clone>(
            x: &BTreeMap<K, i128>,
            a: i128,
            y: &BTreeMap<K, i128>,
            b: i128,
        ) -> Option<BTreeMap<K, i128>> {
            let mut out = BTreeMap::new();
            for (m, k) in [(x, a), (y, b)] {
                for (key, c) in m {
                    let e: &mut i128 = out.entry(key.clone()).or_insert(0);
                    *e = e.checked_add(c.checked_mul(k)?)?;
                }
            }
            out.retain(|_, c| *c != 0);
            Some(out)
        }
        let mut row = Row {
            coeffs: sum(&self.coeffs, a, &other.coeffs, b)?,
            equality: self.equality && other.equality,
            from: sum(&self.from, a, &other.from, b)?,
        };
        let all = || row.coeffs.values().chain(row.from.values());
        let g = all().fold(0, |g, c| gcd(g, c.unsigned_abs()));
        if g > 1 {
            let g = g as i128;
            row.coeffs.values_mut().chain(row.from.values_mut()).for_each(|c| *c /= g);
        }
        Some(row)
    }

    /// The multiplier that makes this row absurd, if it is.
    fn absurd(&self) -> Option<i128> {
        if self.coeffs.len() != 1 {
            return None;
        }
        match self.coeffs.get(&vec![])? {
            c if *c > 0 => Some(1),
            _ if self.equality => Some(-1),
            _ => None,
        }
    }
}

/// Of the inequalities that differ by a number, only the strongest is useful.
fn without_repetitions(rows: Vec<Row>) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    let mut at: BTreeMap<Vec<(Monomial, i128)>, usize> = BTreeMap::new();
    for r in rows {
        let number = |r: &Row| r.coeffs.get(&vec![]).copied().unwrap_or(0);
        let unknowns: Vec<(Monomial, i128)> =
            r.coeffs.iter().filter(|(m, _)| !m.is_empty()).map(|(m, c)| (m.clone(), *c)).collect();
        if r.equality {
            out.push(r);
        } else if unknowns.is_empty() && number(&r) <= 0 {
            // Always true.
        } else if let Some(i) = at.get(&unknowns) {
            if number(&r) > number(&out[*i]) {
                out[*i] = r;
            }
        } else {
            at.insert(unknowns, out.len());
            out.push(r);
        }
    }
    out
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// A constraint, and how it was obtained.
struct Known {
    constraint: Constraint,
    part: Part,
}

/// A combination of the literals that has no solution.
fn refute(lits: &[(Used, &Lit)]) -> Option<Certificate> {
    let mut known: Vec<Known> = lits
        .iter()
        .filter_map(|(used, l)| Some(Known { constraint: constraint(l)?, part: times(*used, 1) }))
        .collect();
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

/// Fourier-Motzkin elimination.
fn eliminate(known: &[Known]) -> Option<Certificate> {
    let row = |(i, k): (usize, &Known)| Row {
        coeffs: k.constraint.poly.terms().map(|(m, c)| (m.clone(), c)).collect(),
        equality: k.constraint.equality,
        from: BTreeMap::from([(i, 1)]),
    };
    let mut rows = without_repetitions(known.iter().enumerate().map(row).collect());
    loop {
        if let Some((row, k)) = rows.iter().find_map(|r| Some((r, r.absurd()?))) {
            let scaled = |(i, c): (&usize, &i128)| {
                let Part { product, by } = &known[*i].part;
                let by = Poly::default().add_scaled(by, c.checked_mul(k)?)?;
                Some(Part { product: product.clone(), by })
            };
            return row.from.iter().map(scaled).collect();
        }
        // An equality eliminates an unknown without adding rows.
        let by_equality = rows.iter().enumerate().find_map(|(i, r)| {
            let m = r.coeffs.keys().find(|m| r.equality && !m.is_empty())?;
            Some((i, m.clone()))
        });
        let mut next = Vec::new();
        if let Some((i, m)) = by_equality {
            let eq = rows.remove(i);
            let e = eq.coeffs[&m];
            for r in rows {
                match r.coeffs.get(&m) {
                    None => next.push(r),
                    Some(c) => next.push(r.combine(e.abs(), &eq, -c * e.signum())?),
                }
            }
        } else {
            let unknowns: BTreeSet<&Monomial> =
                rows.iter().flat_map(|r| r.coeffs.keys()).filter(|m| !m.is_empty()).collect();
            let signs = |m: &Monomial| {
                let of = |s: i128| {
                    rows.iter().filter(|r| r.coeffs.get(m).is_some_and(|c| c.signum() == s)).count()
                };
                of(1) * of(-1)
            };
            let m = (*unknowns.iter().min_by_key(|m| signs(m))?).clone();
            for (i, r) in rows.iter().enumerate() {
                let Some(c) = r.coeffs.get(&m) else {
                    next.push(r.clone());
                    continue;
                };
                for s in &rows[i + 1..] {
                    if let Some(d) = s.coeffs.get(&m)
                        && c.signum() != d.signum()
                    {
                        next.push(r.combine(d.abs(), s, c.abs())?);
                    }
                }
            }
        }
        let next = without_repetitions(next);
        if next.len() > MAX_ROWS {
            return None;
        }
        rows = next;
    }
}

fn numbered(hyps: &[Lit]) -> impl Iterator<Item = (Used, &Lit)> {
    hyps.iter().enumerate().map(|(i, h)| (Used::Hyp(i), h))
}

/// Shows that the hypotheses cannot hold together.
pub fn absurd(hyps: &[Lit]) -> Option<Certificate> {
    refute(&numbered(hyps).collect::<Vec<_>>())
}

/// Shows that a comparison follows from the hypotheses.
pub fn entails(hyps: &[Lit], goal: &Lit) -> Option<Evidence> {
    let Lit::Cmp(op, a, b) = goal else { return None };
    let opposite = if *op == Cmp::Eq { vec![Cmp::Lt, Cmp::Gt] } else { vec![op.negated()] };
    let certificates = opposite.into_iter().map(|op| {
        let assumed = Lit::Cmp(op, a.clone(), b.clone());
        refute(&numbered(hyps).chain([(Used::Assumed, &assumed)]).collect::<Vec<_>>())
    });
    certificates.collect::<Option<_>>().map(Evidence::Arithmetic)
}
