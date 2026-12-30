//! Finds arithmetic certificates, by elimination of the unknowns one by one.
//! Not trusted: the kernel checks each certificate.

use std::collections::{BTreeMap, BTreeSet};

use crate::core::{Cmp, Lit};
use crate::kernel::Evidence;
use crate::kernel::arith::{Certificate, Constraint, Monomial, Used, constraint};

/// Beyond this number of inequalities, give up.
const MAX_ROWS: usize = 400;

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

/// A combination of the literals that has no solution.
fn refute(lits: &[(Used, &Lit)]) -> Option<Certificate> {
    let mut rows = Vec::new();
    let mut names = Vec::new();
    for (used, l) in lits {
        if let Some(Constraint { poly, equality }) = constraint(l) {
            let coeffs = poly.terms().map(|(m, c)| (m.clone(), c)).collect();
            rows.push(Row { coeffs, equality, from: BTreeMap::from([(names.len(), 1)]) });
            names.push(*used);
        }
    }
    loop {
        if let Some((row, k)) = rows.iter().find_map(|r| Some((r, r.absurd()?))) {
            return Some(row.from.iter().map(|(i, c)| (names[*i], c * k)).collect());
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
