//! Equations between integers: the method of Hermite.

use std::collections::BTreeMap;

use super::fraction::{Fraction, ONE, ZERO, whole};
use super::simplex::Sum;
use crate::kernel::arith::{Constraint, Monomial};

/// An integer that the equations determine.
struct Found {
    column: usize,
    value: Fraction,
    /// The equations that give it, each multiplied by a number.
    from: BTreeMap<usize, Fraction>,
}

/// A sum of the equations with no solution in integers. There is one as soon as the equations
/// have no solution in integers, but have one in fractions.
///
/// The unknowns are replaced by others, also integers, until each equation determines at most
/// one of them: with `2 * x + 3 * y = 5`, `z = x + y` and then `t = 2 * z + y` leave `t = 5`.
/// One that is not an integer is the answer.
pub fn solve<'a>(constraints: impl Iterator<Item = &'a Constraint>) -> Option<Sum> {
    let equations: Vec<(usize, &Constraint)> =
        constraints.enumerate().filter(|(_, c)| c.equality).collect();
    let mut unknowns: BTreeMap<&Monomial, usize> = BTreeMap::new();
    for (m, _) in equations.iter().flat_map(|(_, c)| c.poly.terms()).filter(|t| !t.0.is_empty()) {
        let next = unknowns.len();
        unknowns.entry(m).or_insert(next);
    }
    // One line for each equation, one column for each unknown.
    let mut lines = vec![vec![0i128; unknowns.len()]; equations.len()];
    for (line, (_, c)) in lines.iter_mut().zip(&equations) {
        for (m, k) in c.poly.terms().filter(|(m, _)| !m.is_empty()) {
            line[unknowns[m]] = k;
        }
    }
    let mut found: Vec<Found> = Vec::new();
    for (i, (place, c)) in equations.iter().enumerate() {
        let free = |lines: &[Vec<i128>], found: &[Found]| -> Vec<usize> {
            let taken = |q: &usize| found.iter().any(|f| f.column == *q);
            (0..unknowns.len()).filter(|q| lines[i][*q] != 0 && !taken(q)).collect()
        };
        // The steps of a greatest common divisor, on whole columns.
        let column = loop {
            let left = free(&lines, &found);
            let Some(small) = left.iter().copied().min_by_key(|q| lines[i][*q].abs()) else {
                break None;
            };
            if left.len() == 1 {
                break Some(small);
            }
            for q in left.into_iter().filter(|q| *q != small) {
                let times = lines[i][q].div_euclid(lines[i][small]);
                for line in lines[i..].iter_mut().filter(|l| l[small] != 0) {
                    line[q] = line[q].checked_sub(line[small].checked_mul(times)?)?;
                }
            }
        };
        // Otherwise, it repeats the others, or the simplex method sees the contradiction.
        let Some(column) = column else { continue };
        let mut value = Fraction { top: c.poly.number().checked_neg()?, bottom: 1 };
        let mut from = BTreeMap::from([(*place, ONE)]);
        for f in found.iter().filter(|f| lines[i][f.column] != 0) {
            let k = Fraction { top: lines[i][f.column].checked_neg()?, bottom: 1 };
            value = value.plus(k, f.value)?;
            for (e, by) in &f.from {
                let old = from.get(e).copied().unwrap_or(ZERO);
                from.insert(*e, old.plus(k, *by)?);
            }
        }
        let by = Fraction { top: lines[i][column], bottom: 1 }.inverse()?;
        let value = value.times(by)?;
        for k in from.values_mut() {
            *k = k.times(by)?;
        }
        if value.bottom != 1 {
            return whole(from.into_iter().filter(|(_, k)| *k != ZERO).collect());
        }
        found.push(Found { column, value, from });
    }
    None
}
