//! The simplex method, with exact fractions.
//!
//! Each constraint `p <= 0` has a distance `-p`, which is at least 0, and exactly 0 for an
//! equality. At any moment, some quantities (unknowns and distances) are at 0, and the others are
//! written from them. A distance that is negative trades its place with a quantity that can
//! increase it. When there is none, the distances that block it, added together, are absurd.

use std::cell::Cell;
use std::collections::BTreeMap;

use super::fraction::{Fraction, ONE, ZERO, whole};
use crate::kernel::arith::{Constraint, Monomial, Poly};

/// Exchanges before giving up. In practice, there are about as many as constraints.
const MAX_STEPS: usize = 2_000;

/// What a search may still spend, in numbers computed. The same problem always gives the same
/// answer, which a limit in seconds would not guarantee.
pub type Work = Cell<usize>;

/// Cuts proposed at once.
const MAX_TOGETHER: usize = 6;

/// A sum of constraints, each multiplied by a number.
pub type Sum = Vec<(usize, i128)>;

pub enum Answer {
    /// This sum is absurd.
    Impossible(Sum),
    /// There is a solution in integers.
    Possible,
    /// There is a solution in fractions. Each of these sums can be rounded, and then excludes it.
    Cuts(Vec<Sum>),
}

/// A quantity written from those that are at 0.
#[derive(Clone)]
struct Row {
    quantity: usize,
    value: Fraction,
    /// How much it changes with each of them, in the order of `Table::at_zero`.
    from: Vec<Fraction>,
}

impl Row {
    /// Adds `k` times another one.
    fn add(&mut self, k: Fraction, other: &Row) -> Option<()> {
        self.value = self.value.plus(k, other.value)?;
        for (c, d) in self.from.iter_mut().zip(&other.from) {
            if *d != ZERO {
                *c = c.plus(k, *d)?;
            }
        }
        Some(())
    }
}

/// Quantities are numbered: the unknowns first, then the distance of each constraint.
#[derive(Clone)]
pub struct Table {
    unknowns: BTreeMap<Monomial, usize>,
    equality: Vec<bool>,
    at_zero: Vec<usize>,
    rows: Vec<Row>,
}

/// Every operation gives `None` when a number becomes too large.
impl Table {
    /// `others` contain unknowns that later constraints may be about.
    pub fn new<'a>(
        constraints: &[&'a Constraint],
        others: impl Iterator<Item = &'a Poly>,
    ) -> Option<Table> {
        let mut unknowns = BTreeMap::new();
        let polys = constraints.iter().map(|c| &c.poly).chain(others);
        for (m, _) in polys.flat_map(Poly::terms) {
            if !m.is_empty() && !unknowns.contains_key(m) {
                unknowns.insert(m.clone(), unknowns.len());
            }
        }
        let at_zero = (0..unknowns.len()).collect();
        let mut table = Table { unknowns, equality: vec![], at_zero, rows: vec![] };
        for c in constraints {
            table.add(c)?;
        }
        Some(table)
    }

    /// Adds a constraint, about the same unknowns. The present solution may not satisfy it.
    pub fn add(&mut self, c: &Constraint) -> Option<()> {
        let quantity = self.unknowns.len() + self.equality.len();
        let value = Fraction { top: c.poly.number().checked_neg()?, bottom: 1 };
        let mut row = Row { quantity, value, from: vec![ZERO; self.at_zero.len()] };
        for (m, k) in c.poly.terms().filter(|(m, _)| !m.is_empty()) {
            let k = Fraction { top: k.checked_neg()?, bottom: 1 };
            let unknown = *self.unknowns.get(m)?;
            match self.at_zero.iter().position(|q| *q == unknown) {
                Some(column) => row.from[column] = row.from[column].plus(k, ONE)?,
                None => row.add(k, self.rows.iter().find(|r| r.quantity == unknown)?)?,
            }
        }
        self.equality.push(c.equality);
        self.rows.push(row);
        Some(())
    }

    /// What it is worth in the present solution.
    pub fn value(&self, p: &Poly) -> Option<Fraction> {
        let start = Fraction { top: p.number(), bottom: 1 };
        p.terms().filter(|(m, _)| !m.is_empty()).try_fold(start, |sum, (m, k)| {
            let unknown = *self.unknowns.get(m)?;
            match self.rows.iter().find(|r| r.quantity == unknown) {
                Some(r) => sum.plus(Fraction { top: k, bottom: 1 }, r.value),
                None => Some(sum),
            }
        })
    }

    /// The first unknown whose value is not an integer, and the integer below.
    pub fn broken(&self) -> Option<(&Monomial, i128)> {
        let broken = self.rows.iter().filter(|r| self.is_unknown(r.quantity));
        let row = broken.filter(|r| r.value.bottom != 1).min_by_key(|r| r.quantity)?;
        let (unknown, _) = self.unknowns.iter().find(|(_, q)| **q == row.quantity)?;
        Some((unknown, row.value.top.div_euclid(row.value.bottom)))
    }

    fn is_unknown(&self, quantity: usize) -> bool {
        quantity < self.unknowns.len()
    }

    fn is_equality(&self, quantity: usize) -> bool {
        !self.is_unknown(quantity) && self.equality[quantity - self.unknowns.len()]
    }

    /// Puts the quantity of this row at 0, and lets the one of this column change instead.
    fn exchange(&mut self, row: usize, column: usize, work: &Work) -> Option<()> {
        work.set(work.get().checked_sub(self.rows.len() * self.at_zero.len())?);
        let mut new = self.rows.swap_remove(row);
        // `old = value + k * new + others` becomes `new = (old - value - others) / k`.
        let by = new.from[column].inverse()?.opposite();
        new.from[column] = ONE.opposite();
        new.value = new.value.times(by)?;
        for c in new.from.iter_mut().filter(|c| **c != ZERO) {
            *c = c.times(by)?;
        }
        std::mem::swap(&mut new.quantity, &mut self.at_zero[column]);
        for r in &mut self.rows {
            let k = std::mem::replace(&mut r.from[column], ZERO);
            if k != ZERO {
                r.add(k, &new)?;
            }
        }
        self.rows.push(new);
        Some(())
    }

    /// `None` also after too many steps, or too much work.
    pub fn solve(&mut self, work: &Work) -> Option<Answer> {
        for _ in 0..MAX_STEPS {
            // Always the first one: otherwise, the exchanges could turn in circles.
            let wrong = |r: &Row| {
                !self.is_unknown(r.quantity)
                    && (r.value.top < 0 || r.value.top > 0 && self.is_equality(r.quantity))
            };
            let rows = self.rows.iter().enumerate().filter(|(_, r)| wrong(r));
            let Some((at, row)) = rows.min_by_key(|(_, r)| r.quantity) else {
                if self.rows.iter().all(|r| r.value.bottom == 1) {
                    return Some(Answer::Possible);
                }
                self.move_to_corner(work)?;
                return self.cuts();
            };
            let up = row.value.top < 0;
            let columns = self.at_zero.iter().copied().zip(&row.from).enumerate();
            let used = columns.filter(|(_, (_, k))| **k != ZERO);
            let helps = used.clone().filter(|(_, (q, k))| {
                self.is_unknown(*q) || !self.is_equality(*q) && (k.top > 0) == up
            });
            let Some((column, _)) = helps.min_by_key(|(_, (q, _))| *q) else {
                let sign = if up { ONE } else { ONE.opposite() };
                let first = self.unknowns.len();
                let blocks = used.map(|(_, (q, k))| Some((q - first, k.opposite().times(sign)?)));
                let all = blocks.chain([Some((row.quantity - first, sign))]);
                return Some(Answer::Impossible(whole(all.collect::<Option<_>>()?)?));
            };
            self.exchange(at, column, work)?;
        }
        None
    }

    /// Moves the unknowns that are at 0 for no reason and prevent a cut, until a distance stops
    /// them: it is then the distance that is at 0, and it can be used in a cut.
    fn move_to_corner(&mut self, work: &Work) -> Option<()> {
        for column in 0..self.at_zero.len() {
            let prevents = |r: &Row| {
                self.is_unknown(r.quantity) && r.value.bottom != 1 && r.from[column].bottom != 1
            };
            if !self.is_unknown(self.at_zero[column]) || !self.rows.iter().any(prevents) {
                continue;
            }
            let stopped = match self.limit(column, true)? {
                None => self.limit(column, false)?,
                found => found,
            };
            if let Some(row) = stopped {
                self.exchange(row, column, work)?;
            }
        }
        Some(())
    }

    /// The row of the first distance that stops this unknown, when it goes up or down.
    fn limit(&self, column: usize, up: bool) -> Option<Option<usize>> {
        let mut closest: Option<(Fraction, usize)> = None;
        for (i, r) in self.rows.iter().enumerate() {
            let k = r.from[column];
            if self.is_unknown(r.quantity) || k == ZERO {
                continue;
            }
            let far = match self.is_equality(r.quantity) {
                true => ZERO,
                false if (k.top > 0) == up => continue,
                false => r.value.times(Fraction { top: k.top.abs(), ..k }.inverse()?)?,
            };
            let closer = match closest {
                Some((best, _)) => far.plus(ONE.opposite(), best)?.top < 0,
                None => true,
            };
            if closer {
                closest = Some((far, i));
            }
        }
        Some(closest.map(|(_, row)| row))
    }

    /// An unknown is an integer, so are the distances. If `x = 1/2 + 3/2 * d`, then `1/2 * d` is
    /// an integer plus 1/2: it is at least 1/2, and not 0 as in this solution. Written from the
    /// constraints, this is a sum whose coefficients have a common divisor.
    fn cuts(&self) -> Option<Answer> {
        let first = self.unknowns.len();
        let columns = |r: &Row| self.at_zero.iter().copied().zip(r.from.clone());
        let mut broken: Vec<&Row> = self
            .rows
            .iter()
            .filter(|r| self.is_unknown(r.quantity) && r.value.bottom != 1)
            .filter(|r| columns(r).all(|(q, k)| !self.is_unknown(q) || k.bottom == 1))
            .collect();
        broken.sort_by_key(|r| r.quantity);
        let sums = broken.into_iter().take(MAX_TOGETHER).map(|r| {
            let distances = columns(r).filter(|(q, _)| !self.is_unknown(*q));
            let rests = distances.map(|(q, k)| (q - first, k.rest()));
            whole(rests.filter(|(_, k)| *k != ZERO).collect())
        });
        Some(Answer::Cuts(sums.collect::<Option<_>>()?))
    }
}
