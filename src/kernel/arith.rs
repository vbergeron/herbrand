//! Polynomials with integer coefficients, and certificates of absurdity.
//!
//! Each product of unknowns is treated as one more unknown. What is known about
//! it comes from multiplying constraints: see `Part`.

use std::collections::{BTreeMap, BTreeSet};

use crate::core::{Arith, Cmp, Expr, Lit, Term};

/// A sorted list of variables; the empty list stands for the number 1.
pub type Monomial = Vec<usize>;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Poly(BTreeMap<Monomial, i128>);

impl Poly {
    pub fn constant(n: i128) -> Poly {
        let mut p = Poly::default();
        if n != 0 {
            p.0.insert(vec![], n);
        }
        p
    }

    /// `None` on overflow, or when something other than an integer appears.
    pub fn of(e: &Expr) -> Option<Poly> {
        match e {
            Expr::Term(Term::Int(n)) => Some(Poly::constant(*n)),
            Expr::Term(Term::Var(v)) => Some(Poly(BTreeMap::from([(vec![*v], 1)]))),
            Expr::Term(Term::Con(..)) => None,
            Expr::Bin(op, a, b) => {
                let (a, b) = (Poly::of(a)?, Poly::of(b)?);
                match op {
                    Arith::Add => a.add_scaled(&b, 1),
                    Arith::Sub => a.add_scaled(&b, -1),
                    Arith::Mul => a.times(&b),
                }
            }
        }
    }

    /// `self + k * other`
    pub fn add_scaled(mut self, other: &Poly, k: i128) -> Option<Poly> {
        for (m, c) in &other.0 {
            let old = self.0.get(m).copied().unwrap_or(0);
            let new = old.checked_add(c.checked_mul(k)?)?;
            if new == 0 {
                self.0.remove(m);
            } else {
                self.0.insert(m.clone(), new);
            }
        }
        Some(self)
    }

    pub fn times(&self, other: &Poly) -> Option<Poly> {
        let mut out = Poly::default();
        for (m, c) in &self.0 {
            for (n, d) in &other.0 {
                let mut monomial = [m.as_slice(), n.as_slice()].concat();
                monomial.sort_unstable();
                out = out.add_scaled(&Poly(BTreeMap::from([(monomial, c.checked_mul(*d)?)])), 1)?;
            }
        }
        Some(out)
    }

    /// The product of these unknowns.
    pub fn monomial(m: &Monomial) -> Poly {
        Poly(BTreeMap::from([(m.clone(), 1)]))
    }

    pub fn terms(&self) -> impl Iterator<Item = (&Monomial, i128)> {
        self.0.iter().map(|(m, c)| (m, *c))
    }

    /// The value, when no unknown is left.
    pub fn as_constant(&self) -> Option<i128> {
        match self.0.len() {
            0 => Some(0),
            1 => self.0.get(&vec![]).copied(),
            _ => None,
        }
    }

    pub fn vars(&self) -> BTreeSet<usize> {
        self.0.keys().flatten().copied().collect()
    }
}

/// A comparison written `poly <= 0`, or `poly = 0` when `equality` is set.
#[derive(Debug, Clone)]
pub struct Constraint {
    pub poly: Poly,
    pub equality: bool,
}

/// `None` for `!=`, which is not a linear constraint, and for other literals.
pub fn constraint(l: &Lit) -> Option<Constraint> {
    let Lit::Cmp(op, a, b) = l else { return None };
    let (a, b) = (Poly::of(a)?, Poly::of(b)?);
    let one = Poly::constant(1);
    // Over the integers, a < b is a + 1 <= b.
    let poly = match op {
        Cmp::Ne => return None,
        Cmp::Eq | Cmp::Le => a.add_scaled(&b, -1)?,
        Cmp::Lt => a.add_scaled(&b, -1)?.add_scaled(&one, 1)?,
        Cmp::Ge => b.add_scaled(&a, -1)?,
        Cmp::Gt => b.add_scaled(&a, -1)?.add_scaled(&one, 1)?,
    };
    Some(Constraint { poly, equality: *op == Cmp::Eq })
}

/// One term of a linear combination: a hypothesis, or the extra assumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Used {
    Hyp(usize),
    Assumed,
}

/// Some constraints multiplied together, then by a polynomial.
///
/// When all of them are inequalities `p <= 0`, the product of the `-p` is at
/// least 0, and `by` must be a number that is not negative. With an equality
/// among them, the product is 0 and `by` can be anything.
#[derive(Debug, Clone, PartialEq)]
pub struct Part {
    pub product: Vec<Used>,
    pub by: Poly,
}

/// A single constraint multiplied by a number.
pub fn times(used: Used, k: i128) -> Part {
    Part { product: vec![used], by: Poly::constant(k) }
}

/// Parts whose sum leaves `n <= 0` with `n` positive.
pub type Certificate = Vec<Part>;

/// The product of constraints, as a constraint. Values are integers, so `a < b`
/// counts as `a + 1 <= b`.
pub fn product(constraints: &[Constraint]) -> Option<Constraint> {
    let mut opposite = Poly::constant(1);
    for c in constraints {
        opposite = opposite.times(&Poly::default().add_scaled(&c.poly, -1)?)?;
    }
    Some(Constraint {
        poly: Poly::default().add_scaled(&opposite, -1)?,
        equality: constraints.iter().any(|c| c.equality),
    })
}

/// Checks that the hypotheses, with the extra assumption, have no solution.
pub fn is_absurd(hyps: &[Lit], assumed: Option<&Lit>, certificate: &Certificate) -> bool {
    let sum = || {
        let mut sum = Poly::default();
        for part in certificate {
            let constraints = part.product.iter().map(|used| match used {
                Used::Hyp(i) => constraint(hyps.get(*i)?),
                Used::Assumed => constraint(assumed?),
            });
            let constraints: Vec<Constraint> = constraints.collect::<Option<_>>()?;
            let c = product(&constraints)?;
            let positive = part.by.as_constant().is_some_and(|k| k >= 0);
            if constraints.is_empty() || !c.equality && !positive {
                return None;
            }
            sum = sum.add_scaled(&c.poly.times(&part.by)?, 1)?;
        }
        sum.as_constant()
    };
    sum().is_some_and(|n| n > 0)
}
