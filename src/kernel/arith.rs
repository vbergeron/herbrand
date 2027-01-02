//! Polynomials with integer coefficients, and certificates of absurdity.
//!
//! Each product of unknowns is treated as one more unknown. What is known about
//! it comes from multiplying constraints: see `Part`.

use std::collections::{BTreeMap, BTreeSet};

use crate::core::{Arith, Cmp, Expr, Lit, Term};

/// A sorted list of variables; the empty list stands for the number 1.
pub type Monomial = Vec<usize>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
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

    /// What is added to the unknowns.
    pub fn number(&self) -> i128 {
        self.0.get(&vec![]).copied().unwrap_or(0)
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

impl Constraint {
    /// No value of the unknowns satisfies it, because none is left.
    pub fn is_absurd(&self) -> bool {
        self.poly.as_constant().is_some_and(|n| if self.equality { n != 0 } else { n > 0 })
    }

    /// The greatest number that divides all the coefficients, or 0 when no unknown is left.
    pub fn common(&self) -> Option<i128> {
        let coefficients = self.poly.terms().filter(|(m, _)| !m.is_empty());
        i128::try_from(coefficients.fold(0, |g, (_, c)| gcd(g, c.unsigned_abs()))).ok()
    }

    /// Divides by what all the coefficients have in common. The unknowns are integers, so the
    /// number that remains is rounded: `1 <= 2 * x` becomes `1 <= x`. For an equality, a number
    /// that cannot be divided is absurd: `2 * x = 1`.
    pub fn rounded(&self) -> Option<Constraint> {
        let common = self.common()?;
        if common <= 1 {
            return Some(self.clone());
        }
        let number = self.poly.number();
        if self.equality && number % common != 0 {
            return Some(Constraint { poly: Poly::constant(1), equality: true });
        }
        // Rounded up, whatever its sign.
        let number = number.div_euclid(common) + i128::from(number.rem_euclid(common) != 0);
        let unknowns = self.poly.0.iter().filter(|(m, _)| !m.is_empty());
        let mut poly = Poly::constant(number);
        poly.0.extend(unknowns.map(|(m, c)| (m.clone(), c / common)));
        Some(Constraint { poly, equality: self.equality })
    }
}

pub fn gcd(a: u128, b: u128) -> u128 {
    match (u64::try_from(a), u64::try_from(b)) {
        _ if b == 0 => a,
        // Much faster, and almost always enough.
        (Ok(a), Ok(b)) => u128::from(small_gcd(a, b)),
        _ => gcd(b, a % b),
    }
}

fn small_gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { small_gcd(b, a % b) }
}

/// One term of a linear combination.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Used {
    Hyp(usize),
    /// The extra assumption.
    Assumed,
    /// A line of the same certificate, among those before. The two sides of `Cases` count.
    Line(usize),
    /// A square is never negative.
    Square(Poly),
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

/// Each line is a sum of parts, then rounded. Without cases, the last one is absurd. Otherwise,
/// each case is absurd, and can use the lines before it.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Certificate {
    pub lines: Vec<Vec<Part>>,
    pub cases: Option<Box<Cases>>,
}

/// Each side starts with one more line, which says what it supposes.
#[derive(Debug, Clone, PartialEq)]
pub struct Cases {
    pub split: Split,
    pub low: Certificate,
    pub high: Certificate,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Split {
    /// An integer is at most 0, or at least 1.
    Integer(Poly),
    /// From `a != b`: `a < b`, or `a > b`.
    Unequal(Used),
}

impl From<Vec<Vec<Part>>> for Certificate {
    fn from(lines: Vec<Vec<Part>>) -> Certificate {
        Certificate { lines, cases: None }
    }
}

/// From `a != b`: `a < b`, and `a > b`.
pub fn sides(unequal: &Lit) -> Option<[Constraint; 2]> {
    let Lit::Cmp(Cmp::Ne, a, b) = unequal else { return None };
    let side = |op| constraint(&Lit::Cmp(op, a.clone(), b.clone()));
    Some([side(Cmp::Lt)?, side(Cmp::Gt)?])
}

/// `p <= 0`, and `p >= 1`.
pub fn around(p: &Poly) -> Option<[Constraint; 2]> {
    let high = Poly::constant(1).add_scaled(p, -1)?;
    Some([p.clone(), high].map(|poly| Constraint { poly, equality: false }))
}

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

/// What a line of a certificate says.
pub fn line(parts: &[Part], known: &dyn Fn(&Used) -> Option<Constraint>) -> Option<Constraint> {
    let mut sum = Constraint { poly: Poly::default(), equality: true };
    for part in parts {
        let constraints: Vec<Constraint> = part.product.iter().map(known).collect::<Option<_>>()?;
        let c = product(&constraints)?;
        let positive = part.by.as_constant().is_some_and(|k| k >= 0);
        if constraints.is_empty() || !c.equality && !positive {
            return None;
        }
        sum.poly = sum.poly.add_scaled(&c.poly.times(&part.by)?, 1)?;
        sum.equality &= c.equality;
    }
    sum.rounded()
}

/// `-p * p <= 0`
pub fn square(p: &Poly) -> Option<Constraint> {
    let poly = Poly::default().add_scaled(&p.times(p)?, -1)?;
    Some(Constraint { poly, equality: false })
}

/// Checks that the hypotheses, with the extra assumption, have no solution.
pub fn is_absurd(hyps: &[Lit], assumed: Option<&Lit>, certificate: &Certificate) -> bool {
    let literal = |used: &Used| match used {
        Used::Hyp(i) => hyps.get(*i),
        Used::Assumed => assumed,
        Used::Line(_) | Used::Square(_) => None,
    };
    refutes(&literal, &mut vec![], certificate).is_some()
}

/// `None` when the certificate is wrong.
fn refutes<'a>(
    literal: &dyn Fn(&Used) -> Option<&'a Lit>,
    lines: &mut Vec<Constraint>,
    certificate: &Certificate,
) -> Option<()> {
    let before = lines.len();
    for parts in &certificate.lines {
        let known = |used: &Used| match used {
            Used::Line(i) => lines.get(*i).cloned(),
            Used::Square(p) => square(p),
            _ => constraint(literal(used)?),
        };
        let line = line(parts, &known)?;
        lines.push(line);
    }
    match &certificate.cases {
        None => lines.last().filter(|l| l.is_absurd()).map(|_| ())?,
        Some(cases) => {
            let sides = match &cases.split {
                Split::Integer(p) => around(p)?,
                Split::Unequal(used) => sides(literal(used)?)?,
            };
            for (side, rest) in sides.into_iter().zip([&cases.low, &cases.high]) {
                lines.push(side);
                refutes(literal, lines, rest)?;
                lines.pop();
            }
        }
    }
    lines.truncate(before);
    Some(())
}
