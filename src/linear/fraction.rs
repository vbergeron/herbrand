//! Exact fractions.

use crate::kernel::arith::gcd;

/// `top / bottom`, where `bottom` is positive and nothing divides both.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fraction {
    pub top: i128,
    pub bottom: i128,
}

pub const ZERO: Fraction = Fraction { top: 0, bottom: 1 };
pub const ONE: Fraction = Fraction { top: 1, bottom: 1 };

/// Every operation gives `None` when a number is too large.
impl Fraction {
    pub fn new(top: i128, bottom: i128) -> Option<Fraction> {
        let g = i128::try_from(gcd(top.unsigned_abs(), bottom.unsigned_abs())).ok()?;
        let g = if bottom < 0 { -g } else { g };
        Some(Fraction { top: top / g, bottom: bottom / g })
    }

    /// `self + a * b`
    pub fn plus(self, a: Fraction, b: Fraction) -> Option<Fraction> {
        let p = a.times(b)?;
        if self.top == 0 {
            return Some(p);
        }
        if self.bottom == 1 && p.bottom == 1 {
            return Some(Fraction { top: self.top.checked_add(p.top)?, bottom: 1 });
        }
        let top = self.top.checked_mul(p.bottom)?.checked_add(p.top.checked_mul(self.bottom)?)?;
        Fraction::new(top, self.bottom.checked_mul(p.bottom)?)
    }

    pub fn times(self, other: Fraction) -> Option<Fraction> {
        let top = self.top.checked_mul(other.top)?;
        match (self.bottom, other.bottom) {
            (1, 1) => Some(Fraction { top, bottom: 1 }),
            (a, b) => Fraction::new(top, a.checked_mul(b)?),
        }
    }

    pub fn opposite(self) -> Fraction {
        Fraction { top: -self.top, ..self }
    }

    pub fn inverse(self) -> Option<Fraction> {
        Fraction::new(self.bottom, self.top)
    }

    /// What is above the integer below.
    pub fn rest(self) -> Fraction {
        Fraction { top: self.top.rem_euclid(self.bottom), ..self }
    }
}

/// The same numbers, without fractions.
pub fn whole(sum: Vec<(usize, Fraction)>) -> Option<Vec<(usize, i128)>> {
    let common = sum.iter().try_fold(1i128, |m, (_, f)| {
        let g = i128::try_from(gcd(m.unsigned_abs(), f.bottom.unsigned_abs())).ok()?;
        (m / g).checked_mul(f.bottom)
    })?;
    sum.into_iter().map(|(i, f)| Some((i, f.top.checked_mul(common / f.bottom)?))).collect()
}
