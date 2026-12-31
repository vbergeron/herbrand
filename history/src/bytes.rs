//! How numbers, texts and lists are written in every object.

use crate::Digest;

/// Seven bits in each byte, the smallest first. The high bit says that more follows.
pub fn number(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

/// The length, then the bytes.
pub fn part(out: &mut Vec<u8>, part: &[u8]) {
    number(out, part.len() as u64);
    out.extend(part);
}

/// Reads what the functions above wrote. Every method gives `None` at the end.
pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let (start, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(start)
    }

    pub fn number(&mut self) -> Option<u64> {
        let mut n = 0;
        for shift in (0..64).step_by(7) {
            let byte = self.take(1)?[0];
            n |= u64::from(byte & 127) << shift;
            if byte & 128 == 0 {
                return Some(n);
            }
        }
        None
    }

    pub fn part(&mut self) -> Option<&'a [u8]> {
        let len = self.number()?;
        self.take(usize::try_from(len).ok()?)
    }

    pub fn digest(&mut self) -> Option<Digest> {
        Digest::try_from(self.take(32)?).ok()
    }

    /// A number, then as many items.
    pub fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let count = self.number()?;
        (0..count).map(|_| item(self)).collect()
    }

    pub fn end(&self) -> Option<()> {
        self.0.is_empty().then_some(())
    }
}
