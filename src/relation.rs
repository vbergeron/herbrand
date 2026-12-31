//! The tuples of an `input`, and the only way to look some of them up.
//!
//! How they are found is private to this file: the callers only say which arguments they
//! know.

use std::sync::{Arc, OnceLock};

use crate::core::Term;

/// Does the tuple have these values, where they are known?
pub fn agrees(args: &[Option<Term>], tuple: &[Term]) -> bool {
    args.iter().zip(tuple).all(|(a, t)| a.as_ref().is_none_or(|a| a == t))
}

/// Below this, reading everything is faster than looking for a place to start.
const SMALL: usize = 16;

/// A table that does not change. Copies share the tuples, and what was computed from them.
#[derive(Debug, Clone, Default)]
pub struct Relation(Arc<Tuples>);

#[derive(Debug, Default)]
struct Tuples {
    rows: Vec<Vec<Term>>,
    /// For each column, the numbers of the rows, sorted by the value in this column, then by
    /// number. The rows that share a value are thus next to each other. Made when needed.
    columns: Vec<OnceLock<Vec<u32>>>,
}

impl Relation {
    /// The tuples whose arguments have these values, where they are known. They are in the
    /// same order as in the table.
    pub fn agreeing<'a>(&'a self, args: &'a [Option<Term>]) -> impl Iterator<Item = &'a Vec<Term>> {
        let rows = &self.0.rows;
        // Any known column is correct. The one with the fewest rows leaves the least to read.
        let known = args.iter().enumerate().filter(|_| rows.len() > SMALL);
        let found = known
            .filter_map(|(column, a)| Some(self.sharing(column, a.as_ref()?)))
            .min_by_key(|numbers| numbers.len());
        let all = if found.is_none() { 0..rows.len() } else { 0..0 };
        let numbers = found.unwrap_or_default().iter().map(|n| *n as usize);
        numbers.chain(all).map(|n| &rows[n]).filter(|t| agrees(args, t))
    }

    /// The numbers of the rows that have this value in this column.
    fn sharing(&self, column: usize, value: &Term) -> &[u32] {
        let rows = &self.0.rows;
        let at = |n: &u32| &rows[*n as usize][column];
        let sorted = self.0.columns[column].get_or_init(|| {
            let count = u32::try_from(rows.len()).expect("less than 2^32 rows");
            let mut numbers: Vec<u32> = (0..count).collect();
            // Rows with the same value stay in order.
            numbers.sort_by(|a, b| at(a).cmp(at(b)));
            numbers
        });
        let start = sorted.partition_point(|n| at(n) < value);
        let len = sorted[start..].partition_point(|n| at(n) == value);
        &sorted[start..start + len]
    }
}

impl FromIterator<Vec<Term>> for Relation {
    fn from_iter<I: IntoIterator<Item = Vec<Term>>>(rows: I) -> Self {
        let rows: Vec<Vec<Term>> = rows.into_iter().collect();
        let width = rows.first().map_or(0, Vec::len);
        let columns = (0..width).map(|_| OnceLock::new()).collect();
        Relation(Arc::new(Tuples { rows, columns }))
    }
}

/// All the tuples.
impl std::ops::Deref for Relation {
    type Target = [Vec<Term>];
    fn deref(&self) -> &[Vec<Term>] {
        &self.0.rows
    }
}

impl<'a> IntoIterator for &'a Relation {
    type Item = &'a Vec<Term>;
    type IntoIter = std::slice::Iter<'a, Vec<Term>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::Random;

    /// The same tuples, in the same order, as when everything is read.
    #[test]
    fn a_lookup_finds_what_a_full_read_finds() {
        let mut random = Random(7);
        let mut found = [0; 3];
        for round in 0..2_000 {
            // Few values, so that they are often shared, and some that are not there.
            let mut term = || match random.below(3) {
                0 => Term::Int(random.below(4) as i128 - 2),
                1 => Term::Con(["Vip", "\"Vip\"", "nil"][random.below(3)].into(), vec![]),
                _ => Term::Con("P".into(), vec![Term::Int(random.below(3) as i128)]),
            };
            let rows: Vec<Vec<Term>> =
                (0..round % 60).map(|_| vec![term(), term(), term()]).collect();
            let relation = Relation::from_iter(rows.clone());
            for known in 0..8 {
                let args: Vec<Option<Term>> =
                    (0..3).map(|i| (known >> i & 1 == 1).then(&mut term)).collect();
                let want: Vec<&Vec<Term>> = rows.iter().filter(|t| agrees(&args, t)).collect();
                assert_eq!(relation.agreeing(&args).collect::<Vec<_>>(), want, "{args:?}");
                found[want.len().min(2)] += 1;
            }
        }
        assert!(found.iter().all(|n| *n > 1_000), "{found:?}");
    }
}
