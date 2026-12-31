//! Versions of a set of tables, with branches, merges and time.
//!
//! This crate knows nothing about Herbrand: a table has a name `K` and contains rows `T`,
//! and all it asks of them is an order. The caller also brings:
//!
//! - an [`Invariant`], which every version satisfies;
//! - a note `N` for each version, such as its author and its sources;
//! - the time: there is no clock here, so the same calls always give the same history.
//!
//! ```
//! use herbrand_history::{History, State, Time, table};
//!
//! // No more than two rows in a table.
//! let small = |s: &State<&str, i32>| match s.values().all(|t| t.len() <= 2) {
//!     true => Ok(()),
//!     false => Err("too many rows"),
//! };
//! let mut h = History::start(small, "main", [table("t", [1])], "first", Time(10)).unwrap();
//! h.commit("main", [table("t", [1, 2])], "second", Time(20)).unwrap();
//!
//! let before = h.as_of("main", Time(15)).unwrap().unwrap();
//! assert_eq!(h.version(before).note, "first");
//! assert!(h.commit("main", [table("t", [1, 2, 3])], "third", Time(30)).is_err());
//! ```
//!
//! # What always holds
//!
//! 1. Every version satisfies the invariant. A refused operation changes nothing.
//! 2. A version never changes, and is never lost. [`History::compress`] changes how it is
//!    kept, not what it says.
//! 3. A branch only moves to a version whose first parent is where it was. So the first
//!    parents tell what the branch contained at any time: this is what [`History::as_of`]
//!    reads. This is why a merge is always a new version: there is no "fast-forward".
//! 4. Time never goes back from a version to the next one.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

/// When a version was recorded. Only the order matters here; by convention, these are
/// milliseconds since 1970, UTC.
///
/// This is not the date from which a price applies. That one belongs to the data, as a
/// column.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Time(pub i64);

/// The rows of a table. Versions share the tables that did not change.
pub type Table<T> = Arc<BTreeSet<T>>;

/// All the tables at one moment. A table that is absent was never given, which is not the
/// same as a table without rows.
pub type State<K, T> = BTreeMap<K, Table<T>>;

/// A table and its rows, as [`History::commit`] takes them.
pub fn table<K, T: Ord>(name: K, rows: impl IntoIterator<Item = T>) -> (K, Table<T>) {
    (name, Arc::new(rows.into_iter().collect()))
}

/// What every version must satisfy. A function from a state to a result is one.
pub trait Invariant<K, T> {
    type Error;
    fn check(&self, state: &State<K, T>) -> Result<(), Self::Error>;
}

impl<K, T, E, F: Fn(&State<K, T>) -> Result<(), E>> Invariant<K, T> for F {
    type Error = E;
    fn check(&self, state: &State<K, T>) -> Result<(), E> {
        self(state)
    }
}

/// Names a version of the history that gave it. Using it with another history is a
/// mistake that is not detected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(usize);

#[derive(Debug)]
pub struct Version<K, T, N> {
    /// None for the first version, two for a merge. The first one is where the branch was.
    pub parents: Vec<Id>,
    pub time: Time,
    pub note: N,
    /// Read with [`History::state`].
    tables: BTreeMap<K, Kept<T>>,
}

/// How a version keeps one of its tables.
#[derive(Debug)]
enum Kept<T> {
    Whole(Table<T>),
    /// What changed since the first parent, which always has this table too.
    Since(Changes<T>),
}

/// After [`History::compress`], one version out of this many is still kept whole, so that
/// reading any version follows fewer steps than this.
const WHOLE_EVERY: usize = 32;

/// Why an operation is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused<E> {
    /// The invariant does not hold.
    Broken(E),
    UnknownBranch(String),
    BranchExists(String),
    /// A version cannot be older than those it comes from.
    TimeGoesBack {
        last: Time,
        given: Time,
    },
    /// The branches were merged into each other in two ways, so there is no single version
    /// to compare them with. Merging one of the older versions first solves this.
    NoSingleAncestor,
}

impl<E: fmt::Display> fmt::Display for Refused<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Broken(e) => write!(f, "{e}"),
            Refused::UnknownBranch(b) => write!(f, "there is no branch `{b}`"),
            Refused::BranchExists(b) => write!(f, "the branch `{b}` already exists"),
            Refused::TimeGoesBack { last, given } => {
                write!(f, "the time {} is before {}, the time of a parent", given.0, last.0)
            }
            Refused::NoSingleAncestor => write!(f, "the branches have no single common ancestor"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> std::error::Error for Refused<E> {}

/// The rows of one table that differ between two versions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Changes<T> {
    pub added: BTreeSet<T>,
    pub removed: BTreeSet<T>,
}

impl<T: Ord + Clone> Changes<T> {
    fn between(from: &BTreeSet<T>, to: &BTreeSet<T>) -> Changes<T> {
        Changes { added: to - from, removed: from - to }
    }

    fn len(&self) -> usize {
        self.added.len() + self.removed.len()
    }
}

pub struct History<K, T, N, I> {
    invariant: I,
    /// A version comes after its parents.
    versions: Vec<Version<K, T, N>>,
    branches: BTreeMap<String, Id>,
}

impl<K: Ord + Clone, T: Ord + Clone, N, I: Invariant<K, T>> History<K, T, N, I> {
    /// The first version, and the branch that contains it. All the others come from it, so
    /// two branches always have a common ancestor.
    pub fn start(
        invariant: I,
        branch: &str,
        tables: impl IntoIterator<Item = (K, Table<T>)>,
        note: N,
        time: Time,
    ) -> Result<Self, Refused<I::Error>> {
        let mut history = History { invariant, versions: Vec::new(), branches: BTreeMap::new() };
        history.record(branch, vec![], tables.into_iter().collect(), note, time)?;
        Ok(history)
    }

    /// A new branch, which starts at an existing version.
    pub fn branch(&mut self, name: &str, at: Id) -> Result<(), Refused<I::Error>> {
        if self.branches.contains_key(name) {
            return Err(Refused::BranchExists(name.into()));
        }
        self.branches.insert(name.into(), at);
        Ok(())
    }

    pub fn branches(&self) -> impl Iterator<Item = (&str, Id)> {
        self.branches.iter().map(|(name, id)| (name.as_str(), *id))
    }

    /// The last version of a branch.
    pub fn tip(&self, branch: &str) -> Result<Id, Refused<I::Error>> {
        self.branches.get(branch).copied().ok_or_else(|| Refused::UnknownBranch(branch.into()))
    }

    pub fn version(&self, id: Id) -> &Version<K, T, N> {
        &self.versions[id.0]
    }

    /// All the tables of a version.
    pub fn state(&self, id: Id) -> State<K, T> {
        let names = self.version(id).tables.keys();
        names.map(|name| (name.clone(), self.table(id, name))).collect()
    }

    /// A table that this version has.
    fn table(&self, mut id: Id, name: &K) -> Table<T> {
        let mut since = Vec::new();
        let whole = loop {
            let version = self.version(id);
            match &version.tables[name] {
                Kept::Whole(rows) => break rows,
                Kept::Since(changes) => since.push(changes),
            }
            id = version.parents[0];
        };
        if since.iter().all(|c| c.len() == 0) {
            return whole.clone();
        }
        let mut rows = BTreeSet::clone(whole);
        for changes in since.into_iter().rev() {
            rows.retain(|row| !changes.removed.contains(row));
            rows.extend(changes.added.iter().cloned());
        }
        Arc::new(rows)
    }

    /// Takes less memory, and loses nothing: every question has the same answer as before.
    ///
    /// A table is then kept as its changes since the first parent. It stays whole when the
    /// changes are not smaller, at the tip of a branch, and at regular steps, so that
    /// reading an old version stays fast. What is committed later is whole until the next
    /// call.
    pub fn compress(&mut self) {
        let tips: BTreeSet<Id> = self.branches.values().copied().collect();
        // Number of first parents before each version. It never changes, so the versions
        // that stay whole are the same at each call.
        let mut depth = vec![0_usize; self.versions.len()];
        for i in 0..self.versions.len() {
            let Some(&parent) = self.versions[i].parents.first() else { continue };
            depth[i] = depth[parent.0] + 1;
            if depth[i].is_multiple_of(WHOLE_EVERY) || tips.contains(&Id(i)) {
                continue;
            }
            let mut smaller = Vec::new();
            for (name, kept) in &self.versions[i].tables {
                let Kept::Whole(rows) = kept else { continue };
                if self.version(parent).tables.contains_key(name) {
                    let changes = Changes::between(&self.table(parent, name), rows);
                    if changes.len() < rows.len() {
                        smaller.push((name.clone(), Kept::Since(changes)));
                    }
                }
            }
            self.versions[i].tables.extend(smaller);
        }
    }

    /// The number of rows in memory, where a table shared by several versions counts once.
    pub fn rows_kept(&self) -> usize {
        let mut seen = BTreeSet::new();
        let kept = self.versions.iter().flat_map(|v| v.tables.values());
        kept.map(|kept| match kept {
            Kept::Whole(rows) if seen.insert(Arc::as_ptr(rows)) => rows.len(),
            Kept::Whole(_) => 0,
            Kept::Since(changes) => changes.len(),
        })
        .sum()
    }

    /// Replaces the tables that are given, and keeps the others as they are.
    pub fn commit(
        &mut self,
        branch: &str,
        tables: impl IntoIterator<Item = (K, Table<T>)>,
        note: N,
        time: Time,
    ) -> Result<Id, Refused<I::Error>> {
        let tip = self.tip(branch)?;
        let mut state = self.state(tip);
        state.extend(tables);
        self.record(branch, vec![tip], state, note, time)
    }

    /// Brings into a branch what another one changed since their common ancestor. `None`
    /// when there is nothing to bring.
    ///
    /// A row that one side added or removed is added or removed. This never fails by itself:
    /// a conflict is a result that breaks the invariant.
    pub fn merge(
        &mut self,
        into: &str,
        from: &str,
        note: N,
        time: Time,
    ) -> Result<Option<Id>, Refused<I::Error>> {
        let (ours, theirs) = (self.tip(into)?, self.tip(from)?);
        let base = self.common_ancestor(ours, theirs).ok_or(Refused::NoSingleAncestor)?;
        if base == theirs {
            return Ok(None);
        }
        let [base, a, b] = [base, ours, theirs].map(|id| self.state(id));
        let state = merged(&base, &a, &b);
        self.record(into, vec![ours, theirs], state, note, time).map(Some)
    }

    /// What a branch contained at a given time: its last version that is not after it.
    /// `None` when the history starts later.
    ///
    /// What came from another branch counts from the merge, not from the day it was written
    /// there. Before a branch existed, this is what the branch it comes from contained.
    pub fn as_of(&self, branch: &str, time: Time) -> Result<Option<Id>, Refused<I::Error>> {
        Ok(self.log(branch)?.find(|id| self.version(*id).time <= time))
    }

    /// The versions that a branch went through, the last one first.
    pub fn log(&self, branch: &str) -> Result<impl Iterator<Item = Id>, Refused<I::Error>> {
        let tip = self.tip(branch)?;
        Ok(std::iter::successors(Some(tip), |id| self.version(*id).parents.first().copied()))
    }

    /// The tables whose rows differ, from one version to another. A table that only one
    /// version has is there too, even without rows.
    pub fn diff(&self, from: Id, to: Id) -> BTreeMap<K, Changes<T>> {
        let (from, to) = (self.state(from), self.state(to));
        let none = BTreeSet::new();
        let names: BTreeSet<&K> = from.keys().chain(to.keys()).collect();
        let mut out = BTreeMap::new();
        for name in names {
            let (a, b) = (from.get(name), to.get(name));
            if a == b {
                continue;
            }
            let (a, b) = (a.map_or(&none, |t| &**t), b.map_or(&none, |t| &**t));
            out.insert(name.clone(), Changes::between(a, b));
        }
        out
    }

    /// The only place where a version is added and a branch moves.
    fn record(
        &mut self,
        branch: &str,
        parents: Vec<Id>,
        state: State<K, T>,
        note: N,
        time: Time,
    ) -> Result<Id, Refused<I::Error>> {
        if let Some(last) = parents.iter().map(|p| self.version(*p).time).max()
            && time < last
        {
            return Err(Refused::TimeGoesBack { last, given: time });
        }
        self.invariant.check(&state).map_err(Refused::Broken)?;
        let id = Id(self.versions.len());
        let tables = state.into_iter().map(|(name, rows)| (name, Kept::Whole(rows))).collect();
        self.versions.push(Version { parents, time, note, tables });
        self.branches.insert(branch.into(), id);
        Ok(id)
    }

    /// The version and all those it comes from.
    fn ancestors(&self, id: Id) -> BTreeSet<Id> {
        let mut found = BTreeSet::new();
        let mut left = vec![id];
        while let Some(id) = left.pop() {
            if found.insert(id) {
                left.extend(&self.version(id).parents);
            }
        }
        found
    }

    /// The common ancestor that comes from all the others, if there is one.
    fn common_ancestor(&self, a: Id, b: Id) -> Option<Id> {
        let common: BTreeSet<Id> = &self.ancestors(a) & &self.ancestors(b);
        let last = *common.last()?;
        common.is_subset(&self.ancestors(last)).then_some(last)
    }
}

/// Keeps what both sides have, and what one side added.
fn merged<K: Ord + Clone, T: Ord + Clone>(
    base: &State<K, T>,
    a: &State<K, T>,
    b: &State<K, T>,
) -> State<K, T> {
    let none = Arc::new(BTreeSet::new());
    let names: BTreeSet<&K> = a.keys().chain(b.keys()).collect();
    let merge = |name: &K| {
        let [base, a, b] = [base, a, b].map(|s| s.get(name).unwrap_or(&none));
        if b == base || a == b {
            return a.clone();
        }
        if a == base {
            return b.clone();
        }
        let kept = a.union(b).filter(|x| match (a.contains(x), b.contains(x)) {
            (true, true) => true,
            _ => !base.contains(x),
        });
        Arc::new(kept.cloned().collect())
    };
    names.into_iter().map(|name| (name.clone(), merge(name))).collect()
}
