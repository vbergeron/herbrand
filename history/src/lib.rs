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
//! let small = |s: &State<&str, i32>, _: &&str| match s.values().all(|t| t.len() <= 2) {
//!     true => Ok(()),
//!     false => Err("too many rows"),
//! };
//! let mut h = History::start(small, "main", [table("t", [1])], "first", Time(10)).unwrap();
//! h.commit("main", [table("t", [1, 2])], "second", Time(20)).unwrap();
//!
//! let before = h.as_of("main", Time(15)).unwrap().unwrap();
//! assert_eq!(h.version(before).unwrap().note, "first");
//! assert!(h.commit("main", [table("t", [1, 2, 3])], "third", Time(30)).is_err());
//! ```
//!
//! # What always holds
//!
//! 1. Every version satisfies the invariant. A refused operation changes nothing.
//! 2. A version never changes. [`History::compress`] changes how it is kept, not what it
//!    says. Only [`History::prune`] loses versions, and a question about what was lost is
//!    refused, never answered wrongly.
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

/// What every version must satisfy. A function from a state and a note to a result is one.
///
/// The note can say what the state is checked against, when this changes with time.
pub trait Invariant<K, T, N> {
    type Error;
    fn check(&self, state: &State<K, T>, note: &N) -> Result<(), Self::Error>;
}

impl<K, T, N, E, F: Fn(&State<K, T>, &N) -> Result<(), E>> Invariant<K, T, N> for F {
    type Error = E;
    fn check(&self, state: &State<K, T>, note: &N) -> Result<(), E> {
        self(state, note)
    }
}

/// Names a version of the history that gave it. Using it with another history is a
/// mistake that is not detected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(usize);

#[derive(Debug, Clone)]
pub struct Version<K, T, N> {
    /// None for the first version, two for a merge. The first one is where the branch was.
    /// After [`History::prune`], the closest versions that are left, for the oldest ones.
    pub parents: Vec<Id>,
    pub time: Time,
    pub note: N,
    /// Read with [`History::state`].
    tables: BTreeMap<K, Kept<T>>,
    /// The number of first parents when it was recorded.
    depth: usize,
}

/// How a version keeps one of its tables.
#[derive(Debug, Clone)]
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
    UnknownVersion(Id),
    /// The versions before this time were pruned.
    Forgotten {
        before: Time,
    },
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
            Refused::UnknownVersion(id) => write!(f, "there is no version {}", id.0),
            Refused::Forgotten { before } => {
                write!(f, "what happened before the time {} is forgotten", before.0)
            }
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

/// What [`History::prune`] loses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pruned {
    pub versions: BTreeSet<Id>,
    /// The branches that are deleted, because their last version is lost.
    pub branches: BTreeMap<String, Id>,
    /// The versions that are older than the limit, and that stay because they are needed.
    pub older_kept: BTreeSet<Id>,
}

#[derive(Clone)]
pub struct History<K, T, N, I> {
    invariant: I,
    /// A version comes after its parents.
    versions: BTreeMap<Id, Version<K, T, N>>,
    /// The next version. A number is never used twice, even after a pruning.
    next: Id,
    branches: BTreeMap<String, Id>,
    forgotten: Option<Time>,
}

impl<K: Ord + Clone, T: Ord + Clone, N, I: Invariant<K, T, N>> History<K, T, N, I> {
    /// The first version, and the branch that contains it. All the others come from it, so
    /// two branches always have a common ancestor.
    pub fn start(
        invariant: I,
        branch: &str,
        tables: impl IntoIterator<Item = (K, Table<T>)>,
        note: N,
        time: Time,
    ) -> Result<Self, Refused<I::Error>> {
        let mut history = History {
            invariant,
            versions: BTreeMap::new(),
            next: Id(0),
            branches: BTreeMap::new(),
            forgotten: None,
        };
        history.record(branch, vec![], tables.into_iter().collect(), note, time)?;
        Ok(history)
    }

    /// A new branch, which starts at an existing version.
    pub fn branch(&mut self, name: &str, at: Id) -> Result<(), Refused<I::Error>> {
        if self.branches.contains_key(name) {
            return Err(Refused::BranchExists(name.into()));
        }
        if !self.versions.contains_key(&at) {
            return Err(Refused::UnknownVersion(at));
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

    /// `None` when it was pruned.
    pub fn version(&self, id: Id) -> Option<&Version<K, T, N>> {
        self.versions.get(&id)
    }

    /// For a version that is known to be there.
    fn get(&self, id: Id) -> &Version<K, T, N> {
        &self.versions[&id]
    }

    /// All the tables of a version. `None` when it was pruned.
    pub fn state(&self, id: Id) -> Option<State<K, T>> {
        self.versions.contains_key(&id).then(|| self.tables(id))
    }

    fn tables(&self, id: Id) -> State<K, T> {
        let names = self.get(id).tables.keys();
        names.map(|name| (name.clone(), self.table(id, name))).collect()
    }

    /// A table that this version has.
    fn table(&self, mut id: Id, name: &K) -> Table<T> {
        let mut since = Vec::new();
        let whole = loop {
            let version = self.get(id);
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
        let ids: Vec<Id> = self.versions.keys().copied().collect();
        for id in ids {
            let version = self.get(id);
            let Some(&parent) = version.parents.first() else { continue };
            if version.depth.is_multiple_of(WHOLE_EVERY) || tips.contains(&id) {
                continue;
            }
            let mut smaller = Vec::new();
            for (name, kept) in &version.tables {
                let Kept::Whole(rows) = kept else { continue };
                if self.get(parent).tables.contains_key(name) {
                    let changes = Changes::between(&self.table(parent, name), rows);
                    if changes.len() < rows.len() {
                        smaller.push((name.clone(), Kept::Since(changes)));
                    }
                }
            }
            self.change(id).tables.extend(smaller);
        }
    }

    fn change(&mut self, id: Id) -> &mut Version<K, T, N> {
        self.versions.get_mut(&id).expect("the version is there")
    }

    /// What [`History::prune`] would lose with the same arguments. Changes nothing.
    pub fn prune_dry_run(&self, main: &str, before: Time) -> Result<Pruned, Refused<I::Error>> {
        // What was recorded since the limit, and what each of these versions started from:
        // it was still true at the limit.
        let mut kept = BTreeSet::from([self.tip(main)?]);
        for (id, version) in self.versions.iter().filter(|(_, v)| v.time >= before) {
            kept.insert(*id);
            kept.extend(&version.parents);
        }
        // And where two of these versions part, or a later merge would start from a wrong
        // ancestor. `below` has the closest version that is kept among the descendants.
        let mut below: BTreeMap<Id, Id> = BTreeMap::new();
        for (id, version) in self.versions.iter().rev() {
            let closest = if kept.contains(id) { *id } else { *below.get(id).unwrap_or(id) };
            if !kept.contains(&closest) {
                continue;
            }
            for parent in &version.parents {
                if *below.entry(*parent).or_insert(closest) != closest {
                    kept.insert(*parent);
                }
            }
        }
        let lost = |id: &Id| !kept.contains(id);
        Ok(Pruned {
            versions: self.versions.keys().copied().filter(lost).collect(),
            branches: (self.branches.iter())
                .filter(|(_, tip)| lost(tip))
                .map(|(name, tip)| (name.clone(), *tip))
                .collect(),
            older_kept: kept.iter().copied().filter(|id| self.get(*id).time < before).collect(),
        })
    }

    /// Forgets what was recorded before a time. This cannot be undone:
    /// [`History::prune_dry_run`] tells what would be lost.
    ///
    /// - From this time on, [`History::as_of`] gives the same answers. Before it, it refuses.
    /// - A branch whose last version is lost is deleted, even if it was never merged. The
    ///   branch `main` never is: its last version stays, however old.
    /// - The other branches merge as before.
    ///
    /// So some older versions stay: those that were still current at this time, and those
    /// where the branches part.
    pub fn prune(&mut self, main: &str, before: Time) -> Result<Pruned, Refused<I::Error>> {
        let pruned = self.prune_dry_run(main, before)?;
        if pruned.versions.is_empty() {
            return Ok(pruned);
        }
        // For each version, the closest ones that stay, itself included. The first parents
        // come first.
        let mut closest: BTreeMap<Id, Vec<Id>> = BTreeMap::new();
        let mut moved = Vec::new();
        for (id, version) in &self.versions {
            let mut parents: Vec<Id> = Vec::new();
            for parent in version.parents.iter().flat_map(|p| &closest[p]) {
                if !parents.contains(parent) {
                    parents.push(*parent);
                }
            }
            if pruned.versions.contains(id) {
                closest.insert(*id, parents);
                continue;
            }
            closest.insert(*id, vec![*id]);
            if parents != version.parents {
                // Its changes were relative to a version that goes away.
                moved.push((*id, parents, self.tables(*id)));
            }
        }
        for (id, parents, state) in moved {
            let version = self.change(id);
            version.parents = parents;
            version.tables = whole(state);
        }
        self.versions.retain(|id, _| !pruned.versions.contains(id));
        self.branches.retain(|name, _| !pruned.branches.contains_key(name));
        // When nothing was recorded since the limit, the last version is all that is left,
        // and what it says is known from its own time.
        let last = self.branches.values().map(|tip| self.get(*tip).time).max();
        self.forgotten = self.forgotten.max(last.map(|last| last.min(before)));
        Ok(pruned)
    }

    /// The number of rows in memory, where a table shared by several versions counts once.
    pub fn rows_kept(&self) -> usize {
        let mut seen = BTreeSet::new();
        let kept = self.versions.values().flat_map(|v| v.tables.values());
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
        let mut state = self.tables(tip);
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
        let [base, a, b] = [base, ours, theirs].map(|id| self.tables(id));
        let state = merged(&base, &a, &b);
        self.record(into, vec![ours, theirs], state, note, time).map(Some)
    }

    /// What a branch contained at a given time: its last version that is not after it.
    /// `None` when the history starts later, and an error when this time was pruned.
    ///
    /// What came from another branch counts from the merge, not from the day it was written
    /// there. Before a branch existed, this is what the branch it comes from contained.
    pub fn as_of(&self, branch: &str, time: Time) -> Result<Option<Id>, Refused<I::Error>> {
        let mut log = self.log(branch)?;
        if let Some(before) = self.forgotten.filter(|before| time < *before) {
            return Err(Refused::Forgotten { before });
        }
        Ok(log.find(|id| self.get(*id).time <= time))
    }

    /// The versions that a branch went through, the last one first. After a pruning, it
    /// ends with the one that was current at the limit.
    pub fn log(&self, branch: &str) -> Result<impl Iterator<Item = Id>, Refused<I::Error>> {
        let tip = self.tip(branch)?;
        Ok(std::iter::successors(Some(tip), |id| {
            let version = self.get(*id);
            let known = self.forgotten.is_none_or(|before| version.time >= before);
            version.parents.first().copied().filter(|_| known)
        }))
    }

    /// The tables whose rows differ, from one version to another. A table that only one
    /// version has is there too, even without rows. `None` when a version was pruned.
    pub fn diff(&self, from: Id, to: Id) -> Option<BTreeMap<K, Changes<T>>> {
        let (from, to) = (self.state(from)?, self.state(to)?);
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
        Some(out)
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
        if let Some(last) = parents.iter().map(|p| self.get(*p).time).max()
            && time < last
        {
            return Err(Refused::TimeGoesBack { last, given: time });
        }
        self.invariant.check(&state, &note).map_err(Refused::Broken)?;
        let id = self.next;
        self.next = Id(id.0 + 1);
        let depth = parents.first().map_or(0, |p| self.get(*p).depth + 1);
        self.versions.insert(id, Version { parents, time, note, tables: whole(state), depth });
        self.branches.insert(branch.into(), id);
        Ok(id)
    }

    /// The version and all those it comes from.
    fn ancestors(&self, id: Id) -> BTreeSet<Id> {
        let mut found = BTreeSet::new();
        let mut left = vec![id];
        while let Some(id) = left.pop() {
            if found.insert(id) {
                left.extend(&self.get(id).parents);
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

fn whole<K: Ord, T>(state: State<K, T>) -> BTreeMap<K, Kept<T>> {
    state.into_iter().map(|(name, rows)| (name, Kept::Whole(rows))).collect()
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
