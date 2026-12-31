//! Versions of a set of tables, with branches, merges and time.
//!
//! This crate knows nothing about Herbrand: a table has a name `K` and contains rows `T`,
//! and all it asks of them is an order. The caller also brings:
//!
//! - an [`Invariant`], which tells whether a version is in conflict;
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
//! let mut h = History::start(small, "main", [table("t", [1])], "first", Time(10));
//! h.commit("main", [table("t", [1, 2])], "second", Time(20)).unwrap();
//! h.commit("main", [table("t", [1, 2, 3])], "third", Time(30)).unwrap();
//!
//! let note = |id: Option<_>| h.version(id.unwrap()).unwrap().note;
//! assert_eq!(note(h.as_of("main", Time(15)).unwrap()), "first");
//!
//! let last = h.as_of("main", Time(40)).unwrap().unwrap();
//! assert_eq!(h.version(last).unwrap().conflict, Some("too many rows"));
//! assert_eq!(note(h.valid_as_of("main", Time(40)).unwrap()), "second");
//! ```
//!
//! # What always holds
//!
//! 1. A version that breaks the invariant is recorded, with the reason: it is a conflict,
//!    and a later version can solve it. So a merge never fails. **Whoever reads a version
//!    must look at [`Version::conflict`]**; [`History::valid_as_of`] skips the conflicts.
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

mod digest;
pub mod store;
pub mod tree;
pub use digest::Digest;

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

/// What a version must satisfy, or it is in conflict. A function from a state and a note to
/// a result is one.
///
/// The note can say what the state is checked against, when this changes with time.
pub trait Invariant<K, T, N> {
    type Error;
    fn check(&self, state: &State<K, T>, note: &N) -> Result<(), Self::Error>;

    /// The same answer as `check`, for an invariant that can find it faster from what
    /// changed. It is also told the version, to remember what it computed.
    fn check_step(&self, step: &Step<'_, K, T, N, Self::Error>) -> Result<(), Self::Error> {
        self.check(step.state, step.note)
    }
}

/// A version that is about to be recorded.
pub struct Step<'a, K, T, N, E> {
    pub id: Id,
    pub state: &'a State<K, T>,
    pub note: &'a N,
    /// `None` for the first version.
    pub before: Option<Before<'a, K, T, N, E>>,
}

/// The first parent of a version, and what changed since.
pub struct Before<'a, K, T, N, E> {
    pub id: Id,
    pub note: &'a N,
    pub conflict: Option<&'a E>,
    pub changes: BTreeMap<K, Changes<T>>,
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
pub struct Version<K, T, N, E> {
    /// None for the first version, two for a merge. The first one is where the branch was.
    /// After [`History::prune`], the closest versions that are left, for the oldest ones.
    pub parents: Vec<Id>,
    pub time: Time,
    pub note: N,
    /// Why the invariant does not hold, if so. It was checked when the version was recorded.
    pub conflict: Option<E>,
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
pub enum Refused {
    UnknownBranch(String),
    BranchExists(String),
    UnknownVersion(Id),
    /// A row to add is already there, or a row to remove is not: the changes were computed
    /// from something else than the last version.
    NotFromHere,
    /// The versions before this time were pruned.
    Forgotten {
        before: Time,
    },
    /// A version cannot be older than those it comes from.
    TimeGoesBack {
        last: Time,
        given: Time,
    },
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::UnknownBranch(b) => write!(f, "there is no branch `{b}`"),
            Refused::BranchExists(b) => write!(f, "the branch `{b}` already exists"),
            Refused::NotFromHere => write!(f, "these changes do not start from the last version"),
            Refused::UnknownVersion(id) => write!(f, "there is no version {}", id.0),
            Refused::Forgotten { before } => {
                write!(f, "what happened before the time {} is forgotten", before.0)
            }
            Refused::TimeGoesBack { last, given } => {
                write!(f, "the time {} is before {}, the time of a parent", given.0, last.0)
            }
        }
    }
}

impl std::error::Error for Refused {}

/// The rows of one table that differ between two versions.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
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
pub struct History<K, T, N, I: Invariant<K, T, N>> {
    invariant: I,
    /// A version comes after its parents.
    versions: BTreeMap<Id, Version<K, T, N, I::Error>>,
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
    ) -> Self {
        let mut history = History {
            invariant,
            versions: BTreeMap::new(),
            next: Id(0),
            branches: BTreeMap::new(),
            forgotten: None,
        };
        history.record(branch, vec![], tables.into_iter().collect(), note, time);
        history
    }

    /// For an invariant that remembers what it computed.
    pub fn invariant(&self) -> &I {
        &self.invariant
    }

    /// A new branch, which starts at an existing version.
    pub fn branch(&mut self, name: &str, at: Id) -> Result<(), Refused> {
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
    pub fn tip(&self, branch: &str) -> Result<Id, Refused> {
        self.branches.get(branch).copied().ok_or_else(|| Refused::UnknownBranch(branch.into()))
    }

    /// `None` when it was pruned.
    pub fn version(&self, id: Id) -> Option<&Version<K, T, N, I::Error>> {
        self.versions.get(&id)
    }

    /// For a version that is known to be there.
    fn get(&self, id: Id) -> &Version<K, T, N, I::Error> {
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
            self.get_mut(id).tables.extend(smaller);
        }
    }

    fn get_mut(&mut self, id: Id) -> &mut Version<K, T, N, I::Error> {
        self.versions.get_mut(&id).expect("the version is there")
    }

    /// What [`History::prune`] would lose with the same arguments. Changes nothing.
    pub fn prune_dry_run(&self, main: &str, before: Time) -> Result<Pruned, Refused> {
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
        // Behind an old conflict, the last valid version of the branch, for `valid_as_of`.
        let mut searched: BTreeSet<Id> = BTreeSet::new();
        for (id, version) in self.versions.iter().rev() {
            if searched.contains(id) && version.conflict.is_none() {
                kept.insert(*id);
            }
            let old = kept.contains(id) && version.time < before;
            if version.conflict.is_some() && (old || searched.contains(id)) {
                searched.extend(version.parents.first());
            }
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
    /// - From this time on, [`History::as_of`] and [`History::valid_as_of`] give the same
    ///   answers. Before it, they refuse.
    /// - A branch whose last version is lost is deleted, even if it was never merged. The
    ///   branch `main` never is: its last version stays, however old.
    /// - The other branches merge as before.
    ///
    /// So some older versions stay: those that were still current at this time, those where
    /// the branches part, and the last valid one behind a conflict.
    pub fn prune(&mut self, main: &str, before: Time) -> Result<Pruned, Refused> {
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
            let version = self.get_mut(id);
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

    /// Replaces the tables that are given, and keeps the others as they are. The result may
    /// be in conflict, or solve one.
    pub fn commit(
        &mut self,
        branch: &str,
        tables: impl IntoIterator<Item = (K, Table<T>)>,
        note: N,
        time: Time,
    ) -> Result<Id, Refused> {
        let tip = self.tip(branch)?;
        self.not_before(&[tip], time)?;
        let mut state = self.tables(tip);
        state.extend(tables);
        Ok(self.record(branch, vec![tip], state, note, time))
    }

    /// Adds and removes some rows, and keeps all the others. A table that did not exist is
    /// created. The changes must be real ones, or nothing is recorded: a source that is
    /// wrong about what is there is probably late.
    pub fn change(
        &mut self,
        branch: &str,
        changes: impl IntoIterator<Item = (K, Changes<T>)>,
        note: N,
        time: Time,
    ) -> Result<Id, Refused> {
        let tip = self.tip(branch)?;
        self.not_before(&[tip], time)?;
        let mut state = self.tables(tip);
        for (name, changes) in changes {
            let rows = state.entry(name).or_default();
            if !changes.removed.is_subset(rows) || !changes.added.is_disjoint(rows) {
                return Err(Refused::NotFromHere);
            }
            if changes.len() > 0 {
                *rows = Arc::new(&(&**rows - &changes.removed) | &changes.added);
            }
        }
        Ok(self.record(branch, vec![tip], state, note, time))
    }

    /// Takes a table away, as if it was never given. To only empty it, commit it without rows.
    pub fn remove(&mut self, branch: &str, name: &K, note: N, time: Time) -> Result<Id, Refused> {
        let tip = self.tip(branch)?;
        self.not_before(&[tip], time)?;
        let mut state = self.tables(tip);
        state.remove(name);
        Ok(self.record(branch, vec![tip], state, note, time))
    }

    /// Brings into a branch what another one changed since their common ancestor. `None`
    /// when there is nothing to bring.
    ///
    /// A row that one side added or removed is added or removed, so there is always a result.
    /// It is in conflict when it breaks the invariant, whether or not the branches do.
    pub fn merge(
        &mut self,
        into: &str,
        from: &str,
        note: N,
        time: Time,
    ) -> Result<Option<Id>, Refused> {
        let (ours, theirs) = (self.tip(into)?, self.tip(from)?);
        let (a, b) = (self.ancestors(ours), self.ancestors(theirs));
        if a.contains(&theirs) {
            return Ok(None);
        }
        self.not_before(&[ours, theirs], time)?;
        let state = merged(&self.base(&a, &b), &self.tables(ours), &self.tables(theirs));
        Ok(Some(self.record(into, vec![ours, theirs], state, note, time)))
    }

    /// What a branch contained at a given time: its last version that is not after it.
    /// `None` when the history starts later, and an error when this time was pruned.
    ///
    /// What came from another branch counts from the merge, not from the day it was written
    /// there. Before a branch existed, this is what the branch it comes from contained.
    pub fn as_of(&self, branch: &str, time: Time) -> Result<Option<Id>, Refused> {
        let mut log = self.log(branch)?;
        if let Some(before) = self.forgotten.filter(|before| time < *before) {
            return Err(Refused::Forgotten { before });
        }
        Ok(log.find(|id| self.get(*id).time <= time))
    }

    /// The last version of a branch that is not after a time and not in conflict. It can be
    /// older than what [`History::as_of`] gives: whoever uses it should say so.
    pub fn valid_as_of(&self, branch: &str, time: Time) -> Result<Option<Id>, Refused> {
        let last = self.as_of(branch, time)?;
        // Not `log`, which stops at the limit of a pruning.
        let mut before = std::iter::successors(last, |id| self.get(*id).parents.first().copied());
        Ok(before.find(|id| self.get(*id).conflict.is_none()))
    }

    /// The versions that a branch went through, the last one first. After a pruning, it
    /// ends with the one that was current at the limit.
    pub fn log(&self, branch: &str) -> Result<impl Iterator<Item = Id>, Refused> {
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
        Some(differences(&self.state(from)?, &self.state(to)?))
    }

    /// Names the content of each table of a version. The note and the time are not in it, so
    /// two versions with the same rows have the same digests.
    ///
    /// `bytes` writes a row: two different rows of a table must never give the same bytes.
    pub fn digests<B: AsRef<[u8]>>(
        &self,
        id: Id,
        bytes: impl Fn(&T) -> B,
    ) -> Option<BTreeMap<K, Digest>> {
        let digest = |rows: &Table<T>| Digest::of(rows.iter().map(&bytes));
        Some(self.state(id)?.into_iter().map(|(name, rows)| (name, digest(&rows))).collect())
    }

    fn not_before(&self, parents: &[Id], time: Time) -> Result<(), Refused> {
        match parents.iter().map(|p| self.get(*p).time).max() {
            Some(last) if time < last => Err(Refused::TimeGoesBack { last, given: time }),
            _ => Ok(()),
        }
    }

    /// The only place where a version is added and a branch moves.
    fn record(
        &mut self,
        branch: &str,
        parents: Vec<Id>,
        state: State<K, T>,
        note: N,
        time: Time,
    ) -> Id {
        let id = self.next;
        let before = parents.first().map(|parent| {
            let version = self.get(*parent);
            Before {
                id: *parent,
                note: &version.note,
                conflict: version.conflict.as_ref(),
                changes: differences(&self.tables(*parent), &state),
            }
        });
        let step = Step { id, state: &state, note: &note, before };
        let conflict = self.invariant.check_step(&step).err();
        self.next = Id(id.0 + 1);
        let depth = parents.first().map_or(0, |p| self.get(*p).depth + 1);
        let tables = whole(state);
        self.versions.insert(id, Version { parents, time, note, conflict, tables, depth });
        self.branches.insert(branch.into(), id);
        id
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

    /// What two sides, given with all their ancestors, have in common.
    ///
    /// It is their last common ancestor. There are several when branches were merged into
    /// each other in a crossed way: then it is the merge of these ancestors, which is not
    /// recorded.
    fn base(&self, a: &BTreeSet<Id>, b: &BTreeSet<Id>) -> State<K, T> {
        let mut common = a & b;
        let mut result: Option<(State<K, T>, BTreeSet<Id>)> = None;
        while let Some(last) = common.last().copied() {
            let ancestors = self.ancestors(last);
            common = &common - &ancestors;
            let state = self.tables(last);
            result = Some(match result {
                None => (state, ancestors),
                Some((other, others)) => {
                    let base = self.base(&others, &ancestors);
                    (merged(&base, &other, &state), &others | &ancestors)
                }
            });
        }
        result.expect("every version comes from the first one").0
    }
}

fn differences<K: Ord + Clone, T: Ord + Clone>(
    from: &State<K, T>,
    to: &State<K, T>,
) -> BTreeMap<K, Changes<T>> {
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

fn whole<K: Ord, T>(state: State<K, T>) -> BTreeMap<K, Kept<T>> {
    state.into_iter().map(|(name, rows)| (name, Kept::Whole(rows))).collect()
}

/// Keeps what both sides have, and what one side added. The same goes for a whole table; if
/// one side takes it away and the other changes it, the changes are kept.
fn merged<K: Ord + Clone, T: Ord + Clone>(
    base: &State<K, T>,
    a: &State<K, T>,
    b: &State<K, T>,
) -> State<K, T> {
    let none = Arc::new(BTreeSet::new());
    let names: BTreeSet<&K> = a.keys().chain(b.keys()).collect();
    let merge = |name: &K| {
        let [base, a, b] = [base, a, b].map(|s| s.get(name));
        if b == base || a == b {
            return a.cloned();
        }
        if a == base {
            return b.cloned();
        }
        let [base, a, b] = [base, a, b].map(|t| t.unwrap_or(&none));
        let kept = a.union(b).filter(|x| match (a.contains(x), b.contains(x)) {
            (true, true) => true,
            _ => !base.contains(x),
        });
        Some(Arc::new(kept.cloned().collect()))
    };
    names.into_iter().filter_map(|name| Some((name.clone(), merge(name)?))).collect()
}
