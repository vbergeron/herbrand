//! Versions of a set of tables, with branches, merges and time, kept in a [`store`].
//!
//! This crate knows nothing about Herbrand: a table has a name and contains rows. The caller
//! brings the rest with [`Contents`]: how names, rows and notes are written as bytes, and
//! whether a version is in conflict. The time comes from the caller too: there is no clock
//! here, so the same calls always give the same history.
//!
//! ```
//! use std::io;
//! use herbrand_history::{Contents, History, Step, Time, store::Memory, table};
//!
//! /// Tables of numbers, with no more than two rows each.
//! struct Small;
//!
//! impl Contents for Small {
//!     type Name = String;
//!     type Row = u8;
//!     type Note = String;
//!     type Conflict = String;
//!
//!     fn check(&self, step: &Step<Self>) -> io::Result<Option<String>> {
//!         let small = step.state()?.values().all(|t| t.len() <= 2);
//!         Ok((!small).then(|| "too many rows".into()))
//!     }
//!     fn write_name(&self, name: &String) -> Vec<u8> { name.clone().into() }
//!     fn read_name(&self, bytes: &[u8]) -> Option<String> { String::from_utf8(bytes.into()).ok() }
//!     fn write_row(&self, row: &u8) -> Vec<u8> { vec![*row] }
//!     fn read_row(&self, _: &String, bytes: &[u8]) -> Option<u8> { bytes.first().copied() }
//!     fn write_note(&self, note: &String) -> Vec<u8> { note.clone().into() }
//!     fn read_note(&self, bytes: &[u8]) -> Option<String> { self.read_name(bytes) }
//!     fn write_conflict(&self, conflict: &String) -> Vec<u8> { conflict.clone().into() }
//!     fn read_conflict(&self, bytes: &[u8]) -> Option<String> { self.read_name(bytes) }
//! }
//!
//! # fn main() -> Result<(), herbrand_history::Refused> {
//! let t = |rows: &[u8]| [table("t".to_string(), rows.iter().copied())];
//! let store = Memory::default();
//! let mut h = History::start(Small, store, "data", "main", t(&[1]), "first".into(), Time(10))?;
//! h.commit("main", t(&[1, 2]), "second".into(), Time(20))?;
//! h.commit("main", t(&[1, 2, 3]), "third".into(), Time(30))?;
//!
//! let note = |id: Option<_>| h.version(id.unwrap()).unwrap().note.clone();
//! assert_eq!(note(h.as_of("main", Time(15))?), "first");
//!
//! let last = h.as_of("main", Time(40))?.unwrap();
//! assert_eq!(h.version(last).unwrap().conflict, Some("too many rows".into()));
//! assert_eq!(note(h.valid_as_of("main", Time(40))?), "second");
//! # Ok(())
//! # }
//! ```
//!
//! # What always holds
//!
//! 1. A version that breaks what it must satisfy is recorded, with the reason: it is a
//!    conflict, and a later version can solve it. So a merge never fails because of the data.
//!    **Whoever reads a version must look at [`Version::conflict`]**;
//!    [`History::valid_as_of`] skips the conflicts.
//! 2. A version never changes, and its name is the digest of all that it says. Only
//!    [`History::prune`] loses versions, and a question about what was lost is refused, never
//!    answered wrongly.
//! 3. A branch only moves to a version whose first parent is where it was. So the first
//!    parents tell what the branch contained at any time: this is what [`History::as_of`]
//!    reads. This is why a merge is always a new version: there is no "fast-forward".
//! 4. Time never goes back from a version to the next one.
//! 5. An operation happens completely or not at all, on the disk too. If somebody else moved
//!    the history, it is refused: open it again.

use std::collections::{BTreeMap, BTreeSet};
use std::{fmt, io};

mod bytes;
mod digest;
mod object;
pub mod store;
pub mod tree;
pub use digest::Digest;
pub use object::sweep;

use object::{RawVersion, Root};
use store::{Memory, Store, wrong};

/// When a version was recorded. Only the order matters here; by convention, these are
/// milliseconds since 1970, UTC.
///
/// This is not the date from which a price applies. That one belongs to the data, as a
/// column.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Time(pub i64);

/// All the tables at one moment. A table that is absent was never given, which is not the
/// same as a table without rows.
pub type State<K, T> = BTreeMap<K, BTreeSet<T>>;

/// A table and its rows, as [`History::commit`] takes them.
pub fn table<K, T: Ord>(name: K, rows: impl IntoIterator<Item = T>) -> (K, BTreeSet<T>) {
    (name, rows.into_iter().collect())
}

/// What a history contains, and what each version must satisfy.
///
/// Two different values must never be written with the same bytes, and the bytes must not
/// change with time: they are on disks. Reading gives `None` for bytes that make no sense.
pub trait Contents: Sized {
    /// Of a table.
    type Name: Ord + Clone;
    type Row: Ord + Clone;
    /// Comes with each version, such as its author and its sources. It can also say what the
    /// version is checked against, when this changes with time.
    type Note;
    type Conflict;

    /// Why the version does not satisfy what it must, if so.
    fn check(&self, step: &Step<'_, Self>) -> io::Result<Option<Self::Conflict>>;

    fn write_name(&self, name: &Self::Name) -> Vec<u8>;
    fn read_name(&self, bytes: &[u8]) -> Option<Self::Name>;
    fn write_row(&self, row: &Self::Row) -> Vec<u8>;
    fn read_row(&self, table: &Self::Name, bytes: &[u8]) -> Option<Self::Row>;
    fn write_note(&self, note: &Self::Note) -> Vec<u8>;
    fn read_note(&self, bytes: &[u8]) -> Option<Self::Note>;
    fn write_conflict(&self, conflict: &Self::Conflict) -> Vec<u8>;
    fn read_conflict(&self, bytes: &[u8]) -> Option<Self::Conflict>;
}

/// The digest of each table: it names its rows.
pub type Tables<C> = BTreeMap<<C as Contents>::Name, Digest>;

/// A version that is about to be recorded. Its rows are only read if they are asked for.
pub struct Step<'a, C: Contents> {
    pub tables: &'a Tables<C>,
    pub note: &'a C::Note,
    /// The first parent. `None` for the first version.
    pub before: Option<(Id, &'a Version<C>)>,
    contents: &'a C,
    store: &'a dyn Store,
}

impl<C: Contents> Step<'_, C> {
    pub fn state(&self) -> io::Result<State<C::Name, C::Row>> {
        read_state(self.contents, self.store, self.tables)
    }

    /// What changed since the first parent, or since nothing.
    pub fn changes(&self) -> io::Result<BTreeMap<C::Name, Changes<C::Row>>> {
        let nothing = BTreeMap::new();
        let before = self.before.as_ref().map_or(&nothing, |(_, version)| &version.tables);
        differences(self.contents, self.store, before, self.tables)
    }
}

/// Names a version by the digest of all that it says, its parents included.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id {
    /// More than for any parent. It comes first, so a version is after those it comes from.
    depth: u64,
    digest: Digest,
}

/// What can be written elsewhere, such as in the note of another history.
impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}-{}", self.depth, self.digest)
    }
}

impl fmt::Debug for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// Reads what [`Display`](fmt::Display) writes.
impl std::str::FromStr for Id {
    type Err = ();
    fn from_str(text: &str) -> Result<Id, ()> {
        let (depth, digest) = text.split_once('-').ok_or(())?;
        let id = Id { depth: depth.parse().map_err(|_| ())?, digest: digest.parse()? };
        if id.to_string() == text { Ok(id) } else { Err(()) }
    }
}

pub struct Version<C: Contents> {
    /// None for the first version, two for a merge. The first one is where the branch was.
    /// After [`History::prune`], the closest versions that are left, for the oldest ones.
    pub parents: Vec<Id>,
    pub time: Time,
    pub note: C::Note,
    /// Why it does not satisfy what it must, if so. It was checked when it was recorded.
    pub conflict: Option<C::Conflict>,
    /// The rows are read with [`History::state`].
    pub tables: Tables<C>,
}

/// Why an operation is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    UnknownBranch(String),
    BranchExists(String),
    /// It never existed, or it was pruned.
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
    /// The store already has a history with this name.
    HistoryExists(String),
    /// Somebody else wrote in this history. It must be opened again.
    Moved,
    /// The store could not be read or written.
    Store(String),
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::UnknownBranch(b) => write!(f, "there is no branch `{b}`"),
            Refused::BranchExists(b) => write!(f, "the branch `{b}` already exists"),
            Refused::NotFromHere => write!(f, "these changes do not start from the last version"),
            Refused::UnknownVersion(id) => write!(f, "there is no version {id}"),
            Refused::Forgotten { before } => {
                write!(f, "what happened before the time {} is forgotten", before.0)
            }
            Refused::TimeGoesBack { last, given } => {
                write!(f, "the time {} is before {}, the time of a parent", given.0, last.0)
            }
            Refused::HistoryExists(name) => write!(f, "the history `{name}` already exists"),
            Refused::Moved => write!(f, "somebody else wrote in this history: open it again"),
            Refused::Store(message) => write!(f, "{message}"),
        }
    }
}

impl std::error::Error for Refused {}

impl From<io::Error> for Refused {
    fn from(e: io::Error) -> Refused {
        Refused::Store(e.to_string())
    }
}

/// The rows of one table that differ between two versions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Changes<T> {
    pub added: BTreeSet<T>,
    pub removed: BTreeSet<T>,
}

impl<T> Default for Changes<T> {
    fn default() -> Self {
        Changes { added: BTreeSet::new(), removed: BTreeSet::new() }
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

pub struct History<C: Contents, S: Store = Memory> {
    contents: C,
    store: S,
    /// Its name in the store.
    name: String,
    /// Where it was when it was read or written last. `None` before the first version.
    at: Option<Digest>,
    root: Root,
    /// All those that the branches lead to.
    versions: BTreeMap<Id, Version<C>>,
}

impl<C: Contents, S: Store> History<C, S> {
    /// The first version, and the branch that contains it. All the others come from it, so
    /// two branches always have a common ancestor. `name` is the name of the history in its
    /// store, which can have several.
    pub fn start(
        contents: C,
        store: S,
        name: &str,
        branch: &str,
        tables: impl IntoIterator<Item = (C::Name, BTreeSet<C::Row>)>,
        note: C::Note,
        time: Time,
    ) -> Result<Self, Refused> {
        if store.roots()?.contains_key(name) {
            return Err(Refused::HistoryExists(name.into()));
        }
        let (root, versions) = Default::default();
        let mut history = History { contents, store, name: name.into(), at: None, root, versions };
        let tables = history.write(tables)?;
        history.record(branch, vec![], tables, note, time)?;
        Ok(history)
    }

    /// Reads a history again. `None` if the store has none with this name.
    pub fn open(contents: C, store: S, name: &str) -> Result<Option<Self>, Refused> {
        let Some(at) = store.roots()?.get(name).copied() else { return Ok(None) };
        let root = Root::get(&store, at)?;
        let read = |(id, raw): (Id, RawVersion)| {
            let version = read_version(&contents, raw);
            Ok((id, version.ok_or_else(|| wrong(format!("the version {id} cannot be read")))?))
        };
        let versions = root.versions(&store)?.into_iter().map(read).collect::<io::Result<_>>()?;
        Ok(Some(History { contents, store, name: name.into(), at: Some(at), root, versions }))
    }

    pub fn contents(&self) -> &C {
        &self.contents
    }

    pub fn store(&self) -> &S {
        &self.store
    }

    /// Would a new version of this branch be refused because of its time?
    pub fn accepts_time(&self, branch: &str, time: Time) -> Result<(), Refused> {
        self.not_before(&[self.tip(branch)?], time)
    }

    /// A new branch, which starts at an existing version.
    pub fn branch(&mut self, name: &str, at: Id) -> Result<(), Refused> {
        if self.root.branches.contains_key(name) {
            return Err(Refused::BranchExists(name.into()));
        }
        if !self.versions.contains_key(&at) {
            return Err(Refused::UnknownVersion(at));
        }
        let mut root = self.root.clone();
        root.branches.insert(name.into(), at);
        self.save(root)
    }

    pub fn branches(&self) -> impl Iterator<Item = (&str, Id)> {
        self.root.branches.iter().map(|(name, id)| (name.as_str(), *id))
    }

    /// The last version of a branch.
    pub fn tip(&self, branch: &str) -> Result<Id, Refused> {
        let tip = self.root.branches.get(branch).copied();
        tip.ok_or_else(|| Refused::UnknownBranch(branch.into()))
    }

    /// `None` when it was pruned.
    pub fn version(&self, id: Id) -> Option<&Version<C>> {
        self.versions.get(&id)
    }

    /// All those that are left, each one after its parents.
    pub fn versions(&self) -> impl Iterator<Item = (Id, &Version<C>)> {
        self.versions.iter().map(|(id, version)| (*id, version))
    }

    /// For a version that is known to be there.
    fn get(&self, id: Id) -> &Version<C> {
        &self.versions[&id]
    }

    /// The rows of all the tables of a version.
    pub fn state(&self, id: Id) -> Result<State<C::Name, C::Row>, Refused> {
        let version = self.version(id).ok_or(Refused::UnknownVersion(id))?;
        Ok(read_state(&self.contents, &self.store, &version.tables)?)
    }

    /// The rows of one table of a version. There are none if it does not have this table.
    pub fn table(&self, id: Id, name: &C::Name) -> Result<BTreeSet<C::Row>, Refused> {
        let version = self.version(id).ok_or(Refused::UnknownVersion(id))?;
        let table = version.tables.get(name).map(|t| (name.clone(), *t));
        let mut state = read_state(&self.contents, &self.store, &table.into_iter().collect())?;
        Ok(state.remove(name).unwrap_or_default())
    }

    /// What [`History::prune`] would lose with the same arguments. Changes nothing.
    pub fn prune_dry_run(
        &self,
        main: &str,
        before: Time,
        needed: &[Id],
    ) -> Result<Pruned, Refused> {
        // What was recorded since the limit, and what each of these versions started from:
        // it was still true at the limit.
        let mut kept = BTreeSet::from([self.tip(main)?]);
        kept.extend(needed.iter().filter(|id| self.versions.contains_key(id)));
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
            branches: (self.root.branches.iter())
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
    /// the branches part, the last valid one behind a conflict, and those of `needed`: another
    /// history can rely on them.
    ///
    /// The disk has its space back after [`sweep`].
    pub fn prune(&mut self, main: &str, before: Time, needed: &[Id]) -> Result<Pruned, Refused> {
        let pruned = self.prune_dry_run(main, before, needed)?;
        if pruned.versions.is_empty() {
            return Ok(pruned);
        }
        let mut root = self.root.clone();
        // For each version, the closest ones that stay, itself included. The first parents
        // come first.
        let mut closest: BTreeMap<Id, Vec<Id>> = BTreeMap::new();
        for (id, version) in &self.versions {
            let mut parents: Vec<Id> = Vec::new();
            for parent in version.parents.iter().flat_map(|p| &closest[p]) {
                if !parents.contains(parent) {
                    parents.push(*parent);
                }
            }
            if pruned.versions.contains(id) {
                closest.insert(*id, parents);
                root.parents.remove(id);
                continue;
            }
            closest.insert(*id, vec![*id]);
            // What is needed stays, even if no branch leads to it.
            if parents != version.parents || needed.contains(id) {
                root.parents.insert(*id, parents);
            }
        }
        root.branches.retain(|name, _| !pruned.branches.contains_key(name));
        // When nothing was recorded since the limit, the last version is all that is left,
        // and what it says is known from its own time.
        let last = root.branches.values().map(|tip| self.get(*tip).time).max();
        root.forgotten = root.forgotten.max(last.map(|last| last.min(before)));
        self.save(root)?;
        self.versions.retain(|id, _| !pruned.versions.contains(id));
        for (id, parents) in &self.root.parents {
            let version = self.versions.get_mut(id).expect("only for those that stay");
            version.parents.clone_from(parents);
        }
        Ok(pruned)
    }

    /// Replaces the tables that are given, and keeps the others as they are. The result may
    /// be in conflict, or solve one.
    pub fn commit(
        &mut self,
        branch: &str,
        tables: impl IntoIterator<Item = (C::Name, BTreeSet<C::Row>)>,
        note: C::Note,
        time: Time,
    ) -> Result<Id, Refused> {
        let tip = self.tip(branch)?;
        self.not_before(&[tip], time)?;
        let mut all = self.get(tip).tables.clone();
        all.extend(self.write(tables)?);
        self.record(branch, vec![tip], all, note, time)
    }

    /// Adds and removes some rows, and keeps all the others. A table that did not exist is
    /// created. The changes must be real ones, or nothing is recorded: a source that is
    /// wrong about what is there is probably late.
    pub fn change(
        &mut self,
        branch: &str,
        changes: impl IntoIterator<Item = (C::Name, Changes<C::Row>)>,
        note: C::Note,
        time: Time,
    ) -> Result<Id, Refused> {
        let tip = self.tip(branch)?;
        self.not_before(&[tip], time)?;
        let mut tables = self.get(tip).tables.clone();
        for (name, changes) in changes {
            let bytes =
                |rows: BTreeSet<C::Row>| rows.iter().map(|r| self.contents.write_row(r)).collect();
            let changes = Changes { added: bytes(changes.added), removed: bytes(changes.removed) };
            let old = match tables.get(&name) {
                Some(table) => *table,
                None => empty(&self.store)?,
            };
            let new = tree::change(&self.store, old, &changes)?;
            if tree::diff(&self.store, old, new)? != changes {
                return Err(Refused::NotFromHere);
            }
            tables.insert(name, new);
        }
        self.record(branch, vec![tip], tables, note, time)
    }

    /// Takes a table away, as if it was never given. To only empty it, commit it without rows.
    pub fn remove(
        &mut self,
        branch: &str,
        name: &C::Name,
        note: C::Note,
        time: Time,
    ) -> Result<Id, Refused> {
        let tip = self.tip(branch)?;
        self.not_before(&[tip], time)?;
        let mut tables = self.get(tip).tables.clone();
        tables.remove(name);
        self.record(branch, vec![tip], tables, note, time)
    }

    /// Brings into a branch what another one changed since their common ancestor. `None`
    /// when there is nothing to bring.
    ///
    /// A row that one side added or removed is added or removed, so there is always a result.
    /// It can be in conflict, whether or not the branches are.
    pub fn merge(
        &mut self,
        into: &str,
        from: &str,
        note: C::Note,
        time: Time,
    ) -> Result<Option<Id>, Refused> {
        let (ours, theirs) = (self.tip(into)?, self.tip(from)?);
        let (a, b) = (self.ancestors(ours), self.ancestors(theirs));
        if a.contains(&theirs) {
            return Ok(None);
        }
        self.not_before(&[ours, theirs], time)?;
        let base = self.base(&a, &b)?;
        let tables = merged(&self.store, &base, &self.get(ours).tables, &self.get(theirs).tables)?;
        Ok(Some(self.record(into, vec![ours, theirs], tables, note, time)?))
    }

    /// What a branch contained at a given time: its last version that is not after it.
    /// `None` when the history starts later, and an error when this time was pruned.
    ///
    /// What came from another branch counts from the merge, not from the day it was written
    /// there. Before a branch existed, this is what the branch it comes from contained.
    pub fn as_of(&self, branch: &str, time: Time) -> Result<Option<Id>, Refused> {
        let mut log = self.log(branch)?;
        if let Some(before) = self.root.forgotten.filter(|before| time < *before) {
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
            let known = self.root.forgotten.is_none_or(|before| version.time >= before);
            version.parents.first().copied().filter(|_| known)
        }))
    }

    /// The tables whose rows differ, from one version to another. A table that only one
    /// version has is there too, even without rows.
    pub fn diff(&self, from: Id, to: Id) -> Result<BTreeMap<C::Name, Changes<C::Row>>, Refused> {
        let version = |id| self.version(id).ok_or(Refused::UnknownVersion(id));
        let (from, to) = (version(from)?, version(to)?);
        Ok(differences(&self.contents, &self.store, &from.tables, &to.tables)?)
    }

    fn not_before(&self, parents: &[Id], time: Time) -> Result<(), Refused> {
        match parents.iter().map(|p| self.get(*p).time).max() {
            Some(last) if time < last => Err(Refused::TimeGoesBack { last, given: time }),
            _ => Ok(()),
        }
    }

    fn write(
        &self,
        tables: impl IntoIterator<Item = (C::Name, BTreeSet<C::Row>)>,
    ) -> io::Result<Tables<C>> {
        let write = |(name, rows): (_, BTreeSet<_>)| {
            let mut rows: Vec<_> = rows.iter().map(|r| self.contents.write_row(r)).collect();
            rows.sort();
            Ok((name, tree::write(&self.store, rows)?))
        };
        tables.into_iter().map(write).collect()
    }

    /// The only place where a version is added and a branch moves.
    fn record(
        &mut self,
        branch: &str,
        parents: Vec<Id>,
        tables: Tables<C>,
        note: C::Note,
        time: Time,
    ) -> Result<Id, Refused> {
        let before = parents.first().map(|parent| (*parent, self.get(*parent)));
        let (contents, store) = (&self.contents, &self.store);
        let conflict =
            contents.check(&Step { tables: &tables, note: &note, before, contents, store })?;
        let raw = RawVersion {
            time,
            parents: parents.clone(),
            note: contents.write_note(&note),
            conflict: conflict.as_ref().map(|c| contents.write_conflict(c)),
            tables: tables.iter().map(|(name, t)| (contents.write_name(name), *t)).collect(),
        };
        let id = raw.put(store)?;
        let mut root = self.root.clone();
        root.branches.insert(branch.into(), id);
        self.save(root)?;
        // Two branches can record the same version.
        let version = Version { parents, time, note, conflict, tables };
        self.versions.entry(id).or_insert(version);
        Ok(id)
    }

    /// The only place where the history changes for others.
    fn save(&mut self, root: Root) -> Result<(), Refused> {
        let at = root.put(&self.store)?;
        if !self.store.move_root(&self.name, self.at, at)? {
            return Err(Refused::Moved);
        }
        (self.root, self.at) = (root, Some(at));
        Ok(())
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
    fn base(&self, a: &BTreeSet<Id>, b: &BTreeSet<Id>) -> io::Result<Tables<C>> {
        let mut common = a & b;
        let mut result: Option<(Tables<C>, BTreeSet<Id>)> = None;
        while let Some(last) = common.last().copied() {
            let ancestors = self.ancestors(last);
            common = &common - &ancestors;
            let tables = &self.get(last).tables;
            result = Some(match result {
                None => (tables.clone(), ancestors),
                Some((other, others)) => {
                    let base = self.base(&others, &ancestors)?;
                    (merged(&self.store, &base, &other, tables)?, &others | &ancestors)
                }
            });
        }
        Ok(result.expect("every version comes from the first one").0)
    }
}

/// `None` for bytes that make no sense.
fn read_version<C: Contents>(contents: &C, raw: RawVersion) -> Option<Version<C>> {
    let conflict = match raw.conflict {
        None => None,
        Some(bytes) => Some(contents.read_conflict(&bytes)?),
    };
    let table = |(name, table): (Vec<u8>, Digest)| Some((contents.read_name(&name)?, table));
    Some(Version {
        parents: raw.parents,
        time: raw.time,
        note: contents.read_note(&raw.note)?,
        conflict,
        tables: raw.tables.into_iter().map(table).collect::<Option<_>>()?,
    })
}

fn read_row<C: Contents>(contents: &C, name: &C::Name, bytes: &[u8]) -> io::Result<C::Row> {
    contents.read_row(name, bytes).ok_or_else(|| wrong("a row cannot be read".into()))
}

fn read_state<C: Contents>(
    contents: &C,
    store: &dyn Store,
    tables: &Tables<C>,
) -> io::Result<State<C::Name, C::Row>> {
    let mut state = State::new();
    for (name, table) in tables {
        let mut rows = Vec::new();
        tree::read(store, *table, &mut |bytes| {
            rows.push(read_row(contents, name, bytes)?);
            Ok(())
        })?;
        state.insert(name.clone(), rows.into_iter().collect());
    }
    Ok(state)
}

/// A table without rows.
fn empty(store: &dyn Store) -> io::Result<Digest> {
    tree::write(store, [[0; 0]; 0])
}

fn differences<C: Contents>(
    contents: &C,
    store: &dyn Store,
    from: &Tables<C>,
    to: &Tables<C>,
) -> io::Result<BTreeMap<C::Name, Changes<C::Row>>> {
    let none = empty(store)?;
    let names: BTreeSet<&C::Name> = from.keys().chain(to.keys()).collect();
    let mut out = BTreeMap::new();
    for name in names {
        let (a, b) = (from.get(name), to.get(name));
        if a == b {
            continue;
        }
        let changes = tree::diff(store, *a.unwrap_or(&none), *b.unwrap_or(&none))?;
        let read = |rows: &BTreeSet<Vec<u8>>| -> io::Result<_> {
            rows.iter().map(|bytes| read_row(contents, name, bytes)).collect()
        };
        let changes = Changes { added: read(&changes.added)?, removed: read(&changes.removed)? };
        out.insert(name.clone(), changes);
    }
    Ok(out)
}

/// Keeps what both sides have, and what one side added: what `b` changed since the base is
/// changed in `a` too. The same goes for a whole table; if one side takes it away and the
/// other changes it, the changes are kept. No row is read as more than bytes.
fn merged<K: Ord + Clone>(
    store: &dyn Store,
    base: &BTreeMap<K, Digest>,
    a: &BTreeMap<K, Digest>,
    b: &BTreeMap<K, Digest>,
) -> io::Result<BTreeMap<K, Digest>> {
    let none = empty(store)?;
    let names: BTreeSet<&K> = a.keys().chain(b.keys()).collect();
    let mut out = BTreeMap::new();
    for name in names {
        let [base, a, b] = [base, a, b].map(|s| s.get(name).copied());
        let table = if b == base || a == b {
            a
        } else if a == base {
            b
        } else {
            let [base, a, b] = [base, a, b].map(|t| t.unwrap_or(none));
            Some(tree::change(store, a, &tree::diff(store, base, b)?)?)
        };
        out.extend(table.map(|table| (name.clone(), table)));
    }
    Ok(out)
}
