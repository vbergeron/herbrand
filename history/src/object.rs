//! What is written for a version, and for a whole history.
//!
//! ```text
//! V 1   time   parents   note   conflict   tables     a version, named by its digest
//! R 1   forgotten   branches   parents that changed   where a history is now
//! ```
//!
//! A version never changes. When a pruning takes its parents away, the closest ones that are
//! left are written in the object `R`.

use std::collections::{BTreeMap, BTreeSet};
use std::io;

use crate::bytes::{Reader, number, part};
use crate::store::{Store, Swept, wrong};
use crate::{Digest, Id, Time, tree};

const VERSION: &[u8] = b"V\x01";
const ROOT: &[u8] = b"R\x01";

/// A version, whose names, note and conflict are still bytes.
pub struct RawVersion {
    pub time: Time,
    pub parents: Vec<Id>,
    pub note: Vec<u8>,
    pub conflict: Option<Vec<u8>>,
    pub tables: Vec<(Vec<u8>, Digest)>,
}

impl RawVersion {
    pub fn put(&self, store: &dyn Store) -> io::Result<Id> {
        let mut out = VERSION.to_vec();
        out.extend(self.time.0.to_be_bytes());
        write_ids(&mut out, &self.parents);
        part(&mut out, &self.note);
        match &self.conflict {
            None => out.push(0),
            Some(conflict) => {
                out.push(1);
                part(&mut out, conflict);
            }
        }
        number(&mut out, self.tables.len() as u64);
        for (name, table) in &self.tables {
            part(&mut out, name);
            out.extend(table.as_ref());
        }
        Ok(Id { depth: self.depth(), digest: store.put(&out)? })
    }

    pub fn get(store: &dyn Store, id: Id) -> io::Result<RawVersion> {
        let bytes = store.get(&id.digest)?;
        let version = RawVersion::parse(&bytes).filter(|v| v.depth() == id.depth);
        version.ok_or_else(|| wrong(format!("{id} is not a version")))
    }

    fn parse(bytes: &[u8]) -> Option<RawVersion> {
        let mut r = Reader(bytes.strip_prefix(VERSION)?);
        let version = RawVersion {
            time: time(&mut r)?,
            parents: r.list(id)?,
            note: r.part()?.to_vec(),
            conflict: match r.number()? {
                0 => None,
                1 => Some(r.part()?.to_vec()),
                _ => return None,
            },
            tables: r.list(|r| Some((r.part()?.to_vec(), r.digest()?)))?,
        };
        r.end()?;
        Some(version)
    }

    fn depth(&self) -> u64 {
        self.parents.iter().map(|p| p.depth.saturating_add(1)).max().unwrap_or(0)
    }
}

/// All that moves in a history: it is replaced as a whole.
#[derive(Debug, Clone, Default)]
pub struct Root {
    pub branches: BTreeMap<String, Id>,
    /// What happened before this time was pruned.
    pub forgotten: Option<Time>,
    /// For the versions that lost a parent, and those that no branch leads to.
    pub parents: BTreeMap<Id, Vec<Id>>,
}

impl Root {
    pub fn put(&self, store: &dyn Store) -> io::Result<Digest> {
        let mut out = ROOT.to_vec();
        match self.forgotten {
            None => out.push(0),
            Some(time) => {
                out.push(1);
                out.extend(time.0.to_be_bytes());
            }
        }
        number(&mut out, self.branches.len() as u64);
        for (name, tip) in &self.branches {
            part(&mut out, name.as_bytes());
            write_id(&mut out, tip);
        }
        number(&mut out, self.parents.len() as u64);
        for (id, parents) in &self.parents {
            write_id(&mut out, id);
            write_ids(&mut out, parents);
        }
        store.put(&out)
    }

    pub fn get(store: &dyn Store, name: Digest) -> io::Result<Root> {
        let bytes = store.get(&name)?;
        Root::parse(&bytes).ok_or_else(|| wrong(format!("{name} is not a history")))
    }

    fn parse(bytes: &[u8]) -> Option<Root> {
        let mut r = Reader(bytes.strip_prefix(ROOT)?);
        let forgotten = match r.number()? {
            0 => None,
            1 => Some(time(&mut r)?),
            _ => return None,
        };
        let branch = |r: &mut Reader| Some((String::from_utf8(r.part()?.to_vec()).ok()?, id(r)?));
        let branches = r.list(branch)?.into_iter().collect();
        let parents = r.list(|r| Some((id(r)?, r.list(id)?)))?.into_iter().collect();
        r.end()?;
        Some(Root { branches, forgotten, parents })
    }

    /// Reads every version that is left, each one once.
    pub fn versions(&self, store: &dyn Store) -> io::Result<BTreeMap<Id, RawVersion>> {
        let mut found = BTreeMap::new();
        let mut left: Vec<Id> =
            self.branches.values().chain(self.parents.keys()).copied().collect();
        while let Some(id) = left.pop() {
            if found.contains_key(&id) {
                continue;
            }
            let mut version = RawVersion::get(store, id)?;
            if let Some(parents) = self.parents.get(&id) {
                version.parents.clone_from(parents);
            }
            // The order of the versions relies on it.
            if version.parents.iter().any(|p| p.depth >= id.depth) {
                return Err(wrong(format!("{id} has a wrong parent")));
            }
            left.extend(&version.parents);
            found.insert(id, version);
        }
        Ok(found)
    }
}

fn write_id(out: &mut Vec<u8>, id: &Id) {
    number(out, id.depth);
    out.extend(id.digest.as_ref());
}

fn write_ids(out: &mut Vec<u8>, ids: &[Id]) {
    number(out, ids.len() as u64);
    ids.iter().for_each(|id| write_id(out, id));
}

fn id(r: &mut Reader) -> Option<Id> {
    Some(Id { depth: r.number()?, digest: r.digest()? })
}

fn time(r: &mut Reader) -> Option<Time> {
    Some(Time(i64::from_be_bytes(r.take(8)?.try_into().ok()?)))
}

/// Deletes the objects that no history of this store uses: those that were pruned, and those
/// that a crash or a refused operation left. It is an error, and nothing is deleted, if
/// another program uses the store.
pub fn sweep(store: &impl Store) -> io::Result<Swept> {
    store.sweep(&|| {
        let mut used = BTreeSet::new();
        for root in store.roots()?.into_values() {
            used.insert(root);
            for (id, version) in Root::get(store, root)?.versions(store)? {
                used.insert(id.digest);
                for (_, table) in version.tables {
                    tree::objects(store, table, &mut used)?;
                }
            }
        }
        Ok(used)
    })
}
