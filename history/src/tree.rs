//! A table cut into blocks, so that versions share those that are equal.
//!
//! The rows are bytes here. An object is a block of rows, or a node with the digests of the
//! objects below it:
//!
//! ```text
//! T 1 level   length item   length item   ...
//! ```
//!
//! `1` is the version of the format, and a block has the level 0. A length has seven bits in
//! each byte, the smallest first, and the high bit says that more follows.
//!
//! Where an object ends is decided by its last item alone. So the shape only depends on the
//! rows, never on how the table came to contain them: **the digest of the first node names
//! the content**. And one row more changes one or two blocks, and the nodes above.
//!
//! Nothing is copied to compare two trees: a row is a slice of the object that was read.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::ops::Range;

use crate::bytes::{Reader, part};
use crate::store::{Store, wrong};
use crate::{Changes, Digest};

/// How many bytes an object has, on average.
const SIZE: u64 = 4096;

const HEADER: [u8; 2] = [b'T', 1];

/// Writes a table, and gives its name. The rows must be different, and sorted as bytes.
pub fn write<R: AsRef<[u8]>>(
    store: &dyn Store,
    rows: impl IntoIterator<Item = R>,
) -> io::Result<Digest> {
    let mut level = 0;
    let mut names = write_level(store, level, rows)?;
    while names.len() > 1 {
        level += 1;
        names = write_level(store, level, names)?;
    }
    Ok(names[0])
}

/// The rows of a table, sorted.
pub fn read(
    store: &dyn Store,
    name: Digest,
    row: &mut impl FnMut(&[u8]) -> io::Result<()>,
) -> io::Result<()> {
    blocks(store, name)?.iter().flat_map(Object::items).try_for_each(row)
}

/// The same table with some rows more and some less. A row that is already there, or that is
/// not, changes nothing.
pub fn change(store: &dyn Store, table: Digest, changes: &Changes<Vec<u8>>) -> io::Result<Digest> {
    let blocks = blocks(store, table)?;
    let mut rows: BTreeSet<&[u8]> = blocks.iter().flat_map(Object::items).collect();
    changes.removed.iter().for_each(|row| _ = rows.remove(&row[..]));
    rows.extend(changes.added.iter().map(|row| &row[..]));
    write(store, rows)
}

fn blocks(store: &dyn Store, name: Digest) -> io::Result<Vec<Object>> {
    let object = Object::get(store, name)?;
    if object.level == 0 {
        return Ok(vec![object]);
    }
    let mut found = Vec::new();
    for child in object.children()? {
        found.extend(blocks(store, child)?);
    }
    Ok(found)
}

/// Adds the names of all the objects of a table. The blocks are not read.
pub fn objects(store: &dyn Store, name: Digest, found: &mut BTreeSet<Digest>) -> io::Result<()> {
    if !found.insert(name) {
        return Ok(());
    }
    let object = Object::get(store, name)?;
    for child in object.level.checked_sub(1).map_or(Ok(vec![]), |_| object.children())? {
        if object.level == 1 {
            found.insert(child);
        } else {
            objects(store, child, found)?;
        }
    }
    Ok(())
}

/// What changed between two tables. The parts that are equal are not read.
pub fn diff(store: &dyn Store, from: Digest, to: Digest) -> io::Result<Changes<Vec<u8>>> {
    let mut sides = [BTreeMap::new(), BTreeMap::new()];
    let mut names = [vec![from], vec![to]];
    loop {
        // An object that is on both sides has the same rows, and the others do not have them.
        for (i, names) in names.iter_mut().enumerate() {
            for name in names.drain(..) {
                if sides[1 - i].remove(&name).is_none() {
                    sides[i].insert(name, None);
                }
            }
        }
        let mut top = 0;
        for (name, object) in sides.iter_mut().flatten() {
            if object.is_none() {
                *object = Some(Object::get(store, *name)?);
            }
            top = top.max(object.as_ref().map_or(0, |o| o.level));
        }
        if top == 0 {
            break;
        }
        // The highest first: what is below them can then be compared with the other side.
        for (names, side) in names.iter_mut().zip(&mut sides) {
            let at_top = |o: &Option<Object>| o.as_ref().is_some_and(|o| o.level == top);
            for object in side.values().filter(|o| at_top(o)).flatten() {
                names.extend(object.children()?);
            }
            side.retain(|_, object| !at_top(object));
        }
    }
    let [from, to] = sides.each_ref().map(|side| -> BTreeSet<&[u8]> {
        side.values().flatten().flat_map(Object::items).collect()
    });
    let only = |a: &BTreeSet<&[u8]>, b| a.difference(b).map(|row| row.to_vec()).collect();
    Ok(Changes { added: only(&to, &from), removed: only(&from, &to) })
}

fn write_level<R: AsRef<[u8]>>(
    store: &dyn Store,
    level: u8,
    items: impl IntoIterator<Item = R>,
) -> io::Result<Vec<Digest>> {
    let start = [&HEADER[..], &[level]].concat();
    let mut bytes = start.clone();
    let mut names = Vec::new();
    for item in items {
        let item = item.as_ref();
        part(&mut bytes, item);
        if is_last(item) {
            names.push(store.put(&bytes)?);
            bytes.truncate(start.len());
        }
    }
    // A table without rows has one block, which is empty.
    if bytes.len() > start.len() || names.is_empty() {
        names.push(store.put(&bytes)?);
    }
    Ok(names)
}

/// Does an object end after this item? A long item is more likely to be the last, so that
/// objects have about the same size whatever the rows are.
fn is_last(item: &[u8]) -> bool {
    let digest = Digest::of_file(item);
    let start = digest.as_ref()[..4].try_into().expect("32 bytes");
    u64::from(u32::from_be_bytes(start)) * SIZE < (item.len() as u64 + 1) << 32
}

struct Object {
    level: u8,
    bytes: Vec<u8>,
    items: Vec<Range<usize>>,
}

impl Object {
    fn get(store: &dyn Store, name: Digest) -> io::Result<Object> {
        let bytes = store.get(&name)?;
        Object::parse(bytes).ok_or_else(|| wrong(format!("{name} is not a part of a table")))
    }

    fn parse(bytes: Vec<u8>) -> Option<Object> {
        let rest = bytes.strip_prefix(&HEADER)?;
        let level = *rest.first()?;
        let mut reader = Reader(&rest[1..]);
        let mut items = Vec::new();
        while reader.end().is_none() {
            let len = reader.part()?.len();
            let end = bytes.len() - reader.0.len();
            items.push(end - len..end);
        }
        Some(Object { level, bytes, items })
    }

    fn items(&self) -> impl Iterator<Item = &[u8]> {
        self.items.iter().map(|range| &self.bytes[range.clone()])
    }

    fn children(&self) -> io::Result<Vec<Digest>> {
        let name = |item: &[u8]| Digest::try_from(item).map_err(|()| wrong("not a digest".into()));
        self.items().map(name).collect()
    }
}
