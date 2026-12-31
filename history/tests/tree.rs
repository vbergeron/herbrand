use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::io;

use herbrand_history::store::{Memory, Store, Swept};
use herbrand_history::{Changes, Digest, tree};

type Rows = BTreeSet<Vec<u8>>;

fn read(store: &dyn Store, name: Digest) -> Vec<Vec<u8>> {
    let mut found = Vec::new();
    let mut keep = |row: &[u8]| {
        found.push(row.to_vec());
        Ok(())
    };
    tree::read(store, name, &mut keep).unwrap();
    found
}

/// Counts the objects that are read.
#[derive(Default)]
struct Counter(Memory, Cell<usize>);

impl Store for Counter {
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>> {
        self.1.set(self.1.get() + 1);
        self.0.get(name)
    }
    fn put(&self, bytes: &[u8]) -> io::Result<Digest> {
        self.0.put(bytes)
    }
    fn roots(&self) -> io::Result<BTreeMap<String, Digest>> {
        self.0.roots()
    }
    fn move_root(&self, root: &str, from: Option<Digest>, to: Digest) -> io::Result<bool> {
        self.0.move_root(root, from, to)
    }
    fn sweep(&self, used: &dyn Fn() -> io::Result<BTreeSet<Digest>>) -> io::Result<Swept> {
        self.0.sweep(used)
    }
}

/// A small generator with a fixed seed.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % n
    }
}

#[test]
fn a_tree_gives_back_the_rows_and_what_changed() {
    let mut random = Random(3);
    let store = Counter::default();
    let mut names: BTreeMap<Digest, Rows> = BTreeMap::new();
    for round in 0..300 {
        // From nothing to several levels, with short and long rows.
        let count = [0, 1, 5, 300, 3_000][round % 5];
        let long = [1, 40, 9_000][round % 3].min(3_000_000 / (count + 1));
        let mut row = |_| {
            let n = random.below(100_000).to_string();
            n.repeat(1 + random.below(long) / n.len()).into_bytes()
        };
        let a: Rows = (0..count).map(&mut row).collect();
        let mut b: Rows = (0..count % 7).map(&mut row).collect();
        b.extend(a.iter().filter(|_| random.below(100) < 97 || round % 4 == 0).cloned());
        let (first, second) = (tree::write(&store, &a).unwrap(), tree::write(&store, &b).unwrap());
        assert!(read(&store, first).iter().eq(&a));
        let changes = Changes { added: &b - &a, removed: &a - &b };
        assert!(tree::diff(&store, first, second).unwrap() == changes);
        // However a table was made, it has the same name.
        assert_eq!(tree::change(&store, first, &changes).unwrap(), second);
        for (name, rows) in [(first, a), (second, b)] {
            assert!(names.entry(name).or_insert_with(|| rows.clone()) == &rows);
        }
    }
}

#[test]
fn a_small_change_reads_and_writes_little() {
    let row = |i: u32| format!("client {i:06} Vip").into_bytes();
    let mut rows: Rows = (0..200_000).map(row).collect();
    let store = Counter::default();
    let first = tree::write(&store, &rows).unwrap();
    read(&store, first);
    let all = store.1.take();
    assert!((800..1_400).contains(&all), "{all} objects, of about 4 kB");
    rows.insert(b"client 100000 x".into());
    rows.remove(&row(150_000));
    let second = tree::write(&store, &rows).unwrap();
    let changes = tree::diff(&store, first, second).unwrap();
    assert_eq!((changes.added.len(), changes.removed.len()), (1, 1));
    let few = store.1.take();
    assert!(few <= 20, "{few} objects read");
    assert_eq!(tree::diff(&store, first, first).unwrap(), Changes::default());
    assert_eq!(store.1.take(), 0);
}

/// The format on the disk. If this fails, old folders cannot be read any more.
#[test]
fn the_format_does_not_change() {
    let store = Memory::default();
    let name = tree::write(&store, ["", "ab", &"x".repeat(200)]).unwrap();
    let bytes = [b"T\x01\0\0\x02ab\xc8\x01", "x".repeat(200).as_bytes()].concat();
    assert_eq!(store.get(&name).unwrap(), bytes);
    let rows = (10_000..15_000u32).map(|i| i.to_string());
    let name = tree::write(&store, rows).unwrap().to_string();
    assert_eq!(name, "sha256:1aecfe05cedc0fd796a9d913904d06c0dc84028230fa3850bc167c3ca91cceca");
    assert_eq!(name.parse::<Digest>().unwrap().to_string(), name);
    assert!(name.to_uppercase().parse::<Digest>().is_err() && name[1..].parse::<Digest>().is_err());
}

#[test]
fn a_wrong_object_is_an_error() {
    let store = Memory::default();
    let objects: [&[u8]; 6] =
        [b"", b"T\x02\0", b"T\x01", b"T\x01\0\x05ab", b"T\x01\0\x80", b"T\x01\x01\x02ab"];
    for bytes in objects {
        let name = store.put(bytes).unwrap();
        assert!(tree::read(&store, name, &mut |_| Ok(())).is_err(), "{bytes:?}");
    }
}
