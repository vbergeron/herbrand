//! Where objects and branches are kept.
//!
//! An object is some bytes, and its name is their digest: it never changes. Only a branch
//! moves. So a crash can leave objects that nothing uses, but never a version that is half
//! written.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};

use crate::Digest;
use crate::tree::wrong;

pub trait Store {
    /// It is an error if the object is not there, or if its bytes changed.
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>>;

    /// Until a branch leads to it, an object can be lost.
    fn put(&mut self, bytes: &[u8]) -> io::Result<Digest>;

    fn branches(&self) -> io::Result<BTreeMap<String, Digest>>;

    /// Moves a branch, or makes it when `from` is `None`. `false`, and nothing changes, if
    /// it was not at `from`: somebody else moved it.
    ///
    /// Then the branch and all the objects that were put before are kept, even if the
    /// computer stops.
    fn move_branch(&mut self, branch: &str, from: Option<Digest>, to: Digest) -> io::Result<bool>;
}

/// Nothing is kept when the program ends.
#[derive(Debug, Default)]
pub struct Memory {
    objects: BTreeMap<Digest, Vec<u8>>,
    branches: BTreeMap<String, Digest>,
}

impl Store for Memory {
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>> {
        self.objects.get(name).cloned().ok_or_else(|| missing(name))
    }

    fn put(&mut self, bytes: &[u8]) -> io::Result<Digest> {
        let name = Digest::of_file(bytes);
        self.objects.entry(name).or_insert_with(|| bytes.into());
        Ok(name)
    }

    fn branches(&self) -> io::Result<BTreeMap<String, Digest>> {
        Ok(self.branches.clone())
    }

    fn move_branch(&mut self, branch: &str, from: Option<Digest>, to: Digest) -> io::Result<bool> {
        let free = self.branches.get(branch).copied() == from;
        if free {
            self.branches.insert(branch.into(), to);
        }
        Ok(free)
    }
}

/// A folder, that several programs can use at the same time:
///
/// ```text
/// objects/7c/21...   an object, in the file that has its digest as a name
/// branches/main      the digest where the branch is
/// new/               files that are being written
/// lock               held while a branch moves
/// ```
#[derive(Debug)]
pub struct Folder {
    root: PathBuf,
    /// The objects that the disk may not have yet: the system writes them later.
    pending: BTreeSet<Digest>,
    /// Those that it has.
    kept: BTreeSet<Digest>,
    written: usize,
    /// The program stops before this many more changes of the disk.
    #[cfg(test)]
    stop: std::cell::Cell<Option<usize>>,
}

impl Folder {
    /// Opens the folder, and makes it if it is not there.
    pub fn open(root: impl Into<PathBuf>) -> io::Result<Folder> {
        let root = root.into();
        for folder in ["objects", "branches", "new"] {
            fs::create_dir_all(root.join(folder))?;
        }
        sync_folder(&root)?;
        Ok(Folder {
            root,
            pending: BTreeSet::new(),
            kept: BTreeSet::new(),
            written: 0,
            #[cfg(test)]
            stop: Default::default(),
        })
    }

    /// Called before each change of the disk.
    fn step(&self) -> io::Result<()> {
        #[cfg(test)]
        if let Some(left) = self.stop.get() {
            self.stop.set(Some(left.checked_sub(1).ok_or(ErrorKind::Interrupted)?));
        }
        Ok(())
    }

    fn object(&self, name: &Digest) -> PathBuf {
        let hex = name.to_string();
        let hex = hex.trim_start_matches("sha256:");
        self.root.join("objects").join(&hex[..2]).join(&hex[2..])
    }

    /// A file with these bytes, which has no place yet.
    fn write_new(&mut self, bytes: &[u8]) -> io::Result<(PathBuf, File)> {
        loop {
            self.written += 1;
            let name = format!("{}-{}", std::process::id(), self.written);
            let path = self.root.join("new").join(name);
            self.step()?;
            match File::create_new(&path) {
                // Left by a program that was stopped.
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
                Ok(mut file) => {
                    self.step()?;
                    file.write_all(bytes)?;
                    return Ok((path, file));
                }
            }
        }
    }

    /// Waits until the disk has all the objects.
    fn sync(&mut self) -> io::Result<()> {
        let mut folders = BTreeSet::from([self.root.join("objects")]);
        for name in &self.pending {
            let path = self.object(name);
            self.step()?;
            File::open(&path)?.sync_all()?;
            folders.insert(path.parent().expect("in a folder").into());
        }
        for folder in folders {
            self.step()?;
            sync_folder(&folder)?;
        }
        self.kept.append(&mut self.pending);
        Ok(())
    }
}

impl Store for Folder {
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>> {
        let bytes = match fs::read(self.object(name)) {
            Err(e) if e.kind() == ErrorKind::NotFound => return Err(missing(name)),
            bytes => bytes?,
        };
        match Digest::of_file(&bytes) == *name {
            true => Ok(bytes),
            false => Err(wrong(format!("the object {name} is damaged"))),
        }
    }

    fn put(&mut self, bytes: &[u8]) -> io::Result<Digest> {
        let name = Digest::of_file(bytes);
        if self.kept.contains(&name) || self.pending.contains(&name) {
            return Ok(name);
        }
        let path = self.object(&name);
        // The file can be there, but damaged by a crash, or not on the disk yet.
        if !fs::read(&path).is_ok_and(|old| old == bytes) {
            let (new, _) = self.write_new(bytes)?;
            self.step()?;
            fs::create_dir_all(path.parent().expect("in a folder"))?;
            self.step()?;
            fs::rename(new, &path)?;
        }
        self.pending.insert(name);
        Ok(name)
    }

    fn branches(&self) -> io::Result<BTreeMap<String, Digest>> {
        let mut found = BTreeMap::new();
        for file in fs::read_dir(self.root.join("branches"))? {
            let file = file?;
            let name = file.file_name();
            let branch = name.to_str().and_then(branch_name);
            let branch = branch.ok_or_else(|| wrong(format!("{name:?} is not a branch")))?;
            if let Some(tip) = read_branch(&file.path())? {
                found.insert(branch, tip);
            }
        }
        Ok(found)
    }

    fn move_branch(&mut self, branch: &str, from: Option<Digest>, to: Digest) -> io::Result<bool> {
        let folder = self.root.join("branches");
        let path = folder.join(file_name(branch)?);
        // Before the lock: this can take time.
        self.sync()?;
        // Free again when this file is closed, even by a crash.
        let lock = File::options().create(true).append(true).open(self.root.join("lock"))?;
        lock.lock()?;
        if read_branch(&path)? != from {
            return Ok(false);
        }
        let (new, file) = self.write_new(format!("{to}\n").as_bytes())?;
        self.step()?;
        file.sync_all()?;
        self.step()?;
        fs::rename(new, &path)?;
        self.step()?;
        sync_folder(&folder)?;
        Ok(true)
    }
}

fn missing(name: &Digest) -> io::Error {
    io::Error::new(ErrorKind::NotFound, format!("there is no object {name}"))
}

/// So that the disk has the names of the files, and not only their bytes.
fn sync_folder(path: &Path) -> io::Result<()> {
    // Elsewhere, a folder cannot be opened, and the system does this alone.
    if cfg!(unix) { File::open(path)?.sync_all() } else { Ok(()) }
}

fn read_branch(path: &Path) -> io::Result<Option<Digest>> {
    let text = match fs::read_to_string(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        text => text?,
    };
    let tip = text.strip_suffix('\n').and_then(|t| t.parse().ok());
    tip.ok_or_else(|| wrong(format!("{} is damaged", path.display()))).map(Some)
}

/// Capital letters are changed too: on some systems, `Main` and `main` are the same file.
fn file_name(branch: &str) -> io::Result<String> {
    if branch.is_empty() {
        return Err(io::Error::new(ErrorKind::InvalidInput, "a branch needs a name"));
    }
    let safe = |b: u8| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_');
    let name = |b| if safe(b) { (b as char).to_string() } else { format!("%{b:02x}") };
    Ok(branch.bytes().map(name).collect())
}

fn branch_name(file: &str) -> Option<String> {
    let mut parts = file.split('%');
    let mut bytes = parts.next()?.as_bytes().to_vec();
    for part in parts {
        bytes.push(u8::from_str_radix(part.get(..2)?, 16).ok()?);
        bytes.extend(&part.as_bytes()[2..]);
    }
    let branch = String::from_utf8(bytes).ok()?;
    (file_name(&branch).ok()? == file).then_some(branch)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree;

    fn folder(test: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("herbrand-{test}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        path
    }

    fn rows(count: u32, step: usize) -> Vec<Vec<u8>> {
        (0..count).step_by(step).map(|i| format!("row {i:05}").into_bytes()).collect()
    }

    fn read(store: &impl Store, name: Digest) -> Vec<Vec<u8>> {
        let mut found = Vec::new();
        let mut keep = |row: &[u8]| {
            found.push(row.to_vec());
            Ok(())
        };
        tree::read(store, name, &mut keep).unwrap();
        found
    }

    /// The program stops at every possible step, and what the disk did not promise to keep
    /// is lost or damaged. The branch is then at the old table or at the new one, whole.
    #[test]
    fn a_crash_never_damages_a_branch() {
        let (old, new) = (rows(3_000, 3), rows(3_000, 2));
        let root = folder("crash");
        let mut seen = [0; 2];
        for stop in 0.. {
            let _ = fs::remove_dir_all(&root);
            let mut store = Folder::open(&root).unwrap();
            let first = tree::write(&mut store, &old).unwrap();
            assert!(store.move_branch("main", None, first).unwrap());

            let mut store = Folder::open(&root).unwrap();
            store.stop.set(Some(stop));
            let result = tree::write(&mut store, &new)
                .and_then(|second| store.move_branch("main", Some(first), second));
            for (i, name) in store.pending.iter().enumerate() {
                let path = store.object(name);
                match (i + stop) % 3 {
                    0 => fs::remove_file(path).unwrap(),
                    1 => fs::write(path, "H").unwrap(),
                    _ => {}
                }
            }

            let mut store = Folder::open(&root).unwrap();
            let tip = store.branches().unwrap()["main"];
            let found = read(&store, tip);
            assert!(found == if tip == first { &old[..] } else { &new[..] });
            seen[usize::from(tip != first)] += 1;
            // Then, the same work succeeds.
            let second = tree::write(&mut store, &new).unwrap();
            assert!(store.move_branch("main", Some(tip), second).unwrap());
            assert!(read(&Folder::open(&root).unwrap(), second) == new);
            if result.is_ok() {
                break;
            }
        }
        fs::remove_dir_all(&root).unwrap();
        assert!(seen[0] > 20 && seen[1] >= 2, "{seen:?}");
    }

    #[test]
    fn only_one_program_moves_a_branch() {
        let root = folder("move");
        let count = 8;
        let first = Folder::open(&root).unwrap().put(b"0").unwrap();
        assert!(Folder::open(&root).unwrap().move_branch("main", None, first).unwrap());
        let moved = std::thread::scope(|s| {
            let move_it = |i: u32| {
                let mut store = Folder::open(&root).unwrap();
                let to = store.put(&i.to_be_bytes()).unwrap();
                store.move_branch("main", Some(first), to).unwrap()
            };
            let all: Vec<_> = (0..count).map(|i| s.spawn(move || move_it(i))).collect();
            all.into_iter().map(|t| t.join().unwrap()).filter(|m| *m).count()
        });
        assert_eq!(moved, 1);
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_branch_can_have_any_name() {
        let root = folder("names");
        let mut store = Folder::open(&root).unwrap();
        let tip = store.put(b"x").unwrap();
        let names = ["main", "Main", "../up", "a/b", "é%41", ".", "con:1", " "];
        for name in names {
            assert!(store.move_branch(name, None, tip).unwrap(), "{name}");
        }
        let found: BTreeSet<String> = store.branches().unwrap().into_keys().collect();
        assert_eq!(found, names.map(String::from).into());
        assert!(store.move_branch("", None, tip).is_err());
        assert_eq!(branch_name("%4d"), Some("M".into()));
        for wrong in ["M", "%4D", "%4", "%", "%zz", "%61", "%é"] {
            assert_eq!(branch_name(wrong), None, "{wrong}");
        }
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_damaged_object_is_never_read() {
        let root = folder("damaged");
        let mut store = Folder::open(&root).unwrap();
        let name = store.put(b"some bytes").unwrap();
        assert_eq!(store.get(&name).unwrap(), b"some bytes");
        fs::write(store.object(&name), "some bytez").unwrap();
        assert!(store.get(&name).unwrap_err().to_string().contains("is damaged"));
        // Writing it again repairs it.
        assert_eq!(Folder::open(&root).unwrap().put(b"some bytes").unwrap(), name);
        assert_eq!(store.get(&name).unwrap(), b"some bytes");
        assert!(store.get(&Digest::of_file(b"?")).unwrap_err().to_string().contains("no object"));
        fs::remove_dir_all(&root).unwrap();
    }
}
