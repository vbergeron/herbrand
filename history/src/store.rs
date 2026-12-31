//! Where objects and roots are kept.
//!
//! An object is some bytes, and its name is their digest: it never changes. A root is a name
//! that leads to an object, such as the last state of a history, and only roots move. So a crash can leave objects that nothing uses, but never a version that is half
//! written.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, TryLockError};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::Digest;

pub trait Store {
    /// It is an error if the object is not there, or if its bytes changed.
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>>;

    /// Until a root leads to it, an object can be lost.
    fn put(&self, bytes: &[u8]) -> io::Result<Digest>;

    fn roots(&self) -> io::Result<BTreeMap<String, Digest>>;

    /// Moves a root, or makes it when `from` is `None`. `false`, and nothing changes, if it
    /// was not at `from`: somebody else moved it.
    ///
    /// Then the root and all the objects that were put before are kept, even if the computer
    /// stops.
    fn move_root(&self, root: &str, from: Option<Digest>, to: Digest) -> io::Result<bool>;

    /// Deletes the objects that are not among those that `used` gives. Nobody else can use
    /// the store meanwhile, or it is an error. See [`crate::sweep`].
    fn sweep(&self, used: &dyn Fn() -> io::Result<BTreeSet<Digest>>) -> io::Result<Swept>;
}

/// What [`crate::sweep`] deleted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Swept {
    pub objects: usize,
    pub bytes: u64,
}

/// So that several histories can share a store.
impl<S: Store + ?Sized> Store for Arc<S> {
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>> {
        (**self).get(name)
    }
    fn put(&self, bytes: &[u8]) -> io::Result<Digest> {
        (**self).put(bytes)
    }
    fn roots(&self) -> io::Result<BTreeMap<String, Digest>> {
        (**self).roots()
    }
    fn move_root(&self, root: &str, from: Option<Digest>, to: Digest) -> io::Result<bool> {
        (**self).move_root(root, from, to)
    }
    fn sweep(&self, used: &dyn Fn() -> io::Result<BTreeSet<Digest>>) -> io::Result<Swept> {
        (**self).sweep(used)
    }
}

/// Nothing is kept when the program ends.
#[derive(Debug, Default)]
pub struct Memory {
    objects: Mutex<BTreeMap<Digest, Vec<u8>>>,
    roots: Mutex<BTreeMap<String, Digest>>,
}

impl Clone for Memory {
    fn clone(&self) -> Memory {
        let (objects, roots) = (locked(&self.objects).clone(), locked(&self.roots).clone());
        Memory { objects: objects.into(), roots: roots.into() }
    }
}

impl Store for Memory {
    fn get(&self, name: &Digest) -> io::Result<Vec<u8>> {
        locked(&self.objects).get(name).cloned().ok_or_else(|| missing(name))
    }

    fn put(&self, bytes: &[u8]) -> io::Result<Digest> {
        let name = Digest::of_file(bytes);
        locked(&self.objects).entry(name).or_insert_with(|| bytes.into());
        Ok(name)
    }

    fn roots(&self) -> io::Result<BTreeMap<String, Digest>> {
        Ok(locked(&self.roots).clone())
    }

    fn move_root(&self, root: &str, from: Option<Digest>, to: Digest) -> io::Result<bool> {
        let mut roots = locked(&self.roots);
        let free = roots.get(root).copied() == from;
        if free {
            roots.insert(root.into(), to);
        }
        Ok(free)
    }

    fn sweep(&self, used: &dyn Fn() -> io::Result<BTreeSet<Digest>>) -> io::Result<Swept> {
        let used = used()?;
        let mut swept = Swept::default();
        locked(&self.objects).retain(|name, bytes| {
            let keep = used.contains(name);
            if !keep {
                swept.objects += 1;
                swept.bytes += bytes.len() as u64;
            }
            keep
        });
        Ok(swept)
    }
}

/// A folder, that several programs can use at the same time:
///
/// ```text
/// objects/7c/21...   an object, in the file that has its digest as a name
/// roots/data         the digest where the root leads
/// new/               files that are being written
/// used               held while the folder is open, and alone by a sweep
/// lock               held while a root moves
/// ```
#[derive(Debug)]
pub struct Folder {
    path: PathBuf,
    used: File,
    state: Mutex<Written>,
    /// The program stops before this many more changes of the disk.
    #[cfg(test)]
    stop: Mutex<Option<usize>>,
}

#[derive(Debug, Default)]
struct Written {
    /// The objects that the disk may not have yet: the system writes them later.
    pending: BTreeSet<Digest>,
    /// Those that it has.
    kept: BTreeSet<Digest>,
    files: usize,
}

impl Folder {
    /// Opens the folder, and makes it if it is not there. This waits for the end of a sweep.
    pub fn open(path: impl Into<PathBuf>) -> io::Result<Folder> {
        let path = path.into();
        for folder in ["objects", "roots", "new"] {
            fs::create_dir_all(path.join(folder))?;
        }
        sync_folder(&path)?;
        let used = lock_file(&path, "used")?;
        used.lock_shared()?;
        Ok(Folder {
            path,
            used,
            state: Default::default(),
            #[cfg(test)]
            stop: Default::default(),
        })
    }

    /// Called before each change of the disk.
    fn step(&self) -> io::Result<()> {
        #[cfg(test)]
        if let Some(left) = &mut *locked(&self.stop) {
            *left = left.checked_sub(1).ok_or(ErrorKind::Interrupted)?;
        }
        Ok(())
    }

    fn object(&self, name: &Digest) -> PathBuf {
        let hex = name.to_string();
        let hex = hex.trim_start_matches("sha256:");
        self.path.join("objects").join(&hex[..2]).join(&hex[2..])
    }

    /// A file with these bytes, which has no place yet.
    fn write_new(&self, bytes: &[u8]) -> io::Result<(PathBuf, File)> {
        loop {
            let count = {
                let mut state = locked(&self.state);
                state.files += 1;
                state.files
            };
            let name = format!("{}-{count}", std::process::id());
            let path = self.path.join("new").join(name);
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

    fn delete_others(&self, used: &BTreeSet<Digest>) -> io::Result<Swept> {
        let used: BTreeSet<PathBuf> = used.iter().map(|name| self.object(name)).collect();
        for file in fs::read_dir(self.path.join("new"))? {
            self.step()?;
            fs::remove_file(file?.path())?;
        }
        let mut swept = Swept::default();
        for folder in fs::read_dir(self.path.join("objects"))? {
            for file in fs::read_dir(folder?.path())? {
                let file = file?;
                if !used.contains(&file.path()) {
                    let size = file.metadata()?.len();
                    self.step()?;
                    fs::remove_file(file.path())?;
                    swept.objects += 1;
                    swept.bytes += size;
                }
            }
        }
        Ok(swept)
    }

    /// Waits until the disk has all the objects.
    fn sync(&self) -> io::Result<()> {
        let mut folders = BTreeSet::from([self.path.join("objects")]);
        let pending = locked(&self.state).pending.clone();
        for name in &pending {
            let path = self.object(name);
            self.step()?;
            File::open(&path)?.sync_all()?;
            folders.insert(path.parent().expect("in a folder").into());
        }
        for folder in folders {
            self.step()?;
            sync_folder(&folder)?;
        }
        let mut state = locked(&self.state);
        state.pending.retain(|name| !pending.contains(name));
        state.kept.extend(pending);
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

    fn put(&self, bytes: &[u8]) -> io::Result<Digest> {
        let name = Digest::of_file(bytes);
        {
            let state = locked(&self.state);
            if state.kept.contains(&name) || state.pending.contains(&name) {
                return Ok(name);
            }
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
        locked(&self.state).pending.insert(name);
        Ok(name)
    }

    fn roots(&self) -> io::Result<BTreeMap<String, Digest>> {
        let mut found = BTreeMap::new();
        for file in fs::read_dir(self.path.join("roots"))? {
            let file = file?;
            let name = file.file_name();
            let root = name.to_str().and_then(root_name);
            let root = root.ok_or_else(|| wrong(format!("{name:?} is not a root")))?;
            if let Some(to) = read_root(&file.path())? {
                found.insert(root, to);
            }
        }
        Ok(found)
    }

    fn move_root(&self, root: &str, from: Option<Digest>, to: Digest) -> io::Result<bool> {
        let folder = self.path.join("roots");
        let path = folder.join(file_name(root)?);
        // Before the lock: this can take time.
        self.sync()?;
        // Free again when this file is closed, even by a crash.
        let lock = lock_file(&self.path, "lock")?;
        lock.lock()?;
        if read_root(&path)? != from {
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

    fn sweep(&self, used: &dyn Fn() -> io::Result<BTreeSet<Digest>>) -> io::Result<Swept> {
        self.used.unlock()?;
        let result = match self.used.try_lock() {
            Ok(()) => used().and_then(|used| self.delete_others(&used)),
            Err(TryLockError::WouldBlock) => {
                Err(io::Error::new(ErrorKind::ResourceBusy, "another program uses this folder"))
            }
            Err(TryLockError::Error(e)) => Err(e),
        };
        self.used.unlock()?;
        self.used.lock_shared()?;
        // For a moment, somebody else could have swept.
        let mut state = locked(&self.state);
        state.pending.clear();
        state.kept.clear();
        result
    }
}

/// What another thread wrote is always whole, even if it stopped.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

fn lock_file(folder: &Path, name: &str) -> io::Result<File> {
    File::options().create(true).append(true).open(folder.join(name))
}

pub(crate) fn wrong(message: String) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, message)
}

fn missing(name: &Digest) -> io::Error {
    io::Error::new(ErrorKind::NotFound, format!("there is no object {name}"))
}

/// So that the disk has the names of the files, and not only their bytes.
fn sync_folder(path: &Path) -> io::Result<()> {
    // Elsewhere, a folder cannot be opened, and the system does this alone.
    if cfg!(unix) { File::open(path)?.sync_all() } else { Ok(()) }
}

fn read_root(path: &Path) -> io::Result<Option<Digest>> {
    let text = match fs::read_to_string(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        text => text?,
    };
    let tip = text.strip_suffix('\n').and_then(|t| t.parse().ok());
    tip.ok_or_else(|| wrong(format!("{} is damaged", path.display()))).map(Some)
}

/// Capital letters are changed too: on some systems, `Main` and `main` are the same file.
fn file_name(root: &str) -> io::Result<String> {
    if root.is_empty() {
        return Err(io::Error::new(ErrorKind::InvalidInput, "a root needs a name"));
    }
    let safe = |b: u8| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_');
    let name = |b| if safe(b) { (b as char).to_string() } else { format!("%{b:02x}") };
    Ok(root.bytes().map(name).collect())
}

fn root_name(file: &str) -> Option<String> {
    let mut parts = file.split('%');
    let mut bytes = parts.next()?.as_bytes().to_vec();
    for part in parts {
        bytes.push(u8::from_str_radix(part.get(..2)?, 16).ok()?);
        bytes.extend(&part.as_bytes()[2..]);
    }
    let root = String::from_utf8(bytes).ok()?;
    (file_name(&root).ok()? == file).then_some(root)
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

    fn read(store: &dyn Store, name: Digest) -> Vec<Vec<u8>> {
        let mut found = Vec::new();
        let mut keep = |row: &[u8]| {
            found.push(row.to_vec());
            Ok(())
        };
        tree::read(store, name, &mut keep).unwrap();
        found
    }

    /// The program stops at every possible step, and what the disk did not promise to keep
    /// is lost or damaged. The root is then at the old table or at the new one, whole.
    #[test]
    fn a_crash_never_damages_a_root() {
        let (old, new) = (rows(3_000, 3), rows(3_000, 2));
        let root = folder("crash");
        let mut seen = [0; 2];
        for stop in 0.. {
            let _ = fs::remove_dir_all(&root);
            let store = Folder::open(&root).unwrap();
            let first = tree::write(&store, &old).unwrap();
            assert!(store.move_root("main", None, first).unwrap());

            let store = Folder::open(&root).unwrap();
            *locked(&store.stop) = Some(stop);
            let result = tree::write(&store, &new)
                .and_then(|second| store.move_root("main", Some(first), second));
            for (i, name) in locked(&store.state).pending.iter().enumerate() {
                let path = store.object(name);
                match (i + stop) % 3 {
                    0 => fs::remove_file(path).unwrap(),
                    1 => fs::write(path, "H").unwrap(),
                    _ => {}
                }
            }

            let store = Folder::open(&root).unwrap();
            let tip = store.roots().unwrap()["main"];
            let found = read(&store, tip);
            assert!(found == if tip == first { &old[..] } else { &new[..] });
            seen[usize::from(tip != first)] += 1;
            // Then, the same work succeeds.
            let second = tree::write(&store, &new).unwrap();
            assert!(store.move_root("main", Some(tip), second).unwrap());
            assert!(read(&Folder::open(&root).unwrap(), second) == new);
            if result.is_ok() {
                break;
            }
        }
        fs::remove_dir_all(&root).unwrap();
        assert!(seen[0] > 20 && seen[1] >= 2, "{seen:?}");
    }

    #[test]
    fn only_one_program_moves_a_root() {
        let root = folder("move");
        let count = 8;
        let first = Folder::open(&root).unwrap().put(b"0").unwrap();
        assert!(Folder::open(&root).unwrap().move_root("main", None, first).unwrap());
        let moved = std::thread::scope(|s| {
            let move_it = |i: u32| {
                let store = Folder::open(&root).unwrap();
                let to = store.put(&i.to_be_bytes()).unwrap();
                store.move_root("main", Some(first), to).unwrap()
            };
            let all: Vec<_> = (0..count).map(|i| s.spawn(move || move_it(i))).collect();
            all.into_iter().map(|t| t.join().unwrap()).filter(|m| *m).count()
        });
        assert_eq!(moved, 1);
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_root_can_have_any_name() {
        let root = folder("names");
        let store = Folder::open(&root).unwrap();
        let tip = store.put(b"x").unwrap();
        let names = ["main", "Main", "../up", "a/b", "é%41", ".", "con:1", " "];
        for name in names {
            assert!(store.move_root(name, None, tip).unwrap(), "{name}");
        }
        let found: BTreeSet<String> = store.roots().unwrap().into_keys().collect();
        assert_eq!(found, names.map(String::from).into());
        assert!(store.move_root("", None, tip).is_err());
        assert_eq!(root_name("%4d"), Some("M".into()));
        for wrong in ["M", "%4D", "%4", "%", "%zz", "%61", "%é"] {
            assert_eq!(root_name(wrong), None, "{wrong}");
        }
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_damaged_object_is_never_read() {
        let root = folder("damaged");
        let store = Folder::open(&root).unwrap();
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
