//! Runs SWI-Prolog, and keeps what it compiled.

use std::fs::{self, File};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;

use herbrand_history::Digest;

use crate::Error;

pub const FOLDER: &str = "prolog";

pub struct Prolog {
    folder: PathBuf,
    /// A compiled file is only good for the version of SWI-Prolog that made it.
    version: OnceLock<Digest>,
}

impl Prolog {
    pub fn new(base: &Path) -> Prolog {
        Prolog { folder: base.join(FOLDER), version: OnceLock::new() }
    }

    fn version(&self) -> Result<Digest, Error> {
        if let Some(version) = self.version.get() {
            return Ok(*version);
        }
        let mut command = Command::new("swipl");
        let found = Digest::of_file(output(command.arg("--version"), "")?.as_bytes());
        Ok(*self.version.get_or_init(|| found))
    }

    /// The compiled file of this program. It is made if it is not there.
    pub fn compile(&self, name: &str, text: &str) -> Result<String, Error> {
        let digest = Digest::of([text.as_bytes(), self.version()?.as_ref()]);
        self.file(name, digest, || Ok(text.into()))
    }

    /// The compiled file of a table. `text` is only called if it is not there.
    ///
    /// `empty` is the text of this table without rows. So the same rows in another table, or
    /// another way to write tables, make another file.
    pub fn compile_table(
        &self,
        empty: &str,
        rows: Digest,
        text: impl FnOnce() -> Result<String, Error>,
    ) -> Result<String, Error> {
        let digest = Digest::of([rows, self.version()?, Digest::of([empty])]);
        self.file("table", digest, text)
    }

    fn file(
        &self,
        name: &str,
        digest: Digest,
        text: impl FnOnce() -> Result<String, Error>,
    ) -> Result<String, Error> {
        let hex = digest.to_string().replace("sha256:", "");
        let path = fs::canonicalize(self.folder.parent().expect("inside the base"))?
            .join(FOLDER)
            .join(format!("{name}-{hex}.qlf"));
        let shown = path.to_str().ok_or_else(|| io::Error::other("the path is not a text"))?;
        if path.exists() {
            return Ok(shown.into());
        }
        fs::create_dir_all(&self.folder)?;
        // Several programs can do this at the same time: each one has its own files, and the
        // last step is the only one that others can see.
        let own = format!("new-{}-{name}-{hex}", std::process::id());
        let source = self.folder.join(format!("{own}.pl"));
        let compiled = self.folder.join(format!("{own}.qlf"));
        fs::write(&source, text()?)?;
        let mut command = Command::new("swipl");
        command.current_dir(&self.folder).args(["-q", "-f", "none", "-g"]);
        command.args([&format!("qcompile('{own}.pl')"), "-t", "halt"]);
        let result = output(&mut command, "");
        fs::remove_file(&source)?;
        result?;
        File::open(&compiled)?.sync_all()?;
        fs::rename(&compiled, &path)?;
        Ok(shown.into())
    }

    /// Runs a program, and gives what it prints.
    pub fn run(&self, program: &str) -> Result<String, Error> {
        let mut command = Command::new("swipl");
        command.args(["-q", "-f", "none", "-g"]);
        command.args(["load_files(user:program, [stream(user_input)])", "-t", "halt"]);
        output(&mut command, program)
    }
}

/// It is an error if the program prints one.
fn output(command: &mut Command, input: &str) -> Result<String, Error> {
    let failed = |message: String| Error::Prolog(message);
    let all = |c: &mut Command| {
        c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()
    };
    let mut child = all(command).map_err(|e| failed(format!("cannot start swipl: {e}")))?;
    let mut stdin = child.stdin.take().expect("piped above");
    let input = input.to_string();
    // In a thread: Prolog may block on its output before it has read everything.
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let Output { status, stdout, stderr } = child.wait_with_output()?;
    match writer.join().expect("writing does not panic") {
        // It stopped before the end: its own message is better.
        Err(e) if e.kind() != ErrorKind::BrokenPipe => return Err(e.into()),
        _ => {}
    }
    let errors = String::from_utf8_lossy(&stderr);
    if !status.success() || !errors.is_empty() {
        return Err(failed(format!("{status}\n{errors}")));
    }
    String::from_utf8(stdout).map_err(|e| failed(e.to_string()))
}
