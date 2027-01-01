//! Rules and data in one folder, each with its versions, and questions about any pair of
//! them.
//!
//! ```text
//! objects/, roots/   two histories, `rules` and `data`: see `herbrand_history::store`
//! prolog/            rules and tables that SWI-Prolog compiled
//! checked/           pairs of rules and data that fit together
//! ```
//!
//! The last two can be deleted at any time: they are made again when they are needed.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;
use std::{fmt, fs, io};

use herbrand::action::Change;
use herbrand::data::Row;
use herbrand::diag::Diag;
use herbrand::rules::{Rules, World};
use herbrand::source::{Declaration, join, split};
use herbrand_history::store::{Folder, Swept};
use herbrand_history::{Changes, Digest, History, Id, Pruned, Refused, Time, sweep, table};

mod contents;
mod prolog;

pub use contents::{Note, Program, Tables};
use prolog::Prolog;

/// The digest of what was checked is a name, so an empty file is enough.
const CHECKED: &str = "checked";

pub struct Base {
    pub rules: History<Program, Arc<Folder>>,
    pub data: History<Tables, Arc<Folder>>,
    path: PathBuf,
    prolog: Prolog,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Refused(Refused),
    /// What is wrong in the text of a program or of a query.
    Source(Vec<Diag>),
    /// The branch has no version that old.
    Nothing {
        branch: String,
        time: Time,
    },
    /// These rules cannot be used, or not in strict mode.
    Rules(String),
    /// The data does not suit the rules.
    Data(String),
    Prolog(String),
    Other(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Refused(e) => write!(f, "{e}"),
            Error::Source(diags) => {
                let messages: Vec<&str> = diags.iter().map(|d| d.message.as_str()).collect();
                write!(f, "{}", messages.join("\n"))
            }
            Error::Nothing { branch, time } => {
                write!(f, "the branch `{branch}` had no version yet at this time ({})", time.0)
            }
            Error::Rules(message) => write!(f, "the rules are in conflict: {message}"),
            Error::Other(message) => write!(f, "{message}"),
            Error::Data(message) => write!(f, "the data does not suit the rules: {message}"),
            Error::Prolog(message) => write!(f, "SWI-Prolog failed: {message}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<Refused> for Error {
    fn from(e: Refused) -> Error {
        Error::Refused(e)
    }
}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Error {
        Error::Refused(e.into())
    }
}

/// A moment of a branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct At<'a> {
    pub branch: &'a str,
    pub time: Time,
    /// Skips the versions in conflict, and takes the last valid one before the time.
    pub valid: bool,
}

impl<'a> At<'a> {
    pub fn new(branch: &'a str, time: Time) -> At<'a> {
        At { branch, time, valid: false }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Answer {
    pub text: String,
    /// Why the rules are in conflict, when they can answer all the same.
    pub warning: Option<String>,
    pub rules: Id,
    pub data: Id,
}

/// A change that was recorded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Applied {
    pub name: String,
    pub id: Id,
    /// Numbers of rows.
    pub added: usize,
    pub removed: usize,
    pub conflict: Option<String>,
}

impl Base {
    /// A new folder, with a first program on the branch `main` and the rows of every input,
    /// which can be empty. The program can be in conflict, but it must make sense.
    pub fn create(
        path: impl Into<PathBuf>,
        program: &str,
        tables: impl IntoIterator<Item = Row>,
        note: &str,
        time: Time,
    ) -> Result<Base, Error> {
        let path = path.into();
        let rules = Rules::new(program).map_err(Error::Source)?;
        let declarations = split(program).map_err(Error::Source)?;
        let folder = Arc::new(Folder::open(&path)?);
        let start = [((), declarations)];
        let program =
            History::start(Program, folder.clone(), "rules", "main", start, note.into(), time)?;
        let note = Note { rules: program.tip("main")?, text: note.into() };
        let mut all: BTreeMap<String, BTreeSet<Row>> =
            rules.schema().tables().map(|t| (t.name().into(), Default::default())).collect();
        for row in tables {
            all.entry(row.input().into()).or_default().insert(row);
        }
        let contents = Tables::default();
        contents.know(note.rules, rules);
        let data = History::start(contents, folder, "data", "main", all, note, time)?;
        Ok(Base { rules: program, data, prolog: Prolog::new(&path), path })
    }

    pub fn open(path: impl Into<PathBuf>) -> Result<Base, Error> {
        let path = path.into();
        let folder = Arc::new(Folder::open(&path)?);
        let missing = || Refused::Store(format!("{} has no history yet", path.display()));
        let rules = History::open(Program, folder.clone(), "rules")?.ok_or_else(missing)?;
        let data = History::open(Tables::default(), folder, "data")?.ok_or_else(missing)?;
        Ok(Base { rules, data, prolog: Prolog::new(&path), path })
    }

    /// Replaces the program of a branch. If it does not compile or if a law is not proved,
    /// the version is in conflict.
    pub fn write_rules(
        &mut self,
        branch: &str,
        program: &str,
        note: &str,
        time: Time,
    ) -> Result<Id, Error> {
        let declarations = split(program).map_err(Error::Source)?;
        Ok(self.rules.commit(branch, [((), declarations)], note.into(), time)?)
    }

    /// Checks the data of a branch with its last rules, and records the result. An `input`
    /// that these rules have added starts without rows. One that they no longer declare goes
    /// away if it has no rows; otherwise the data is in conflict, and nothing is lost.
    ///
    /// Call it after [`Base::write_rules`], so that a question finds data that suits the
    /// last rules. `None` when nothing was to be done, or when the rules make no sense.
    pub fn follow(&mut self, branch: &str, note: &str, time: Time) -> Result<Option<Id>, Error> {
        let (rules, tip) = (self.rules.tip(branch)?, self.data.tip(branch)?);
        let program = match self.program(rules) {
            Err(Error::Source(_)) => return Ok(None),
            program => program?,
        };
        let version = self.data.version(tip).expect("the tip is there");
        if version.note.rules == rules {
            return Ok(None);
        }
        let declared: Vec<String> = program.schema().tables().map(|t| t.name().into()).collect();
        let (old, new): (Vec<&String>, Vec<&String>) =
            declared.iter().partition(|name| version.tables.contains_key(*name));
        let mut gone = Vec::new();
        for name in version.tables.keys().filter(|name| !old.contains(name)) {
            if self.data.table(tip, name)?.is_empty() {
                gone.push(name.clone());
            }
        }
        let note = Note { rules, text: note.into() };
        let new: Vec<_> = new.into_iter().map(|name| table(name.clone(), [])).collect();
        for name in &gone {
            self.data.remove(branch, name, note.clone(), time)?;
        }
        Ok(Some(self.data.commit(branch, new, note, time)?))
    }

    /// Applies a file of changes: each one makes a version, named after it. If one cannot
    /// be applied, none is. A change that breaks a `given` can be: it makes a version in
    /// conflict.
    pub fn apply(&mut self, branch: &str, text: &str, time: Time) -> Result<Vec<Applied>, Error> {
        let rules = self.rules.tip(branch)?;
        let program = self.usable(rules)?;
        let changes = program.changes(text).map_err(Error::Source)?;
        let tip = self.data.tip(branch)?;
        let digests = &self.data.version(tip).expect("the tip is there").tables;
        let mut state = self.data.state(tip)?;
        // First without recording anything.
        let mut world: Option<Rc<World>> = self.data.contents().kept(rules, digests);
        let mut plan = Vec::new();
        for (i, change) in changes.iter().enumerate() {
            if change.runs_actions() && world.is_none() {
                let found = program.world(&state).map_err(|problems| {
                    let why = contents::shown(&problems);
                    Error::Data(format!(
                        "{why}
change {:?} runs an action, which needs valid data: solve this with `+` and `-` first",
                        change.name
                    ))
                })?;
                let found = Rc::new(found);
                if i == 0 {
                    self.data.contents().keep(rules, digests.clone(), found.clone());
                }
                world = Some(found);
            }
            let delta = program.delta(change, &state, world.as_deref()).map_err(Error::Source)?;
            // Only worth it if another action follows.
            world = match world {
                Some(w) if changes[i + 1..].iter().any(Change::runs_actions) => {
                    w.change(delta.iter().map(|(name, (a, r))| (name, a, r))).ok().map(Rc::new)
                }
                _ => None,
            };
            let changes = delta.into_iter().map(|(name, (added, removed))| {
                let rows = state.entry(name.clone()).or_default();
                removed.iter().for_each(|row| _ = rows.remove(row));
                rows.extend(added.iter().cloned());
                (name, Changes { added, removed })
            });
            plan.push((change.name.clone(), changes.collect::<Vec<_>>()));
        }
        let mut out = Vec::new();
        for (name, changes) in plan {
            let count = |of: fn(&Changes<Row>) -> usize| changes.iter().map(|(_, c)| of(c)).sum();
            let (added, removed) = (count(|c| c.added.len()), count(|c| c.removed.len()));
            let note = Note { rules, text: name.clone() };
            let id = self.data.change(branch, changes, note, time)?;
            let conflict = self.data.version(id).expect("just recorded").conflict.clone();
            out.push(Applied { name, id, added, removed, conflict });
        }
        Ok(out)
    }

    /// Refuses a time that is before the last version of one of these branches, in the rules
    /// or in the data. What changes both asks first, so as not to stop in the middle.
    pub fn accepts_time(&self, branches: &[&str], time: Time) -> Result<(), Error> {
        for branch in branches {
            self.rules.accepts_time(branch, time)?;
            self.data.accepts_time(branch, time)?;
        }
        Ok(())
    }

    /// A new branch of the rules and of the data, to try something.
    pub fn branch(&mut self, name: &str, from: &str) -> Result<(), Error> {
        let (rules, data) = (self.rules.tip(from)?, self.data.tip(from)?);
        for known in [self.rules.tip(name), self.data.tip(name)] {
            if known.is_ok() {
                return Err(Refused::BranchExists(name.into()).into());
            }
        }
        self.rules.branch(name, rules)?;
        Ok(self.data.branch(name, data)?)
    }

    /// Brings the rules and the data of a branch into another one. `false` when there was
    /// nothing to bring. The result can be in conflict. If the rules that result make no
    /// sense, the data waits: correct them, and merge again.
    pub fn merge(&mut self, into: &str, from: &str, time: Time) -> Result<bool, Error> {
        self.accepts_time(&[into, from], time)?;
        let text = format!("merge {from}");
        let brought = self.rules.merge(into, from, text.clone(), time)?.is_some();
        let rules = self.rules.tip(into)?;
        self.usable(rules)?;
        let note = Note { rules, text: text.clone() };
        let data = self.data.merge(into, from, note, time)?.is_some();
        self.follow(into, &text, time)?;
        Ok(brought || data)
    }

    /// The rules of a version, if they make sense. A law may be unproved.
    fn usable(&self, rules: Id) -> Result<Rules, Error> {
        let conflict = || self.rules.version(rules).and_then(|v| v.conflict.clone());
        self.program(rules).map_err(|e| match (e, conflict()) {
            (Error::Source(_), Some(message)) => Error::Rules(message),
            (e, _) => e,
        })
    }

    /// The compiled rules of a version, to make rows, or a note for a version of the data.
    pub fn program(&self, version: Id) -> Result<Rules, Error> {
        if let Some(rules) = self.data.contents().known(version) {
            return Ok(rules);
        }
        let state = self.rules.state(version)?;
        let rules = Rules::new(&source(&state)).map_err(Error::Source)?;
        self.data.contents().know(version, rules.clone());
        Ok(rules)
    }

    /// The version of a branch at a moment.
    fn at<C: herbrand_history::Contents>(
        history: &History<C, Arc<Folder>>,
        at: At,
    ) -> Result<Id, Error> {
        let found = match at.valid {
            false => history.as_of(at.branch, at.time)?,
            true => history.valid_as_of(at.branch, at.time)?,
        };
        found.ok_or_else(|| Error::Nothing { branch: at.branch.into(), time: at.time })
    }

    /// Answers a question with the rules of a moment, and the data of a moment.
    ///
    /// What counts is that they fit together. They can come from different times, and the
    /// data can be in conflict with the rules of its own time. Rules with a law that is not
    /// proved answer with a warning, and are refused in strict mode.
    pub fn ask(
        &self,
        query: &str,
        rules: At,
        data: At,
        strict: bool,
        limit: usize,
    ) -> Result<Answer, Error> {
        let (rules_id, data_id) = (Self::at(&self.rules, rules)?, Self::at(&self.data, data)?);
        let warning = self.rules.version(rules_id).and_then(|v| v.conflict.clone());
        let program = self.usable(rules_id)?;
        if let Some(message) = warning.as_ref().filter(|_| strict) {
            return Err(Error::Rules(message.clone()));
        }
        let question = program.question(query).map_err(Error::Source)?;
        self.fits(rules_id, &program, data_id)?;

        let version = self.data.version(data_id).expect("found above");
        let mut files = vec![self.prolog.compile("rules", &question.rules())?];
        for name in question.inputs() {
            let table = version.tables[&name];
            // The digest names the rows: they are only read if the file is not there.
            let text = || -> Result<String, Error> {
                Ok(question.table(&name, &self.data.table(data_id, &name)?))
            };
            files.push(self.prolog.compile_table(&question.table(&name, []), table, text)?);
        }
        let files: Vec<&str> = files.iter().map(String::as_str).collect();
        let text = self.prolog.run(&question.program(&files, limit))?;
        Ok(Answer { text, warning, rules: rules_id, data: data_id })
    }

    /// Checks the data against these rules, unless this was done before. The inputs that the
    /// rules do not know are left out.
    fn fits(&self, rules: Id, program: &Rules, data: Id) -> Result<(), Error> {
        let version = self.data.version(data).expect("the caller found it");
        if version.note.rules == rules {
            return match &version.conflict {
                None => Ok(()),
                Some(message) => Err(Error::Data(message.clone())),
            };
        }
        let known = |name: &String| program.schema().table(name).is_some();
        // The program that checks is a part of the name: another one could answer otherwise.
        let mut parts = vec![checker()?, self.rules.version(rules).expect("found").tables[&()]];
        for (name, table) in version.tables.iter().filter(|(name, _)| known(name)) {
            parts.extend([Digest::of([name]), *table]);
        }
        let name = Digest::of(parts).to_string().replace(':', "-");
        let file = self.path.join(CHECKED).join(name);
        if file.exists() {
            return Ok(());
        }
        let state = self.data.state(data)?;
        let tables = state.iter().filter(|(name, _)| known(name));
        program.world(tables).map_err(|problems| Error::Data(contents::shown(&problems)))?;
        fs::create_dir_all(self.path.join(CHECKED))?;
        fs::write(file, "")?;
        Ok(())
    }

    /// Forgets the data that was recorded before a time, then the rules that nothing needs
    /// any more, and gives the space back. See [`History::prune`].
    pub fn prune(&mut self, before: Time) -> Result<(Pruned, Pruned, Swept), Error> {
        let data = self.data.prune("main", before, &[])?;
        let rules = self.rules.prune("main", before, &self.needed(&data))?;
        let swept = sweep(self.rules.store())?;
        // They can be made again, and nothing tells which ones are still useful.
        for folder in [CHECKED, prolog::FOLDER] {
            match fs::remove_dir_all(self.path.join(folder)) {
                Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e.into()),
                _ => {}
            }
        }
        Ok((rules, data, swept))
    }

    /// What [`Base::prune`] would lose: rules, then data.
    pub fn prune_dry_run(&self, before: Time) -> Result<(Pruned, Pruned), Error> {
        let data = self.data.prune_dry_run("main", before, &[])?;
        Ok((self.rules.prune_dry_run("main", before, &self.needed(&data))?, data))
    }

    /// The rules that the data left after a pruning was checked with.
    fn needed(&self, pruned: &Pruned) -> Vec<Id> {
        let left = self.data.versions().filter(|(id, _)| !pruned.versions.contains(id));
        left.map(|(_, version)| version.note.rules).collect()
    }
}

/// The text of a program.
fn source(state: &herbrand_history::State<(), Declaration>) -> String {
    join(&state[&()])
}

/// Names the program that is running.
fn checker() -> io::Result<Digest> {
    use std::sync::OnceLock;
    static NAME: OnceLock<Digest> = OnceLock::new();
    if let Some(name) = NAME.get() {
        return Ok(*name);
    }
    let name = Digest::of_file(&fs::read(std::env::current_exe()?)?);
    Ok(*NAME.get_or_init(|| name))
}
