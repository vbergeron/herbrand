//! What the two histories contain.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::VecDeque;
use std::io;
use std::rc::Rc;

use herbrand::check;
use herbrand::data::Row;
use herbrand::rules::{Invalid, Rules, World};
use herbrand::source::{Declaration, split};
use herbrand::verify::Mode;
use herbrand_history::{Contents, Digest, Id, Step};

use crate::source;

fn text(bytes: &[u8]) -> Option<String> {
    String::from_utf8(bytes.into()).ok()
}

/// A program is one table of declarations. It is in conflict when it does not compile, or
/// when a law is not proved.
pub struct Program;

impl Contents for Program {
    type Name = ();
    type Row = Declaration;
    type Note = String;
    type Conflict = String;

    fn check(&self, step: &Step<Program>) -> io::Result<Option<String>> {
        let problems = check(&source(&step.state()?), Mode::Strict).err();
        Ok(problems
            .map(|all| all.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join("\n")))
    }

    fn write_name(&self, (): &()) -> Vec<u8> {
        vec![]
    }
    fn read_name(&self, bytes: &[u8]) -> Option<()> {
        bytes.is_empty().then_some(())
    }
    fn write_row(&self, row: &Declaration) -> Vec<u8> {
        row.text().into()
    }
    fn read_row(&self, (): &(), bytes: &[u8]) -> Option<Declaration> {
        let source = text(bytes)?;
        let found = split(&source).ok()?;
        found.into_iter().find(|d| d.text() == source)
    }
    fn write_note(&self, note: &String) -> Vec<u8> {
        note.clone().into()
    }
    fn read_note(&self, bytes: &[u8]) -> Option<String> {
        text(bytes)
    }
    fn write_conflict(&self, conflict: &String) -> Vec<u8> {
        conflict.clone().into()
    }
    fn read_conflict(&self, bytes: &[u8]) -> Option<String> {
        text(bytes)
    }
}

/// Comes with each version of the data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Note {
    /// The version of the rules that the data was checked with.
    pub rules: Id,
    pub text: String,
}

/// The rows of each input. They are in conflict when the rules of the note refuse them.
///
/// A version is only checked for what it changed, when the one before is still in memory.
#[derive(Default)]
pub struct Tables {
    rules: RefCell<BTreeMap<Id, Rules>>,
    /// The last ones that were accepted.
    worlds: RefCell<VecDeque<Accepted>>,
}

struct Accepted {
    rules: Id,
    tables: BTreeMap<String, Digest>,
    world: Rc<World>,
}

/// How many to keep: they take memory. One for each branch where work goes on is enough.
const WORLDS: usize = 4;

impl Tables {
    pub(crate) fn know(&self, version: Id, rules: Rules) {
        self.rules.borrow_mut().insert(version, rules);
    }

    pub(crate) fn known(&self, version: Id) -> Option<Rules> {
        self.rules.borrow().get(&version).cloned()
    }

    pub(crate) fn keep(&self, rules: Id, tables: BTreeMap<String, Digest>, world: Rc<World>) {
        let mut worlds = self.worlds.borrow_mut();
        worlds.push_front(Accepted { rules, tables, world });
        worlds.truncate(WORLDS);
    }

    pub(crate) fn kept(&self, rules: Id, tables: &BTreeMap<String, Digest>) -> Option<Rc<World>> {
        let worlds = self.worlds.borrow();
        let found = worlds.iter().find(|w| w.rules == rules && w.tables == *tables);
        found.map(|w| w.world.clone())
    }
}

pub(crate) fn shown(problems: &[Invalid]) -> String {
    problems.iter().map(Invalid::to_string).collect::<Vec<_>>().join("\n")
}

impl Contents for Tables {
    type Name = String;
    type Row = Row;
    type Note = Note;
    type Conflict = String;

    fn check(&self, step: &Step<Tables>) -> io::Result<Option<String>> {
        let rules = self.known(step.note.rules).ok_or_else(|| {
            io::Error::other(format!("the rules {} are not loaded", step.note.rules))
        })?;
        let worlds = self.worlds.borrow();
        let close = step.before.as_ref().and_then(|(_, before)| {
            worlds.iter().find(|w| w.rules == before.note.rules && w.tables == before.tables)
        });
        let world = match close {
            Some(last) if last.rules == step.note.rules => {
                // A table that is new or gone is not a change of its rows.
                if last.world.has_inputs(step.tables.keys()) {
                    let changes = step.changes()?;
                    last.world.change(changes.iter().map(|(name, c)| (name, &c.added, &c.removed)))
                } else {
                    rules.world(&step.state()?)
                }
            }
            Some(last) => rules.world_after(&last.world, &step.state()?),
            None => rules.world(&step.state()?),
        };
        Ok(match world {
            Err(problems) => Some(shown(&problems)),
            Ok(world) => {
                drop(worlds);
                self.keep(step.note.rules, step.tables.clone(), world.into());
                None
            }
        })
    }

    fn write_name(&self, name: &String) -> Vec<u8> {
        name.clone().into()
    }
    fn read_name(&self, bytes: &[u8]) -> Option<String> {
        text(bytes)
    }
    fn write_row(&self, row: &Row) -> Vec<u8> {
        row.bytes()
    }
    fn read_row(&self, table: &String, bytes: &[u8]) -> Option<Row> {
        Row::read(table, bytes)
    }
    fn write_note(&self, note: &Note) -> Vec<u8> {
        format!("{} {}", note.rules, note.text).into()
    }
    fn read_note(&self, bytes: &[u8]) -> Option<Note> {
        let bytes = text(bytes)?;
        let (rules, text) = bytes.split_once(' ')?;
        Some(Note { rules: rules.parse().ok()?, text: text.into() })
    }
    fn write_conflict(&self, conflict: &String) -> Vec<u8> {
        conflict.clone().into()
    }
    fn read_conflict(&self, bytes: &[u8]) -> Option<String> {
        text(bytes)
    }
}
