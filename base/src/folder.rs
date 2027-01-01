//! The commands that work on a folder, with its rules, its data and their versions.

use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;

use herbrand_base::{At, Base, Error};
use herbrand_history::{Id, Refused, Time};

use crate::{LIMIT, clock, fail};

/// What can be written after the command, as `--name value`.
#[derive(Default)]
pub struct Options<'a> {
    pub branch: Option<&'a str>,
    pub note: Option<&'a str>,
    pub time: Option<&'a str>,
    pub rules_at: Option<&'a str>,
    pub data_at: Option<&'a str>,
}

impl Options<'_> {
    /// The names of those that were given.
    pub fn used(&self) -> Vec<&'static str> {
        let all = [
            (self.branch, "--branch"),
            (self.note, "--note"),
            (self.time, "--time"),
            (self.rules_at, "--rules-at"),
            (self.data_at, "--data-at"),
        ];
        all.into_iter().filter(|(value, _)| value.is_some()).map(|(_, name)| name).collect()
    }
}

/// An error, and the file that it talks about.
struct Problem<'a>(Error, &'a str, String);

pub fn run(command: &str, folder: &str, text: &str, options: &Options, strict: bool) -> ExitCode {
    match act(command, folder, text, options, strict) {
        Ok(code) => code,
        Err(Problem(Error::Source(diags), path, source)) => fail(&diags, path, &source, false),
        Err(Problem(e, ..)) => {
            eprintln!("error: {}", message(&e));
            ExitCode::FAILURE
        }
    }
}

/// The same as the library says, with dates instead of seconds.
fn message(e: &Error) -> String {
    match e {
        Error::Refused(Refused::TimeGoesBack { last, given }) => {
            let (last, given) = (clock::show(*last), clock::show(*given));
            format!("the time {given} is before the last version, of {last}")
        }
        Error::Nothing { branch, time } => {
            format!("the branch `{branch}` had no version yet at {}", clock::show(*time))
        }
        e => e.to_string(),
    }
}

fn act<'a>(
    command: &str,
    folder: &str,
    text: &'a str,
    options: &Options,
    strict: bool,
) -> Result<ExitCode, Problem<'a>> {
    let plain = |e: Error| Problem(e, text, String::new());
    let time = |given: Option<&str>| match given {
        None => Ok(clock::now()),
        Some(t) => clock::read(t).ok_or_else(|| {
            let message = format!("`{t}` is not a time: write 2026-03-01, or 2026-03-01T09:30");
            plain(Error::Other(message))
        }),
    };
    let (branch, note) = (options.branch.unwrap_or("main"), options.note.unwrap_or(""));
    let file = || {
        std::fs::read_to_string(text)
            .map_err(|e| plain(Error::Other(format!("cannot read {text}: {e}"))))
    };
    if command == "new" {
        let source = file()?;
        let base = Base::create(folder, &source, [], note, time(options.time)?)
            .map_err(|e| Problem(e, text, source))?;
        println!("{folder}: a new folder, with the rules of {text}");
        let tip = base.rules.tip(branch).map_err(|e| plain(e.into()))?;
        return Ok(verdict(base.rules.version(tip).and_then(|v| v.conflict.as_deref())));
    }
    if !std::path::Path::new(folder).is_dir() {
        let message = format!("there is no folder {folder}: `herbrand new` makes one");
        return Err(plain(Error::Other(message)));
    }
    let mut base = Base::open(folder).map_err(plain)?;
    match command {
        "rules" => {
            let (source, time) = (file()?, time(options.time)?);
            base.accepts_time(&[branch], time).map_err(plain)?;
            let id = base
                .write_rules(branch, &source, note, time)
                .map_err(|e| Problem(e, text, source))?;
            println!("new rules on {branch}");
            let rules = verdict(base.rules.version(id).and_then(|v| v.conflict.as_deref()));
            let data = base.follow(branch, note, time).map_err(plain)?;
            Ok(match data.and_then(|id| base.data.version(id)?.conflict.clone()) {
                None => rules,
                Some(why) => {
                    println!("the data does not suit them");
                    verdict(Some(&why))
                }
            })
        }
        "apply" => {
            let source = file()?;
            let all = base
                .apply(branch, &source, time(options.time)?)
                .map_err(|e| Problem(e, text, source))?;
            let mut code = ExitCode::SUCCESS;
            for a in &all {
                println!("{}: +{} -{}", a.name, a.added, a.removed);
                code = verdict(a.conflict.as_deref());
            }
            Ok(code)
        }
        "branch" => {
            base.branch(text, branch).map_err(plain)?;
            println!("new branch {text}, from {branch}");
            Ok(ExitCode::SUCCESS)
        }
        "merge" => {
            let brought = base.merge(branch, text, time(options.time)?).map_err(plain)?;
            println!("{branch}: {} {text}", if brought { "merged" } else { "nothing new in" });
            let tips = (base.rules.tip(branch), base.data.tip(branch));
            let (rules, data) = (tips.0.map_err(|e| plain(e.into()))?, tips.1);
            let data = data.map_err(|e| plain(e.into()))?;
            let rules = base.rules.version(rules).and_then(|v| v.conflict.as_deref());
            Ok(verdict(rules.or(base.data.version(data).and_then(|v| v.conflict.as_deref()))))
        }
        "log" => {
            log(&base, branch).map_err(plain)?;
            Ok(ExitCode::SUCCESS)
        }
        "query" => {
            let rules = At::new(branch, time(options.rules_at)?);
            let data = At::new(branch, time(options.data_at)?);
            let answer = base.ask(text, rules, data, strict, LIMIT).map_err(|e| match e {
                Error::Source(_) => Problem(e, "query", text.into()),
                e => plain(e),
            })?;
            if let Some(why) = answer.warning {
                eprintln!("warning: the rules are in conflict: {why}");
            }
            print!("{}", answer.text);
            Ok(ExitCode::SUCCESS)
        }
        _ => unreachable!("`main` only gives these commands"),
    }
}

fn verdict(conflict: Option<&str>) -> ExitCode {
    let Some(why) = conflict else { return ExitCode::SUCCESS };
    println!("in conflict: {}", why.replace('\n', "\n             "));
    ExitCode::FAILURE
}

/// The history of a branch, the oldest version first. It can be read as a file of changes:
/// the rest is in comments.
fn log(base: &Base, branch: &str) -> Result<(), Error> {
    let mut entries: BTreeMap<(Time, u8, usize), String> = BTreeMap::new();
    let comment = |text: &str| -> String {
        text.lines().map(|l| format!("-- {l}\n")).collect::<Vec<_>>().concat()
    };
    let conflict = |why: &Option<String>| {
        why.as_ref().map_or(String::new(), |w| comment(&format!("in conflict: {w}")))
    };
    let order = |ids: Vec<Id>| ids.into_iter().rev().enumerate().collect::<Vec<_>>();
    let mut before: Option<Id> = None;
    for (i, id) in order(base.rules.log(branch)?.collect()) {
        let v = base.rules.version(id).expect("the log only has those that are left");
        // Which declarations changed. The first version has them all.
        let mut names = BTreeSet::new();
        if let Some(before) = before.replace(id) {
            for c in base.rules.diff(before, id)?.into_values() {
                names.extend(c.added.iter().chain(&c.removed).map(|d| d.name().to_string()));
            }
        }
        let names: Vec<String> = names.into_iter().collect();
        let mut title = format!("{}  rules  {}", clock::show(v.time), v.note);
        if !names.is_empty() {
            title = format!("{}  ({})", title.trim_end(), names.join(", "));
        }
        entries.insert((v.time, 0, i), comment(title.trim_end()) + &conflict(&v.conflict));
    }
    let mut before: Option<Id> = None;
    for (i, id) in order(base.data.log(branch)?.collect()) {
        let v = base.data.version(id).expect("the log only has those that are left");
        let changes = match before.replace(id) {
            Some(before) => base.data.diff(before, id)?,
            None => base
                .data
                .state(id)?
                .into_iter()
                .map(|(n, rows)| {
                    (n, herbrand_history::Changes { added: rows, ..Default::default() })
                })
                .collect(),
        };
        let mut effects = String::new();
        for c in changes.values() {
            c.removed.iter().for_each(|row| effects += &format!("  - {row}\n"));
            c.added.iter().for_each(|row| effects += &format!("  + {row}\n"));
        }
        if effects.is_empty() && v.conflict.is_none() {
            continue;
        }
        let mut text = comment(&format!("{}  data", clock::show(v.time))) + &conflict(&v.conflict);
        if !effects.is_empty() {
            text += &format!("change {:?}\n{effects}", v.note.text);
        }
        entries.insert((v.time, 1, i), text);
    }
    print!("{}", entries.into_values().collect::<Vec<_>>().join("\n"));
    Ok(())
}
