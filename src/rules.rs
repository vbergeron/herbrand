//! A program and its data, ready to answer questions.
//!
//! ```
//! # let source = "symbol Person\ntype Segment = Vip | Standard\ninput client(id: Person, segment: Segment)";
//! use herbrand::rules::Rules;
//!
//! let rules = Rules::new(source).unwrap();
//! let client = rules.schema().table("client").unwrap();
//! let row = client.row([("id", "c42".into()), ("segment", "Vip".into())]).unwrap();
//!
//! let world = rules.world([("client", [&row])]).unwrap();
//! let prolog = world.query(r#"client(c42, s?)"#, 10).unwrap();
//! # assert!(prolog.contains(r#"client('"c42"', vip)."#));
//! ```
//!
//! Nothing here knows where the rows come from, nor that they may have a history.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ast;
use crate::core::{self, Kind, Lit, Program, Statement, Ty, TypeDef};
use crate::data::{Row, Schema, Value};
use crate::diag::{Diag, Span};
use crate::eval::{self, Evaluator, GaveUp, Values};
use crate::relation::Relation;
use crate::{lower, parser, prolog, statics, types};

/// A program that passed every check that needs no proof.
pub struct Rules {
    syntax: ast::Program,
    core: Program,
}

/// Data that a program accepts. Only [`Rules::world`] makes one: every `input` has its rows,
/// their types are right, and every `given` holds. So every law that is proved holds too.
pub struct World<'a> {
    rules: &'a Rules,
    tables: BTreeMap<String, BTreeSet<Row>>,
    /// The same rows, for the evaluator.
    rows: eval::World,
}

/// Why data is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Invalid {
    /// This `input` has no rows, not even an empty list.
    Missing(String),
    /// These rows are for something that is not an `input` of the program.
    NotAnInput(String),
    /// The row was made for another table, or for another version of the program.
    WrongRow { input: String, row: Row },
    /// The `given`, and the values for which it does not hold.
    Broken { given: String, values: Vec<(String, String)> },
    /// A number became too large while checking this `given`.
    TooLarge { given: String },
}

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Invalid::Missing(input) => write!(f, "there is no data for `{input}`"),
            Invalid::NotAnInput(name) => write!(f, "`{name}` is not an `input` of the program"),
            Invalid::WrongRow { input, row } => write!(f, "`{input}` cannot contain {row}"),
            Invalid::Broken { given, values } => {
                write!(f, "`{given}` is broken by the data: ")?;
                for (i, (name, value)) in values.iter().enumerate() {
                    write!(f, "{}{name} = {value}", if i > 0 { ", " } else { "" })?;
                }
                Ok(())
            }
            Invalid::TooLarge { given } => {
                write!(f, "`{given}` cannot be checked: a number is too large")
            }
        }
    }
}

impl Rules {
    pub fn new(source: &str) -> Result<Rules, Vec<Diag>> {
        let syntax = parser::parse(source)?;
        let types = types::check(&syntax)?;
        let mut core = lower::lower(&syntax, &types);
        statics::check(&mut core)?;
        Ok(Rules { syntax, core })
    }

    pub fn core(&self) -> &Program {
        &self.core
    }

    pub(crate) fn into_core(self) -> Program {
        self.core
    }

    pub fn schema(&self) -> Schema<'_> {
        Schema::new(&self.core)
    }

    /// Accepts the rows of every `input`, or tells all that is wrong. Of each `given` that
    /// is broken, only one example is reported.
    pub fn world<'r, N: AsRef<str>, R: IntoIterator<Item = &'r Row>>(
        &self,
        tables: impl IntoIterator<Item = (N, R)>,
    ) -> Result<World<'_>, Vec<Invalid>> {
        let mut problems = Vec::new();
        let mut found: BTreeMap<String, BTreeSet<Row>> = BTreeMap::new();
        for (name, rows) in tables {
            if let Some(rows) = self.accept(name.as_ref(), rows, &mut problems) {
                found.entry(name.as_ref().into()).or_default().extend(rows);
            }
        }
        for table in self.schema().tables().filter(|t| !found.contains_key(t.name())) {
            problems.push(Invalid::Missing(table.name().into()));
        }
        if !problems.is_empty() {
            return Err(problems);
        }
        let rows = found.iter().map(|(name, rows)| (name.clone(), terms(rows))).collect();
        let evaluator = Evaluator::new(&self.core);
        // No limit: a `given` lists its values from the data, and the rules terminate.
        self.holds(|given| evaluator.broken(&rows, given, usize::MAX))?;
        Ok(World { rules: self, tables: found, rows })
    }

    /// The rows that this `input` can contain. `None` if it is not an `input`.
    fn accept<'r>(
        &self,
        name: &str,
        rows: impl IntoIterator<Item = &'r Row>,
        problems: &mut Vec<Invalid>,
    ) -> Option<BTreeSet<Row>> {
        let Some(table) = self.schema().table(name) else {
            problems.push(Invalid::NotAnInput(name.into()));
            return None;
        };
        let types: Vec<&Ty> = table.columns().map(|(_, ty)| ty).collect();
        let fits = |row: &&Row| {
            row.input() == name
                && row.values().len() == types.len()
                && row.values().iter().zip(&types).all(|(v, ty)| self.fits(v, ty))
        };
        let (good, bad): (Vec<&Row>, Vec<&Row>) = rows.into_iter().partition(fits);
        let wrong = |row: &Row| Invalid::WrongRow { input: name.into(), row: row.clone() };
        problems.extend(bad.into_iter().map(wrong));
        Some(good.into_iter().cloned().collect())
    }

    /// Reports each `given` for which values are found that break it.
    fn holds(
        &self,
        broken: impl Fn(&Statement) -> Result<Option<Values>, GaveUp>,
    ) -> Result<(), Vec<Invalid>> {
        let mut problems = Vec::new();
        for given in &self.core.givens {
            let name = given.name.clone();
            match broken(&given.statement) {
                Ok(None) => {}
                Ok(Some(values)) => {
                    let vars = given.statement.vars.iter().enumerate();
                    let named = vars.filter(|(_, v)| !v.name.is_empty()).filter_map(|(i, v)| {
                        let value = self.core.show(values.get(&i)?, &|_| "_".into());
                        Some((v.name.clone(), value))
                    });
                    problems.push(Invalid::Broken { given: name, values: named.collect() });
                }
                Err(GaveUp) => problems.push(Invalid::TooLarge { given: name }),
            }
        }
        if problems.is_empty() { Ok(()) } else { Err(problems) }
    }

    /// Does the value have this type, in this program?
    fn fits(&self, value: &Value, ty: &Ty) -> bool {
        match (ty, value) {
            (Ty::Int, Value::Int(_)) => true,
            (Ty::Nat, Value::Int(n)) => *n >= 0,
            (Ty::List(ty), Value::List(items)) => items.iter().all(|v| self.fits(v, ty)),
            (Ty::Named(name), _) => match (self.core.types.get(name), value) {
                (Some(TypeDef::Symbol), Value::Symbol(_)) => true,
                (Some(TypeDef::Enum(cs)), Value::Choice(c)) => cs.contains(c),
                (Some(TypeDef::Record(types)), Value::Record(n, fields)) => {
                    n == name
                        && types.len() == fields.len()
                        && (types.iter().zip(fields))
                            .all(|((n, ty), (m, value))| n == m && self.fits(value, ty))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// The Prolog program that answers a query. It is an error if the answer depends on an
    /// `input`: without data, `no` would be misleading.
    pub fn query(&self, query: &str, limit: usize) -> Result<String, Vec<Diag>> {
        self.answer(query, None, limit)
    }

    fn answer(
        &self,
        text: &str,
        data: Option<&eval::World>,
        limit: usize,
    ) -> Result<String, Vec<Diag>> {
        let mut core = self.core.clone();
        let query = parser::parse_query(text)?;
        let types = types::check_query(&self.syntax, &query)?;
        let (vars, lits) = lower::lower_query(&mut core, &query, &types);
        let lits: Vec<_> = core::naturals(&vars).chain(lits).collect();
        if data.is_none()
            && let Some(input) = input_needed(&core, &lits)
        {
            let len = text.lines().next().unwrap_or("").chars().count();
            let message = format!("this question needs the rows of `{input}`");
            return Err(vec![
                Diag::new(Span { line: 1, col: 1, len }, message)
                    .help("the command cannot load data yet; `Rules::world` can, from Rust"),
            ]);
        }
        Ok(prolog::emit_query(&core, data, &vars, &lits, limit))
    }
}

fn terms(rows: &BTreeSet<Row>) -> Relation {
    rows.iter().map(Row::terms).collect()
}

impl<'a> World<'a> {
    /// The same data after a change: for each `input`, the rows to add and those to remove.
    /// Only what the change can touch is checked, so this is much faster than
    /// [`Rules::world`]. Both accept the same data, but may not give the same example of a
    /// broken `given`.
    pub fn change<'r, N: AsRef<str>, R: IntoIterator<Item = &'r Row>>(
        &self,
        changes: impl IntoIterator<Item = (N, R, R)>,
    ) -> Result<World<'a>, Vec<Invalid>> {
        let mut problems = Vec::new();
        let mut tables = self.tables.clone();
        for (name, added, removed) in changes {
            let name = name.as_ref();
            let Some(added) = self.rules.accept(name, added, &mut problems) else { continue };
            let table = tables.get_mut(name).expect("a world has every input");
            for row in removed {
                table.remove(row);
            }
            table.extend(added);
        }
        if !problems.is_empty() {
            return Err(problems);
        }
        let mut rows = self.rows.clone();
        let mut changed = eval::World::new();
        for (name, table) in &tables {
            let before = &self.tables[name];
            if table != before {
                changed.insert(name.clone(), terms(&(table ^ before)));
                rows.insert(name.clone(), terms(table));
            }
        }
        let evaluator = Evaluator::new(&self.rules.core);
        let touched = evaluator.touched(&changed);
        self.rules.holds(|given| evaluator.broken_by(&rows, given, &touched, usize::MAX))?;
        Ok(World { rules: self.rules, tables, rows })
    }

    /// The Prolog program that answers a query about this data.
    pub fn query(&self, query: &str, limit: usize) -> Result<String, Vec<Diag>> {
        self.rules.answer(query, Some(&self.rows), limit)
    }
}

/// An `input` on which these conditions depend, directly or through a rule.
fn input_needed(program: &Program, lits: &[Lit]) -> Option<String> {
    let relation = |l: &Lit| match l {
        Lit::Atom(p, _) | Lit::Not(p, _) => Some(p.clone()),
        _ => None,
    };
    let mut seen = BTreeSet::new();
    let mut todo: Vec<String> = lits.iter().filter_map(relation).collect();
    while let Some(name) = todo.pop() {
        let pred = &program.preds[&name];
        if pred.kind == Kind::Input {
            return Some(name);
        }
        if seen.insert(name) {
            todo.extend(pred.clauses.iter().flat_map(|c| &c.body).filter_map(relation));
        }
    }
    None
}
