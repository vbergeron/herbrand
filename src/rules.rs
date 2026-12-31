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
//! let prolog = world.query(r#"client("c42", s)"#, 10).unwrap();
//! # assert!(prolog.contains(r#"client('"c42"', vip)."#));
//! ```
//!
//! Nothing here knows where the rows come from, nor that they may have a history.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ast;
use crate::core::{self, Kind, Lit, Program, Ty, TypeDef};
use crate::data::{Row, Schema, Value};
use crate::diag::{Diag, Span};
use crate::eval::{self, Evaluator};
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
        let mut found: BTreeMap<String, BTreeSet<&Row>> = BTreeMap::new();
        for (name, rows) in tables {
            let name = name.as_ref();
            let Some(table) = self.schema().table(name) else {
                problems.push(Invalid::NotAnInput(name.into()));
                continue;
            };
            let types: Vec<&Ty> = table.columns().map(|(_, ty)| ty).collect();
            let accepted = found.entry(name.into()).or_default();
            for row in rows {
                let values = row.values();
                let fits = row.input() == name
                    && values.len() == types.len()
                    && values.iter().zip(&types).all(|(v, ty)| self.fits(v, ty));
                if fits {
                    accepted.insert(row);
                } else {
                    problems.push(Invalid::WrongRow { input: name.into(), row: row.clone() });
                }
            }
        }
        for table in self.schema().tables().filter(|t| !found.contains_key(t.name())) {
            problems.push(Invalid::Missing(table.name().into()));
        }
        if !problems.is_empty() {
            return Err(problems);
        }
        let terms = |rows: BTreeSet<&Row>| rows.into_iter().map(Row::terms).collect();
        let rows = found.into_iter().map(|(name, rows)| (name, terms(rows))).collect();
        let evaluator = Evaluator::new(&self.core);
        for given in &self.core.givens {
            // No limit: a `given` lists its values from the data, and the rules terminate.
            let name = given.name.clone();
            match evaluator.broken(&rows, &given.statement, usize::MAX) {
                Ok(None) => {}
                Ok(Some(values)) => {
                    let vars = given.statement.vars.iter().enumerate();
                    let named = vars.filter(|(_, v)| !v.name.is_empty()).filter_map(|(i, v)| {
                        let value = self.core.show(values.get(&i)?, &|_| "_".into());
                        Some((v.name.clone(), value))
                    });
                    problems.push(Invalid::Broken { given: name, values: named.collect() });
                }
                Err(_) => problems.push(Invalid::TooLarge { given: name }),
            }
        }
        if problems.is_empty() { Ok(World { rules: self, rows }) } else { Err(problems) }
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

impl World<'_> {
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
