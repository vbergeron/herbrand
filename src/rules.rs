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
use std::sync::Arc;

use crate::action::{Actions, Change, Delta};
use crate::ast;
use crate::core::{Kind, Lit, Pred, Program, Record, Statement, Term, Ty, TypeDef, Var};
use crate::data::{Row, Schema, Value};
use crate::diag::{Diag, Span};
use crate::eval::{self, Evaluator, GaveUp};
use crate::relation::Relation;
use crate::{lower, parser, prolog, statics, types};

/// A program that passed every check that needs no proof.
#[derive(Clone)]
pub struct Rules {
    // Shared by the copies, which cost nothing.
    syntax: Arc<ast::Program>,
    core: Arc<Program>,
    actions: Arc<Actions>,
}

/// Data that a program accepts. Only [`Rules`] makes one: every `input` has its rows,
/// their types are right, and every `given` holds. So every law that is proved holds too.
pub struct World {
    rules: Rules,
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
        let mut core = lower::lower(&syntax, &types)?;
        statics::check(&mut core)?;
        let actions = Actions::new(&syntax)?;
        Ok(Rules { syntax: syntax.into(), core: core.into(), actions: actions.into() })
    }

    pub fn core(&self) -> &Program {
        &self.core
    }

    pub(crate) fn into_core(self) -> Program {
        Arc::unwrap_or_clone(self.core)
    }

    pub fn schema(&self) -> Schema<'_> {
        Schema::new(&self.core)
    }

    /// Accepts the rows of every `input`, or tells all that is wrong. Of each `given` that
    /// is broken, only one example is reported.
    pub fn world<'r, N: AsRef<str>, R: IntoIterator<Item = &'r Row>>(
        &self,
        tables: impl IntoIterator<Item = (N, R)>,
    ) -> Result<World, Vec<Invalid>> {
        self.holds(self.tables(tables)?, None)
    }

    /// The same result as [`Rules::world`], faster when something is close to it: `before`
    /// can have other rows, other rules, or both.
    ///
    /// A `given` that means the same for both rules is only checked for what the rows
    /// changed. If they did not change, it is not checked at all.
    pub fn world_after<'r, N: AsRef<str>, R: IntoIterator<Item = &'r Row>>(
        &self,
        before: &World,
        tables: impl IntoIterator<Item = (N, R)>,
    ) -> Result<World, Vec<Invalid>> {
        self.holds(self.tables(tables)?, Some(before))
    }

    /// All that can change the answer to this `given`. `None` if there is no such `given`.
    pub fn scope(&self, given: &str) -> Option<Scope> {
        let given = self.core.givens.iter().find(|g| g.name == given)?;
        Some(Scope::new(&self.core, &given.statement))
    }

    /// The rows of every `input`, with the right types.
    fn tables<'r, N: AsRef<str>, R: IntoIterator<Item = &'r Row>>(
        &self,
        tables: impl IntoIterator<Item = (N, R)>,
    ) -> Result<BTreeMap<String, BTreeSet<Row>>, Vec<Invalid>> {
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
        if problems.is_empty() { Ok(found) } else { Err(problems) }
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

    /// Reports each `given` that these tables break.
    fn holds(
        &self,
        tables: BTreeMap<String, BTreeSet<Row>>,
        before: Option<&World>,
    ) -> Result<World, Vec<Invalid>> {
        let mut rows = eval::World::new();
        let mut changed = eval::World::new();
        let nothing = (BTreeSet::new(), Relation::default());
        for (name, table) in &tables {
            let old = before.and_then(|w| Some((w.tables.get(name)?, w.rows.get(name)?)));
            let (old, old_rows) = old.unwrap_or((&nothing.0, &nothing.1));
            if table == old {
                rows.insert(name.clone(), old_rows.clone());
            } else {
                rows.insert(name.clone(), terms(table));
                if before.is_some() {
                    changed.insert(name.clone(), terms(&(table ^ old)));
                }
            }
        }
        let evaluator = Evaluator::new(&self.core);
        let held: Vec<Scope> = before.map_or(vec![], |w| {
            w.rules.core.givens.iter().map(|g| Scope::new(&w.rules.core, &g.statement)).collect()
        });
        let touched =
            if held.is_empty() { Default::default() } else { evaluator.touched(&changed) };
        let mut problems = Vec::new();
        for given in &self.core.givens {
            let (name, statement) = (given.name.clone(), &given.statement);
            // No limit: a `given` lists its values from the data, and the rules terminate.
            let broken = if held.contains(&Scope::new(&self.core, statement)) {
                evaluator.broken_by(&rows, statement, &touched, usize::MAX)
            } else {
                evaluator.broken(&rows, statement, usize::MAX)
            };
            match broken {
                Ok(None) => {}
                Ok(Some(values)) => {
                    let vars = statement.vars.iter().enumerate();
                    let named = vars.filter(|(_, v)| !v.name.is_empty()).filter_map(|(i, v)| {
                        let value = self.core.show(values.get(&i)?, &|_| "_".into());
                        Some((v.name.clone(), value))
                    });
                    problems.push(Invalid::Broken { given: name, values: named.collect() });
                }
                Err(GaveUp) => problems.push(Invalid::TooLarge { given: name }),
            }
        }
        if problems.is_empty() {
            Ok(World { rules: self.clone(), tables, rows })
        } else {
            Err(problems)
        }
    }

    /// Does the value have this type, in this program?
    fn fits(&self, value: &Value, ty: &Ty) -> bool {
        match (ty, value) {
            (Ty::Int, Value::Int(_)) => true,
            (Ty::Nat, Value::Int(n)) => *n >= 0,
            (Ty::List(ty), Value::List(items)) => items.iter().all(|v| self.fits(v, ty)),
            (Ty::Named(name), _) => match (self.core.types.get(name), value) {
                (Some(TypeDef::Symbol), Value::Symbol(_)) => true,
                (Some(TypeDef::Enum(cs)), Value::Choice(c, value)) => {
                    cs.iter().any(|(d, ty)| match (ty, value) {
                        (None, None) => c == d,
                        (Some(ty), Some(v)) => c == d && self.fits(v, ty),
                        _ => false,
                    })
                }
                (Some(TypeDef::Record(Record { fields: types, .. })), Value::Record(n, fields)) => {
                    n == name
                        && types.len() == fields.len()
                        && (types.iter().zip(fields))
                            .all(|((n, ty), (m, value))| n == m && self.fits(value, ty))
                        && {
                            let args: Vec<Term> = fields.iter().map(|f| f.1.term()).collect();
                            self.core.broken(name, &args).is_none()
                        }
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
        let Question { core, vars, lits, .. } = self.question(text)?;
        if data.is_none()
            && let Some(input) = input_needed(&core, &lits)
        {
            let len = text.lines().next().unwrap_or("").chars().count();
            let message = format!("this question needs the rows of `{input}`");
            return Err(vec![Diag::new(Span { line: 1, col: 1, len }, message).help(
                "`herbrand new` puts the program in a folder, and `herbrand apply` adds rows there",
            )]);
        }
        Ok(prolog::emit_query(&core, data, &vars, &lits, limit))
    }

    /// Reads a file of changes. Their types are right, but what they do depends on the data.
    pub fn changes(&self, text: &str) -> Result<Vec<Change>, Vec<Diag>> {
        self.actions.changes(text)
    }

    /// What a change does to these rows: all of it, or nothing. `world` contains the same
    /// rows. Only a change that runs an action needs it.
    pub fn delta(
        &self,
        change: &Change,
        tables: &BTreeMap<String, BTreeSet<Row>>,
        world: Option<&World>,
    ) -> Result<Delta, Vec<Diag>> {
        self.actions.delta(change, tables, world.map(|w| &w.rows))
    }

    /// Checks a query, to answer it with files that are compiled once and used again.
    pub fn question(&self, text: &str) -> Result<Question, Vec<Diag>> {
        let mut core = Program::clone(&self.core);
        let query = parser::parse_query(text)?;
        let types = types::check_query(&self.syntax, "query", &query)?;
        let (vars, lits) = lower::lower_query(&mut core, &query, &types)?;
        let lits: Vec<_> = core.conditions(&vars, 0).into_iter().chain(lits).collect();
        Ok(Question { core, vars, lits })
    }
}

/// A query that makes sense for some rules.
///
/// Whoever answers it must know that the rows satisfy each `given`, as [`Rules::world`]
/// checks: a [`World`] is the simplest way.
pub struct Question {
    core: Program,
    vars: Vec<Var>,
    lits: Vec<Lit>,
}

impl Question {
    /// The rules, as a Prolog file. It is often the same for two questions.
    pub fn rules(&self) -> String {
        prolog::emit_separately(&self.core)
    }

    /// The tables whose rows can change the answer.
    pub fn inputs(&self) -> Vec<String> {
        let mut names = reached(&self.core, &self.lits);
        names.retain(|name| self.core.preds[name].kind == Kind::Input);
        names.into_iter().collect()
    }

    /// The rows of one of these tables, as a Prolog file.
    pub fn table<'r>(&self, input: &str, rows: impl IntoIterator<Item = &'r Row>) -> String {
        let rows: Vec<Vec<Term>> = rows.into_iter().map(Row::terms).collect();
        prolog::emit_table(input, self.core.preds[input].params.len(), &rows)
    }

    /// The Prolog program that answers, from the files of the rules and of each table that
    /// it needs. They can be compiled.
    pub fn program(&self, files: &[&str], limit: usize) -> String {
        prolog::emit_query_on(files, &self.core, &self.vars, &self.lits, limit)
    }
}

fn terms(rows: &BTreeSet<Row>) -> Relation {
    rows.iter().map(Row::terms).collect()
}

impl World {
    /// Are these exactly the inputs of the program?
    pub fn has_inputs<'n>(&self, names: impl IntoIterator<Item = &'n String>) -> bool {
        names.into_iter().eq(self.tables.keys())
    }

    /// The same data after a change: for each `input`, the rows to add and those to remove.
    /// Only what the change can touch is checked, so this is much faster than
    /// [`Rules::world`]. Both accept the same data, but may not give the same example of a
    /// broken `given`.
    pub fn change<'r, N: AsRef<str>, R: IntoIterator<Item = &'r Row>>(
        &self,
        changes: impl IntoIterator<Item = (N, R, R)>,
    ) -> Result<World, Vec<Invalid>> {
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
        self.rules.holds(tables, Some(self))
    }

    /// The Prolog program that answers a query about this data.
    pub fn query(&self, query: &str, limit: usize) -> Result<String, Vec<Diag>> {
        self.rules.answer(query, Some(&self.rows), limit)
    }
}

/// A statement with every relation and every type that it uses, directly or not. With the
/// same scope and the same rows, the answer is the same.
#[derive(Clone, PartialEq, Debug)]
pub struct Scope {
    statement: Statement,
    preds: BTreeMap<String, Pred>,
    types: BTreeMap<String, TypeDef>,
}

impl Scope {
    fn new(program: &Program, statement: &Statement) -> Scope {
        let lits = statement.hyps.iter().chain(&statement.goals);
        let mut preds: BTreeMap<String, Pred> = reached(program, lits)
            .into_iter()
            .map(|name| (name.clone(), program.preds[&name].clone()))
            .collect();
        // Moving a rule in the file does not change it.
        let nowhere = Span { line: 0, col: 0, len: 0 };
        for pred in preds.values_mut() {
            pred.span = nowhere;
            pred.clauses.iter_mut().for_each(|c| c.span = nowhere);
        }
        let mut vars: Vec<&Var> = statement.vars.iter().chain(&statement.ex).collect();
        for pred in preds.values() {
            vars.extend(pred.params.iter().chain(pred.clauses.iter().flat_map(|c| &c.vars)));
        }
        let mut types = BTreeMap::new();
        let mut todo: Vec<&Ty> = vars.into_iter().map(|v| &v.ty).collect();
        while let Some(ty) = todo.pop() {
            match ty {
                Ty::List(item) => todo.push(item),
                Ty::Named(name) if !types.contains_key(name) => {
                    let Some(def) = program.types.get(name) else { continue };
                    let mut moved = def.clone();
                    if let TypeDef::Record(r) = &mut moved {
                        r.span = nowhere;
                    }
                    types.insert(name.clone(), moved);
                    match def {
                        TypeDef::Record(r) => todo.extend(r.fields.iter().map(|(_, ty)| ty)),
                        TypeDef::Enum(cs) => {
                            todo.extend(cs.iter().filter_map(|(_, ty)| ty.as_ref()))
                        }
                        TypeDef::Symbol => {}
                    }
                }
                _ => {}
            }
        }
        Scope { statement: statement.clone(), preds, types }
    }

    /// Whose rows matter.
    pub fn inputs(&self) -> impl Iterator<Item = &str> {
        self.preds.iter().filter(|(_, p)| p.kind == Kind::Input).map(|(name, _)| name.as_str())
    }

    /// The same bytes for equal scopes, and only for them. They are meant for a digest. They
    /// can change with Herbrand: then, what was remembered has to be checked again.
    pub fn bytes(&self) -> Vec<u8> {
        format!("{self:?}").into_bytes()
    }
}

/// Every relation on which these conditions depend, directly or through a rule.
fn reached<'l>(program: &Program, lits: impl IntoIterator<Item = &'l Lit>) -> BTreeSet<String> {
    let relation = |l: &Lit| match l {
        Lit::Atom(p, _) | Lit::Not(p, _) => Some(p.clone()),
        _ => None,
    };
    let mut seen = BTreeSet::new();
    let mut todo: Vec<String> = lits.into_iter().filter_map(relation).collect();
    while let Some(name) = todo.pop() {
        if seen.insert(name.clone()) {
            let clauses = &program.preds[&name].clauses;
            todo.extend(clauses.iter().flat_map(|c| &c.body).filter_map(relation));
        }
    }
    seen
}

/// An `input` on which these conditions depend.
fn input_needed(program: &Program, lits: &[Lit]) -> Option<String> {
    reached(program, lits).into_iter().find(|name| program.preds[name].kind == Kind::Input)
}
