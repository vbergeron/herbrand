//! Effects: what changes the rows of an `input`.
//!
//! `+ row` and `- row` are effects. An `action` is declared in the program: it reads the
//! data, and gives effects. A `change` is a named group of both. It is not a part of the
//! program, and everything in it reads the data as it was before.
//!
//! Each case of an action is checked and evaluated as a rule with a name that a program
//! cannot write, `promote.standard`. Its arguments are those of the action, then all the
//! values in its effects. So the types, and the order of the conditions, have the same
//! meaning as in a rule. The kernel and SWI-Prolog never see these rules.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{self, Atom, Decl, Expr, ExprKind, Header, Item, Literal, Name, Param};
use crate::core::{Kind, Lit, Program, Term, place};
use crate::data::{Row, Schema};
use crate::diag::{Diag, Span};
use crate::eval::{self, Evaluator};
use crate::types::{not_constant, wildcard};
use crate::{lower, parser, statics, types};

/// The actions of a program that passed the checks.
pub struct Actions {
    /// The program, where each action is an `input`: to read `promote(c42)` in a change.
    syntax: ast::Program,
    signatures: Program,
    /// The program, and a rule for each case.
    program: Program,
    /// For each action, the rule of each case, and its effects.
    cases: BTreeMap<String, Vec<(String, Vec<Shape>)>>,
}

/// An effect without its values: the sign, the `input`, and its number of columns.
#[derive(Debug, Clone)]
struct Shape {
    add: bool,
    input: String,
    columns: usize,
}

/// A change whose types are right.
#[derive(Debug, Clone)]
pub struct Change {
    pub name: String,
    items: Vec<(Span, Act)>,
}

#[derive(Debug, Clone)]
enum Act {
    Effect { add: bool, row: Row },
    Call { action: String, args: Vec<Term> },
}

/// The rows to add and those to remove, for each `input`. They are real changes: the former
/// were not there, and the latter were.
pub type Delta = BTreeMap<String, (BTreeSet<Row>, BTreeSet<Row>)>;

impl Change {
    /// Then it can only be applied to data that satisfies every `given`.
    pub fn runs_actions(&self) -> bool {
        self.items.iter().any(|(_, act)| matches!(act, Act::Call { .. }))
    }
}

impl Actions {
    /// The rest of the program must be correct.
    pub fn new(source: &ast::Program) -> Result<Actions, Vec<Diag>> {
        let mut inputs: BTreeMap<&str, &Vec<Param>> = BTreeMap::new();
        for decl in &source.decls {
            if let Decl::Input { name, params } = decl {
                inputs.insert(&name.text, params);
            }
        }
        let mut diags = Vec::new();
        let (mut syntax, mut rules) = (source.clone(), source.clone());
        for decls in [&mut syntax.decls, &mut rules.decls] {
            decls.retain(|d| !matches!(d, Decl::Action { .. }));
        }
        let mut cases: BTreeMap<String, Vec<(String, Vec<Shape>)>> = BTreeMap::new();
        for decl in &source.decls {
            let Decl::Action { name, params, cases: all } = decl else { continue };
            syntax.decls.push(Decl::Input { name: name.clone(), params: params.clone() });
            types::unique(params.iter().map(|p| &p.name), "parameter", &mut diags);
            types::unique(all.iter().map(|c| &c.name), "case", &mut diags);
            let mut used = BTreeSet::new();
            let shapes = cases.entry(name.text.clone()).or_default();
            for case in all {
                let rule = format!("{}.{}", name.text, case.name.text);
                let written = mentioned(case);
                used.extend(written.iter().cloned());
                let Some(found) = effects(&inputs, &rule, case, &mut diags) else { continue };
                // A parameter that this case does not need is not a mistake.
                let given = params.iter().map(|p| Expr {
                    kind: match written.contains(&p.name.text) {
                        true => ExprKind::Var(p.name.text.clone()),
                        false => ExprKind::Wildcard,
                    },
                    span: p.name.span,
                });
                let values = case.effects.iter().flat_map(|e| e.atom.args.iter().cloned());
                let rule_name = Name { text: rule.clone(), span: case.name.span };
                let conclusion = Literal::Atom(Atom {
                    name: rule_name.clone(),
                    args: given.chain(values).collect(),
                });
                let columns = case.effects.iter().enumerate().flat_map(|(i, e)| {
                    let columns = inputs[e.atom.name.text.as_str()].iter();
                    columns.map(move |p| {
                        // Two effects can be on the same `input`.
                        let text = format!("{i}.{}", p.name.text);
                        Param { name: Name { text, span: p.name.span }, ty: p.ty.clone() }
                    })
                });
                let header = Header {
                    name: rule_name,
                    params: params.iter().cloned().chain(columns).collect(),
                    result: None,
                };
                let clause = ast::Clause { premises: case.premises.clone(), conclusion };
                let case = ast::Case { name: case.name.clone(), clause };
                rules.decls.push(Decl::Rule { header, cases: vec![case] });
                shapes.push((rule, found));
            }
            if let Some(p) = params.iter().find(|p| !used.contains(&p.name.text)) {
                let message =
                    format!("action {}: no case uses the parameter `{}`", name.text, p.name.text);
                diags.push(Diag::new(p.name.span, message).help(
                    "a case reads the parameters by their name: `| vip: client(c, Vip) -> ...`",
                ));
            }
        }
        if !diags.is_empty() {
            return Err(diags);
        }
        let signatures = lower::lower(&syntax, &types::check(&syntax)?)?;
        let mut program = lower::lower(&rules, &types::check(&rules)?)?;
        for decl in &source.decls {
            let Decl::Action { name, params, .. } = decl else { continue };
            for (rule, _) in &cases[&name.text] {
                let pred = program.preds.get_mut(rule).expect("added above");
                pred.kind = Kind::Action { inputs: params.len() };
            }
        }
        statics::check(&mut program)?;
        Ok(Actions { syntax, signatures, program, cases })
    }

    pub fn changes(&self, text: &str) -> Result<Vec<Change>, Vec<Diag>> {
        let mut diags = Vec::new();
        let mut out = Vec::new();
        for change in parser::parse_changes(text)? {
            match self.typed(&change) {
                Ok(change) => out.push(change),
                Err(mut e) => diags.append(&mut e),
            }
        }
        if diags.is_empty() { Ok(out) } else { Err(diags) }
    }

    fn typed(&self, change: &ast::Change) -> Result<Change, Vec<Diag>> {
        let place = format!("change {:?}", change.name);
        let mut diags = Vec::new();
        for item in &change.items {
            let Atom { name, args } = item.atom();
            let problem = match (self.signatures.preds.get(&name.text), item) {
                (None, _) => {
                    let message = format!("{place}: `{}` is not declared", name.text);
                    let help = match item {
                        Item::Effect(_) => "the program has no `input` with this name",
                        Item::Call(_) => "the program has no `action` with this name",
                    };
                    Some(Diag::new(name.span, message).help(help))
                }
                (Some(p), Item::Effect(_))
                    if p.kind != Kind::Input || self.cases.contains_key(&name.text) =>
                {
                    Some(not_an_input(&place, name))
                }
                (Some(_), Item::Call(_)) if !self.cases.contains_key(&name.text) => {
                    let message = format!("{place}: `{}` is not an action", name.text);
                    let help = "write `+` or `-` before a row, to add it or to remove it";
                    Some(Diag::new(name.span, message).help(help))
                }
                _ => args.iter().find_map(not_constant).map(|span| {
                    let message = format!("{place}: a change contains only plain values");
                    let help = "to find values in the data, declare an `action`";
                    Diag::new(span, message).help(help)
                }),
            };
            diags.extend(problem);
        }
        if !diags.is_empty() {
            return Err(diags);
        }
        let atoms: Vec<Literal> =
            change.items.iter().map(|i| Literal::Atom(i.atom().clone())).collect();
        let types = types::check_query(&self.syntax, &place, &atoms)?;
        let (_, lits) = lower::lower_query(&mut self.signatures.clone(), &atoms, &types)?;
        let items = change.items.iter().zip(lits).map(|(item, lit)| {
            let Lit::Atom(name, args) = lit else { unreachable!("one atom for each item") };
            let act = match item {
                Item::Effect(e) => Act::Effect { add: e.add, row: self.row(&name, &args) },
                Item::Call(_) => Act::Call { action: name, args },
            };
            (item.atom().name.span, act)
        });
        Ok(Change { name: change.name.clone(), items: items.collect() })
    }

    fn row(&self, input: &str, values: &[Term]) -> Row {
        let table = Schema::new(&self.signatures).table(input).expect("it is an input");
        table.row_of(values).expect("the types were checked")
    }

    pub fn delta(
        &self,
        change: &Change,
        tables: &BTreeMap<String, BTreeSet<Row>>,
        world: Option<&eval::World>,
    ) -> Result<Delta, Vec<Diag>> {
        let mut diags = Vec::new();
        let mut delta = Delta::new();
        let evaluator = Evaluator::new(&self.program);
        for (span, act) in &change.items {
            let effects = match act {
                Act::Effect { add, row } => vec![(*add, row.clone())],
                Act::Call { action, args } => {
                    let world = world.expect("the caller gives the data to run an action");
                    match self.run(&evaluator, world, action, args) {
                        Ok(effects) => effects,
                        Err((message, help)) => {
                            let message = format!("change {:?}: {message}", change.name);
                            diags.push(Diag::new(*span, message).help(help));
                            continue;
                        }
                    }
                }
            };
            for (add, row) in effects {
                let there = tables.get(row.input()).is_some_and(|t| t.contains(&row));
                let problem = match (add, there) {
                    (true, true) => Some(format!("{row} is already there")),
                    (false, false) => Some(format!("{row} is not there")),
                    _ => None,
                };
                if let Some(message) = problem {
                    let message = format!("change {:?}: {message}", change.name);
                    let mut d = Diag::new(*span, message);
                    d.help = (!add).then(|| alike(tables, &row)).flatten();
                    diags.push(d);
                }
                let (added, removed) = delta.entry(row.input().into()).or_default();
                if add { added } else { removed }.insert(row);
            }
        }
        // A row that is added and removed already has an error: it is there, or it is not.
        if diags.is_empty() { Ok(delta) } else { Err(diags) }
    }

    /// The effects of an action, or a message and a hint.
    #[allow(clippy::type_complexity)]
    fn run(
        &self,
        evaluator: &Evaluator,
        world: &eval::World,
        action: &str,
        args: &[Term],
    ) -> Result<Vec<(bool, Row)>, (String, &'static str)> {
        let shown: Vec<String> =
            args.iter().map(|a| self.program.show(a, &|_| "_".into())).collect();
        let call = format!("{action}({})", shown.join(", "));
        let mut out = Vec::new();
        for (rule, shapes) in &self.cases[action] {
            let mut pattern: Vec<Option<Term>> = args.iter().cloned().map(Some).collect();
            pattern.resize(self.program.preds[rule].params.len(), None);
            let found = evaluator.call_all(world, rule, &pattern).map_err(|_| {
                (format!("a number is too large in {call}"), "nothing was recorded")
            })?;
            for tuple in found {
                let mut values = &tuple[args.len()..];
                for shape in shapes {
                    let (row, rest) = values.split_at(shape.columns);
                    values = rest;
                    out.push((shape.add, self.row(&shape.input, row)));
                }
            }
        }
        if out.is_empty() {
            let help = "its conditions read the data as it was before this change";
            return Err((format!("no case of the action applies to {call}"), help));
        }
        Ok(out)
    }
}

fn not_an_input(place: &str, name: &Name) -> Diag {
    Diag::new(name.span, format!("{place}: `{}` is not an `input`", name.text))
        .help("only the rows of an `input` can change: the rules compute the rest")
}

/// Some rows that start with the same value as this one.
fn alike(tables: &BTreeMap<String, BTreeSet<Row>>, row: &Row) -> Option<String> {
    let same = |r: &&Row| r.values()[0] == row.values()[0];
    let found: Vec<String> =
        tables.get(row.input())?.iter().filter(same).take(3).map(Row::to_string).collect();
    (!found.is_empty()).then(|| format!("there is {}", found.join(", ")))
}

/// The effects of one case. `None` if there is a problem.
fn effects(
    inputs: &BTreeMap<&str, &Vec<Param>>,
    rule: &str,
    case: &ast::ActionCase,
    diags: &mut Vec<Diag>,
) -> Option<Vec<Shape>> {
    let place = place(rule, &case.name.text);
    let before = diags.len();
    let mut out = Vec::new();
    for ast::Effect { add, atom } in &case.effects {
        let Some(columns) = inputs.get(atom.name.text.as_str()) else {
            diags.push(not_an_input(&place, &atom.name));
            continue;
        };
        if atom.args.len() != columns.len() {
            let (name, n) = (&atom.name.text, columns.len());
            let plural = if n == 1 { "" } else { "s" };
            let found = atom.args.len();
            let message = format!("{place}: `{name}` takes {n} argument{plural}, found {found}");
            diags.push(Diag::new(atom.name.span, message));
        }
        if let Some(span) = atom.args.iter().find_map(wildcard) {
            let message = format!("{place}: `_` is ambiguous in an effect: which row is it?");
            let help = "name the value, and find it with a condition: \
                        `client(c, s) -> - client(c, s)`";
            diags.push(Diag::new(span, message).help(help));
        }
        out.push(Shape { add: *add, input: atom.name.text.clone(), columns: columns.len() });
    }
    (diags.len() == before).then_some(out)
}

/// The variables written in a case.
fn mentioned(case: &ast::ActionCase) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for l in &case.premises {
        match l {
            Literal::Atom(a) | Literal::Not(a) => a.args.iter().for_each(|e| names(e, &mut out)),
            Literal::Compare { left, right, .. } => {
                names(left, &mut out);
                names(right, &mut out);
            }
        }
    }
    case.effects.iter().flat_map(|e| &e.atom.args).for_each(|e| names(e, &mut out));
    out
}

fn names(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Var(name) => {
            out.insert(name.clone());
        }
        ExprKind::Record(fields) => fields.iter().for_each(|(_, e)| names(e, out)),
        ExprKind::Field(e, _) => names(e, out),
        ExprKind::List(items, rest) => {
            items.iter().chain(rest.as_deref()).for_each(|e| names(e, out))
        }
        ExprKind::Binary(_, l, r) => {
            names(l, out);
            names(r, out);
        }
        ExprKind::Call(a) => a.args.iter().for_each(|e| names(e, out)),
        ExprKind::Constructor(_, value) => value.iter().for_each(|e| names(e, out)),
        ExprKind::Int(_) | ExprKind::Wildcard | ExprKind::Symbol(_) => {}
    }
}
