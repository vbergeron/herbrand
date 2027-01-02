//! Names and types: every name is declared once, every variable has one type.
//!
//! This is done in two passes over each clause. The first one finds the types
//! without separating `Nat` from `Int`; the second one, in `naturals`, does.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;

use crate::ast::*;
use crate::core::{Ty, result_type};
use crate::diag::{Diag, Span};
use crate::lexer::is_bare_symbol;

mod naturals;

struct Relation {
    params: Vec<Ty>,
    result: Option<Ty>,
}

#[derive(Default)]
struct Env {
    /// Record types have their fields; other types have `None`.
    types: BTreeMap<String, Option<Vec<(String, Ty)>>>,
    /// The type of each constructor.
    constructors: HashMap<String, String>,
    /// The type of the value of each constructor that takes one.
    values: HashMap<String, Ty>,
    /// The names of the conditions of each record type.
    proofs: HashMap<String, Vec<String>>,
    relations: HashMap<String, Relation>,
    /// The relations with a result: can it be missing?
    promises: HashMap<String, bool>,
}

/// The type of each expression. Every expression owns a token of its own, so its
/// position identifies it.
#[derive(Default)]
pub struct Types {
    exprs: HashMap<Span, Ty>,
}

impl Types {
    pub fn of(&self, e: &Expr) -> &Ty {
        &self.exprs[&e.span]
    }
}

pub fn check(program: &Program) -> Result<Types, Vec<Diag>> {
    let mut diags = Vec::new();
    let env = declare(program, &mut diags);
    // Without sound declarations, errors in clauses would mostly be noise.
    if !diags.is_empty() {
        return Err(diags);
    }
    let mut types = Types::default();
    for decl in &program.decls {
        check_decl(&env, decl, &mut types, &mut diags);
    }
    if diags.is_empty() { Ok(types) } else { Err(diags) }
}

/// Checks a query against a program that has already been accepted.
pub fn check_query(program: &Program, place: &str, query: &[Literal]) -> Result<Types, Vec<Diag>> {
    let env = declare(program, &mut Vec::new());
    let (mut types, mut diags) = (Types::default(), Vec::new());
    let mut c = Clauses::new(&env, place.into());
    query.iter().for_each(|l| c.literal(l));
    c.finish(&query.iter().collect::<Vec<_>>(), &mut types, &mut diags);
    if diags.is_empty() { Ok(types) } else { Err(diags) }
}

// --- Declarations ---

/// Reports the names that appear twice.
pub fn unique<'a>(names: impl IntoIterator<Item = &'a Name>, what: &str, diags: &mut Vec<Diag>) {
    let mut seen: HashMap<&str, Span> = HashMap::new();
    for n in names {
        if let Some(first) = seen.get(n.text.as_str()) {
            diags.push(
                Diag::new(n.span, format!("the {what} `{}` is already declared", n.text))
                    .help(format!("the first declaration is on line {}", first.line)),
            );
        } else {
            seen.insert(&n.text, n.span);
        }
    }
}

fn declare(program: &Program, diags: &mut Vec<Diag>) -> Env {
    let mut env = Env::default();
    let (mut types, mut constructors, mut relations, mut statements) =
        (vec![], vec![], vec![], vec![]);
    for decl in &program.decls {
        match decl {
            Decl::Symbol(name) => types.push(name),
            Decl::Type { name, def } => {
                types.push(name);
                match def {
                    TypeDef::Variants(variants) => {
                        constructors.extend(variants.iter().map(|v| &v.name));
                        for v in variants {
                            env.constructors.insert(v.name.text.clone(), name.text.clone());
                        }
                    }
                    TypeDef::Record(record) => members(&mut env, &name.text, record, diags),
                }
            }
            Decl::Input { name, params } => {
                relations.push(name);
                unique(params.iter().map(|p| &p.name), "parameter", diags);
            }
            Decl::Fact { header, .. } => {
                relations.push(&header.name);
                unique(header.params.iter().map(|p| &p.name), "parameter", diags);
            }
            Decl::Rule { header, cases } => {
                relations.push(&header.name);
                unique(header.params.iter().map(|p| &p.name), "parameter", diags);
                if let Some(record) = header.result.as_ref().and_then(|r| r.record.as_ref()) {
                    members(&mut env, &result_type(&header.name.text), record, diags);
                    let clash = |n: &Name, mut others: Vec<&Name>| {
                        others.retain(|o| o.text == n.text);
                        (!others.is_empty())
                            .then(|| format!("`{}` has two meanings in this rule", n.text))
                    };
                    let help = "a condition on the result can use the parameters and the fields: \
                                give them different names";
                    for f in &record.fields {
                        let clash = clash(&f.name, header.params.iter().map(|p| &p.name).collect());
                        diags.extend(clash.map(|m| Diag::new(f.name.span, m).help(help)));
                    }
                    let help = "`use` names a case and a condition in the same way";
                    for p in &record.proofs {
                        let clash = clash(&p.name, cases.iter().map(|c| &c.name).collect());
                        diags.extend(clash.map(|m| Diag::new(p.name.span, m).help(help)));
                    }
                }
                unique(cases.iter().map(|c| &c.name), "case", diags);
            }
            Decl::Action { name, .. } => relations.push(name),
            Decl::Promise { .. } => {}
            Decl::Given { name, vars, .. } | Decl::Law { name, vars, .. } => {
                statements.push(name);
                unique(vars, "variable", diags);
            }
        }
    }
    for t in &types {
        if t.text == "Int" || t.text == "Nat" {
            let message = format!("`{}` is a built-in type and cannot be redefined", t.text);
            diags.push(Diag::new(t.span, message));
        }
        env.types.insert(t.text.clone(), None);
    }
    // `type Amount = Nat` would not mean what it seems to say.
    for c in constructors.iter().filter(|c| c.text == "Int" || c.text == "Nat") {
        let message = format!("`{}` is a built-in type and cannot be a constructor", c.text);
        let help = "a type cannot be another name for an existing one; `type T = { value: Nat }` \
                    declares a new type that contains a number";
        diags.push(Diag::new(c.span, message).help(help));
    }
    // Both build values, and a message could not tell them apart.
    for c in constructors.iter().filter(|c| env.proofs.contains_key(&c.text)) {
        let message = format!("`{}` is a record and cannot be a constructor", c.text);
        diags.push(Diag::new(c.span, message).help("give the constructor another name"));
    }
    unique(types, "type", diags);
    unique(constructors, "constructor", diags);
    unique(relations, "relation", diags);
    unique(statements, "statement", diags);
    let mut promises = HashSet::new();
    for decl in &program.decls {
        if let Decl::Promise { rule, half, .. } = decl
            && !promises.insert(half.law(&rule.text))
        {
            let message = format!("the law `{}` is already declared", half.law(&rule.text));
            diags.push(Diag::new(rule.span, message));
        }
        if let Decl::Fact { header, .. } | Decl::Rule { header, .. } = decl
            && let Some(r) = &header.result
        {
            env.promises.insert(header.name.text.clone(), r.partial);
        }
    }

    // Every type name is known: signatures can be resolved.
    for decl in &program.decls {
        let mut resolve = |params: &[Param]| -> Vec<Ty> {
            params.iter().map(|p| resolve_type(&env, &p.ty, diags)).collect()
        };
        match decl {
            Decl::Type { name, def: TypeDef::Record(record) } => {
                let tys = resolve(&record.fields);
                let names = record.fields.iter().map(|f| f.name.text.clone());
                env.types.insert(name.text.clone(), Some(names.zip(tys).collect()));
            }
            Decl::Type { def: TypeDef::Variants(variants), .. } => {
                for v in variants {
                    if let Some(ty) = &v.value {
                        let ty = resolve_type(&env, ty, diags);
                        env.values.insert(v.name.text.clone(), ty);
                    }
                }
            }
            Decl::Input { name, params } => {
                let params = resolve(params);
                env.relations.insert(name.text.clone(), Relation { params, result: None });
            }
            Decl::Fact { header, .. } | Decl::Rule { header, .. } => {
                let params = resolve(&header.params);
                if let Some(record) = header.result.as_ref().and_then(|r| r.record.as_ref()) {
                    let tys = resolve(&record.fields);
                    let names = record.fields.iter().map(|f| f.name.text.clone());
                    let name = result_type(&header.name.text);
                    env.types.insert(name, Some(names.zip(tys).collect()));
                }
                let result = header.result.as_ref().map(|r| resolve_type(&env, &r.ty, diags));
                env.relations.insert(header.name.text.clone(), Relation { params, result });
            }
            _ => {}
        }
    }
    if diags.is_empty() {
        reject_infinite_records(program, &env, diags);
    }
    env
}

fn members(env: &mut Env, ty: &str, record: &Record, diags: &mut Vec<Diag>) {
    let names = record.fields.iter().map(|f| &f.name);
    unique(names.chain(record.proofs.iter().map(|p| &p.name)), "member", diags);
    let proofs = record.proofs.iter().map(|p| p.name.text.clone()).collect();
    env.proofs.insert(ty.into(), proofs);
    // It is known from now on, and its fields are read later.
    env.types.insert(ty.into(), None);
}

fn resolve_type(env: &Env, ty: &TypeExpr, diags: &mut Vec<Diag>) -> Ty {
    match ty {
        TypeExpr::List(t) => Ty::List(Box::new(resolve_type(env, t, diags))),
        TypeExpr::Named(n) if n.text == "Int" => Ty::Int,
        TypeExpr::Named(n) if n.text == "Nat" => Ty::Nat,
        TypeExpr::Named(n) => {
            if !env.types.contains_key(&n.text) {
                diags.push(
                    Diag::new(n.span, format!("the type `{}` is not declared", n.text)).help(
                        format!("write `symbol {}` for identifiers that come from outside", n.text),
                    ),
                );
            }
            Ty::Named(n.text.clone())
        }
    }
}

/// A record that contains itself other than through a list has no finite value.
fn reject_infinite_records(program: &Program, env: &Env, diags: &mut Vec<Diag>) {
    let mut finite: HashSet<&str> = HashSet::new();
    loop {
        let before = finite.len();
        for (name, fields) in &env.types {
            let known = |t: &Ty| match t {
                Ty::Named(n) => finite.contains(n.as_str()),
                _ => true,
            };
            // One constructor is enough. A type without any is a `symbol` or a record.
            let mut choices = env.constructors.iter().filter(|(_, ty)| *ty == name).peekable();
            let ok = fields.iter().flatten().all(|(_, t)| known(t))
                && (choices.peek().is_none()
                    || choices.any(|(c, _)| env.values.get(c).is_none_or(known)));
            if ok {
                finite.insert(name);
            }
        }
        if finite.len() == before {
            break;
        }
    }
    for decl in &program.decls {
        if let Decl::Type { name, .. } = decl
            && !finite.contains(name.text.as_str())
        {
            diags.push(
                Diag::new(name.span, format!("no value of type `{}` can be built", name.text))
                    .help("it always needs another value of a recursive type; use a list, which can be empty, or add a constructor without a value"),
            );
        }
    }
}

// --- Clauses ---

fn check_decl(env: &Env, decl: &Decl, types: &mut Types, diags: &mut Vec<Diag>) {
    match decl {
        Decl::Fact { header, cases } => {
            for case in cases {
                let mut c = Clauses::new(env, format!("fact {}", header.name.text));
                c.conclusion(header, case);
                if c.diags.is_empty() {
                    c.constant_fact(case);
                }
                c.finish(&[case], types, diags);
            }
        }
        Decl::Rule { header, cases } => {
            if let Some(record) = header.result.as_ref().and_then(|r| r.record.as_ref()) {
                let place = format!("rule {}", header.name.text);
                let params = header.params.iter().map(|p| &p.name);
                let params = params.zip(env.relations[&header.name.text].params.iter().cloned());
                let result = result_type(&header.name.text);
                conditions(env, &place, params.collect(), &result, record, types, diags);
            }
            for case in cases {
                let place = crate::core::place(&header.name.text, &case.name.text);
                let mut c = Clauses::new(env, place);
                case.clause.premises.iter().for_each(|l| c.literal(l));
                c.conclusion(header, &case.clause.conclusion);
                c.used_once();
                c.finish(&case.clause.literals(), types, diags);
            }
        }
        Decl::Given { name, vars, clause } => {
            let mut c = Clauses::new(env, format!("given {}", name.text));
            c.statement(vars, clause);
            c.finish(&clause.literals(), types, diags);
        }
        Decl::Law { name, vars, clause, .. } => {
            let mut c = Clauses::new(env, format!("law {}", name.text));
            c.statement(vars, clause);
            c.finish(&clause.literals(), types, diags);
        }
        Decl::Promise { rule, half, .. } => check_promise(env, rule, *half, diags),
        Decl::Type { name, def: TypeDef::Record(record) } => {
            let place = format!("type {}", name.text);
            conditions(env, &place, vec![], &name.text, record, types, diags);
        }
        // The cases of an action are checked as rules: see `action`.
        Decl::Symbol(_) | Decl::Type { .. } | Decl::Input { .. } | Decl::Action { .. } => {}
    }
}

/// The conditions of a record: each one uses these parameters, and the fields on its left.
fn conditions(
    env: &Env,
    place: &str,
    params: Vec<(&Name, Ty)>,
    ty: &str,
    record: &Record,
    types: &mut Types,
    diags: &mut Vec<Diag>,
) {
    let declared = env.types[ty].as_ref().expect("a record");
    let fields = record.fields.iter().map(|f| &f.name).zip(declared.iter().map(|f| &f.1));
    let fields: Vec<(&Name, &Ty)> = fields.collect();
    for p in &record.proofs {
        let known = params.iter().map(|(n, t)| (*n, t));
        let known: Vec<(&Name, &Ty)> = known.chain(fields[..p.left].iter().copied()).collect();
        let mut c = Clauses::new(env, place.into());
        c.closed = true;
        for (name, ty) in &known {
            let ty = erase(ty);
            c.vars.insert(name.text.clone(), Var { ty, span: name.span, uses: 0 });
        }
        c.condition(&p.condition);
        if c.diags.is_empty() {
            c.literal(&p.condition);
        }
        c.finish(&[&p.condition], types, diags);
    }
}

/// The rule must make the promise. The tactics are read later, by `script`.
fn check_promise(env: &Env, rule: &Name, half: Half, diags: &mut Vec<Diag>) {
    let (name, span) = (&rule.text, rule.span);
    let Some(partial) = env.promises.get(name) else {
        let message = format!("no rule `{name}` promises a result");
        diags.push(Diag::new(span, message).help("only a rule with a result type has this law"));
        return;
    };
    if *partial && half == Half::Defined {
        let message = format!("`{name}` does not promise that a result exists");
        diags.push(Diag::new(span, message).help("its result type ends with `?`"));
    }
}

struct Var {
    ty: Ty,
    span: Span,
    uses: usize,
}

/// Something that can only be decided once more types are known.
enum Pending {
    Field { record: Ty, field: Name, ty: Ty },
    Record { fields: Vec<(Name, Ty)>, ty: Ty, span: Span },
}

/// The checker for one clause: variables are local to it.
struct Clauses<'a> {
    env: &'a Env,
    place: String,
    vars: BTreeMap<String, Var>,
    /// In a `given` or a `law`, variables must be listed in the header.
    closed: bool,
    /// The last literal is the conclusion of a rule.
    defines: bool,
    solved: Vec<Option<Ty>>,
    pending: Vec<Pending>,
    exprs: Vec<(Span, Ty)>,
    /// The texts between quotes.
    symbols: Vec<(Span, String, Ty)>,
    diags: Vec<Diag>,
}

impl<'a> Clauses<'a> {
    fn new(env: &'a Env, place: String) -> Self {
        Clauses {
            env,
            place,
            vars: BTreeMap::new(),
            closed: false,
            defines: false,
            solved: vec![],
            pending: vec![],
            exprs: vec![],
            symbols: vec![],
            diags: vec![],
        }
    }

    fn error(&mut self, span: Span, message: impl fmt::Display) -> &mut Diag {
        self.diags.push(Diag::new(span, format!("{}: {message}", self.place)));
        self.diags.last_mut().unwrap()
    }

    fn error_help(&mut self, span: Span, message: impl fmt::Display, help: impl Into<String>) {
        self.error(span, message).help = Some(help.into());
    }

    fn undeclared(&mut self, name: &str, span: Span) {
        self.error_help(
            span,
            format!("the variable `{name}` is not declared"),
            "list it in the header, between the parentheses",
        );
    }

    fn fresh(&mut self) -> Ty {
        self.solved.push(None);
        Ty::Unknown(self.solved.len() - 1)
    }

    /// Replaces the solved parts of a type.
    fn resolve(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Unknown(i) => match &self.solved[*i] {
                Some(t) => self.resolve(t),
                None => ty.clone(),
            },
            Ty::List(t) => Ty::List(Box::new(self.resolve(t))),
            _ => ty.clone(),
        }
    }

    fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        match (self.resolve(a), self.resolve(b)) {
            (a, b) if a == b => true,
            (Ty::Unknown(i), t) | (t, Ty::Unknown(i)) => {
                if mentions(&t, i) {
                    return false;
                }
                self.solved[i] = Some(t);
                true
            }
            (Ty::List(a), Ty::List(b)) => self.unify(&a, &b),
            _ => false,
        }
    }

    fn expect(&mut self, span: Span, expected: &Ty, found: &Ty) {
        // A natural number is an integer here: `naturals` tells them apart.
        if !self.unify(&erase(expected), found) {
            let (e, f) = (self.resolve(expected), self.resolve(found));
            self.error(span, format!("expected a value of type {e}, found {f}"));
        }
    }

    // --- Literals ---

    fn statement(&mut self, vars: &[Name], clause: &Clause) {
        self.closed = true;
        for v in vars {
            let ty = self.fresh();
            self.vars.insert(v.text.clone(), Var { ty, span: v.span, uses: 0 });
        }
        clause.premises.iter().for_each(|l| self.literal(l));
        self.no_wildcard(&clause.conclusion, "in the conclusion");
        self.literal(&clause.conclusion);
        for v in vars {
            if self.vars[&v.text].uses == 0 {
                self.error(v.span, format!("the variable `{}` is never used", v.text));
            }
        }
    }

    fn literal(&mut self, literal: &Literal) {
        match literal {
            Literal::Atom(atom) => self.relation(atom),
            Literal::Not(atom) => {
                self.no_wildcard(literal, "under `not`");
                self.relation(atom);
            }
            Literal::Compare { op, op_span, left, right } => {
                let (l, r) = (self.expr(left), self.expr(right));
                if matches!(op, CmpOp::Eq | CmpOp::Ne) {
                    if !self.unify(&l, &r) {
                        let (l, r) = (self.resolve(&l), self.resolve(&r));
                        self.error(
                            *op_span,
                            format!("a value of type {l} cannot equal one of type {r}"),
                        );
                    }
                } else {
                    self.expect(left.span, &Ty::Int, &l);
                    self.expect(right.span, &Ty::Int, &r);
                }
            }
        }
    }

    /// A relation used as a condition: it must not have a result.
    fn relation(&mut self, atom: &Atom) {
        if self.call(atom).is_some() {
            let name = &atom.name.text;
            self.error_help(
                atom.name.span,
                format!("`{name}` gives a result, it is not a condition"),
                format!("compare its result: `{name}(...) = value`"),
            );
        }
    }

    /// Checks the arguments and returns the result type, if there is one.
    /// `None` is also returned for an unknown name, already reported.
    fn call(&mut self, atom: &Atom) -> Option<Ty> {
        let args: Vec<Ty> = atom.args.iter().map(|a| self.expr(a)).collect();
        let name = &atom.name.text;
        let Some(relation) = self.env.relations.get(name) else {
            self.error_help(
                atom.name.span,
                format!("`{name}` is not declared"),
                "declare it with `input`, `fact` or `rule`",
            );
            return None;
        };
        if args.len() != relation.params.len() {
            let n = relation.params.len();
            self.error(
                atom.name.span,
                format!(
                    "`{name}` takes {n} argument{}, found {}",
                    if n == 1 { "" } else { "s" },
                    args.len()
                ),
            );
        } else {
            for ((expected, found), arg) in relation.params.iter().zip(&args).zip(&atom.args) {
                self.expect(arg.span, expected, found);
            }
        }
        relation.result.as_ref().map(erase)
    }

    /// A condition of a record is one comparison, and only reads fields.
    fn condition(&mut self, literal: &Literal) {
        let Literal::Compare { left, right, .. } = literal else {
            return self.error_help(
                literal.span(),
                "a condition of a record cannot use a relation",
                "compare the fields: `valid: rebate <= price`",
            );
        };
        let plain = |k: &ExprKind| match k {
            ExprKind::Int(_) | ExprKind::Var(_) | ExprKind::Constructor(_, None) => true,
            ExprKind::List(items, None) => items.is_empty(),
            ExprKind::Binary(op, ..) => *op != BinOp::Concat,
            _ => false,
        };
        for side in [left, right] {
            if let Some(span) = find(side, &|k| !plain(k)) {
                self.error_help(
                    span,
                    "a condition of a record only uses its fields, numbers and constructors",
                    "give the value that it needs a field of its own",
                );
            }
            let known: Vec<String> = self.vars.keys().cloned().collect();
            let unknown = |k: &ExprKind| matches!(k, ExprKind::Var(n) if !known.contains(n));
            if let Some(span) = find(side, &unknown) {
                self.error_help(
                    span,
                    "this is not a field on the left of the condition",
                    "a condition comes after the fields that it uses",
                );
            }
        }
    }

    /// The conclusion of a case defines the relation of the header.
    fn conclusion(&mut self, header: &Header, literal: &Literal) {
        self.defines = header.result.is_some();
        let name = &header.name.text;
        let functional = header.result.is_some();
        let help = if functional {
            format!("the conclusion must be `{name}(...) = value`")
        } else {
            format!("the conclusion must be `{name}(...)`")
        };
        let defines = |a: &Atom| a.name.text == *name;
        let ok = match literal {
            Literal::Atom(a) => !functional && defines(a),
            Literal::Compare {
                op: CmpOp::Eq,
                left: Expr { kind: ExprKind::Call(a), .. },
                right,
                ..
            } => {
                if let Some(span) = wildcard(right) {
                    self.error(span, "the result cannot be `_`");
                }
                functional && defines(a)
            }
            _ => false,
        };
        if ok {
            self.literal(literal);
        } else {
            self.error_help(literal.span(), format!("this does not define `{name}`"), help);
        }
    }

    fn constant_fact(&mut self, literal: &Literal) {
        let bad = match literal {
            Literal::Atom(a) => a.args.iter().find_map(not_constant),
            Literal::Compare { left: Expr { kind: ExprKind::Call(a), .. }, right, .. } => {
                a.args.iter().chain([right]).find_map(not_constant)
            }
            _ => None,
        };
        if let Some(span) = bad {
            self.error_help(
                span,
                "a fact contains only plain values",
                "use a `rule` to compute something",
            );
        }
    }

    fn no_wildcard(&mut self, literal: &Literal, place: &str) {
        let found = match literal {
            Literal::Atom(a) | Literal::Not(a) => a.args.iter().find_map(wildcard),
            Literal::Compare { left, right, .. } => wildcard(left).or_else(|| wildcard(right)),
        };
        if let Some(span) = found {
            self.error_help(
                span,
                format!("`_` is ambiguous {place}: does it mean every value, or some value?"),
                "name the value, or define a rule that says what you mean",
            );
        }
    }

    // --- Expressions ---

    fn expr(&mut self, e: &Expr) -> Ty {
        let ty = self.infer(e);
        self.exprs.push((e.span, ty.clone()));
        ty
    }

    fn infer(&mut self, e: &Expr) -> Ty {
        match &e.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Wildcard => self.fresh(),
            ExprKind::Var(name) => {
                if let Some(v) = self.vars.get_mut(name) {
                    v.uses += 1;
                    return v.ty.clone();
                }
                if self.closed {
                    self.undeclared(name, e.span);
                }
                let ty = self.fresh();
                self.vars.insert(name.clone(), Var { ty: ty.clone(), span: e.span, uses: 1 });
                ty
            }
            ExprKind::Constructor(name, value) => {
                let env = self.env;
                let found = value.as_deref().map(|v| (v.span, self.expr(v)));
                let Some(ty) = env.constructors.get(name) else {
                    self.error(e.span, format!("the constructor `{name}` is not declared"));
                    return self.fresh();
                };
                match (env.values.get(name), found) {
                    (Some(expected), Some((span, found))) => self.expect(span, expected, &found),
                    (Some(expected), None) => self.error_help(
                        e.span,
                        format!("the constructor `{name}` needs a value of type {expected}"),
                        format!("write `{name}(...)`, or `{name}(_)` for any value"),
                    ),
                    (None, Some((span, _))) => self.error_help(
                        span,
                        format!("the constructor `{name}` takes no value"),
                        format!("write `{name}`"),
                    ),
                    (None, None) => {}
                }
                Ty::Named(ty.clone())
            }
            ExprKind::Symbol(text) => {
                let ty = self.fresh();
                self.symbols.push((e.span, text.clone(), ty.clone()));
                ty
            }
            ExprKind::List(items, rest) => {
                let item = self.fresh();
                for i in items {
                    let ty = self.expr(i);
                    self.expect(i.span, &item, &ty);
                }
                let list = Ty::List(Box::new(item));
                if let Some(r) = rest {
                    let ty = self.expr(r);
                    self.expect(r.span, &list, &ty);
                }
                list
            }
            ExprKind::Binary(op, left, right) => {
                let operand = match op {
                    BinOp::Concat => Ty::List(Box::new(self.fresh())),
                    _ => Ty::Int,
                };
                for side in [left, right] {
                    let ty = self.expr(side);
                    self.expect(side.span, &operand, &ty);
                }
                operand
            }
            ExprKind::Call(atom) => {
                let known = self.env.relations.contains_key(&atom.name.text);
                match self.call(atom) {
                    Some(ty) => ty,
                    None => {
                        if known {
                            let name = &atom.name.text;
                            self.error_help(
                                atom.name.span,
                                format!("`{name}` is a relation, it has no result"),
                                "use it as a separate condition",
                            );
                        }
                        self.fresh()
                    }
                }
            }
            ExprKind::Field(record, field) => {
                let record = self.expr(record);
                let ty = self.fresh();
                self.pending.push(Pending::Field { record, field: field.clone(), ty: ty.clone() });
                ty
            }
            ExprKind::Record(fields) => {
                unique(fields.iter().map(|f| &f.0), "field", &mut self.diags);
                let fields = fields.iter().map(|(n, e)| (n.clone(), self.expr(e))).collect();
                let ty = self.fresh();
                self.pending.push(Pending::Record { fields, ty: ty.clone(), span: e.span });
                ty
            }
        }
    }

    // --- End of the clause ---

    fn used_once(&mut self) {
        // After another error, a missing use is usually only a consequence.
        if !self.diags.is_empty() {
            return;
        }
        let once: Vec<_> = self
            .vars
            .iter()
            .filter(|(_, v)| v.uses == 1)
            .map(|(n, v)| (n.clone(), v.span))
            .collect();
        for (name, span) in once {
            self.error_help(
                span,
                format!("the variable `{name}` is used only once"),
                "write `_` if its value does not matter; otherwise check the spelling",
            );
        }
    }

    fn finish(mut self, literals: &[&Literal], types: &mut Types, out: &mut Vec<Diag>) {
        self.solve_pending();
        self.symbols();
        // After another error, a missing type is usually only a consequence.
        if self.diags.is_empty() {
            let unknown: Vec<_> = self
                .vars
                .iter()
                .filter(|(_, v)| has_unknown(&self.resolve(&v.ty)))
                .map(|(n, v)| (n.clone(), v.span))
                .collect();
            for (name, span) in unknown {
                self.error(span, format!("the type of `{name}` cannot be determined"));
            }
        }
        let exprs = std::mem::take(&mut self.exprs);
        for (span, ty) in exprs {
            let ty = self.resolve(&ty);
            if self.diags.is_empty() && has_unknown(&ty) {
                self.error(span, "the type of this value cannot be determined");
            }
            types.exprs.insert(span, ty);
        }
        if self.diags.is_empty() {
            let vars = self.vars.iter().map(|(n, v)| (n.clone(), self.resolve(&v.ty))).collect();
            self.diags =
                naturals::separate(self.env, &self.place, vars, literals, self.defines, types);
        }
        self.diags.sort_by_key(|d| (d.span.line, d.span.col));
        out.append(&mut self.diags);
    }

    /// A symbol is the value of a type declared with `symbol`, and of nothing else.
    fn symbols(&mut self) {
        for (span, text, ty) in std::mem::take(&mut self.symbols) {
            let ty = self.resolve(&ty);
            let symbol = |n: &String| {
                self.env.types.get(n).is_some_and(Option::is_none)
                    && !self.env.constructors.values().any(|t| t == n)
            };
            if matches!(&ty, Ty::Named(n) if symbol(n)) {
                continue;
            }
            // After another error, a missing type is usually only a consequence.
            if has_unknown(&ty) && !self.diags.is_empty() {
                continue;
            }
            let constructor = self.env.constructors.get(&text).map(|t| Ty::Named(t.clone()));
            let help = if constructor.as_ref() == Some(&ty) {
                Some(format!("write `{text}` without quotes"))
            } else {
                (is_bare_symbol(&text) && self.place == "query")
                    .then(|| format!("write `{text}?` for a variable"))
            };
            let message = match ty {
                Ty::Unknown(_) => format!("the type of the symbol `{text}` cannot be determined"),
                _ => format!("expected a value of type {ty}, found the symbol `{text}`"),
            };
            self.error(span, message).help = help;
        }
    }

    /// Settles field accesses and records until nothing more can be learned.
    fn solve_pending(&mut self) {
        loop {
            let before = self.pending.len();
            for p in std::mem::take(&mut self.pending) {
                let target = match &p {
                    Pending::Field { record, .. } => record,
                    Pending::Record { ty, .. } => ty,
                };
                match self.resolve(target) {
                    Ty::Unknown(_) => self.pending.push(p),
                    known => self.settle(p, &known),
                }
            }
            if self.pending.len() < before {
                continue;
            }
            // Stuck: a record can still be recognised by its fields, if only one
            // declared type has exactly these.
            let guess = self.pending.iter().enumerate().find_map(|(i, p)| match p {
                Pending::Record { fields, .. } => self.record_with(fields).map(|t| (i, t)),
                _ => None,
            });
            let Some((i, known)) = guess else { break };
            let p = self.pending.remove(i);
            if let Pending::Record { ty, .. } = &p {
                self.unify(ty, &known);
            }
            self.settle(p, &known);
        }
        if !self.diags.is_empty() {
            return;
        }
        for p in std::mem::take(&mut self.pending) {
            match p {
                Pending::Field { field, .. } => self.error(
                    field.span,
                    format!("cannot tell which record the field `{}` belongs to", field.text),
                ),
                Pending::Record { span, .. } => {
                    self.error(span, "these fields do not identify one declared record type")
                }
            };
        }
    }

    fn record_with(&self, fields: &[(Name, Ty)]) -> Option<Ty> {
        let mut found = self.env.types.iter().filter(|(_, def)| {
            def.as_ref().is_some_and(|d| {
                d.len() == fields.len()
                    && fields.iter().all(|(n, _)| d.iter().any(|(m, _)| *m == n.text))
            })
        });
        match (found.next(), found.next()) {
            (Some((name, _)), None) => Some(Ty::Named(name.clone())),
            _ => None,
        }
    }

    fn settle(&mut self, pending: Pending, known: &Ty) {
        let env = self.env;
        let declared = match known {
            Ty::Named(n) => env.types.get(n).and_then(|d| d.as_ref()),
            _ => None,
        };
        let field_type = |name: &str| declared?.iter().find(|(n, _)| n == name).map(|(_, t)| t);
        let is_proof = |name: &str| match known {
            Ty::Named(n) => env.proofs.get(n).is_some_and(|all| all.iter().any(|p| p == name)),
            _ => false,
        };
        match pending {
            Pending::Field { field, ty, .. } => match field_type(&field.text) {
                Some(t) => self.expect(field.span, t, &ty),
                None if is_proof(&field.text) => self.error_help(
                    field.span,
                    format!("`{}` is a proof of {known}, not a value", field.text),
                    "it does not exist when the program runs; a proof can `use` it",
                ),
                None => {
                    self.error(
                        field.span,
                        format!("the type {known} has no field `{}`", field.text),
                    );
                }
            },
            Pending::Record { fields, span, .. } => {
                let Some(declared) = declared else {
                    self.error(span, format!("expected a value of type {known}, found a record"));
                    return;
                };
                for (name, ty) in &fields {
                    match field_type(&name.text) {
                        Some(t) => self.expect(name.span, t, ty),
                        None if is_proof(&name.text) => self.error_help(
                            name.span,
                            format!("`{}` is a proof of {known}, not a value", name.text),
                            "give the fields only: the condition is checked",
                        ),
                        None => {
                            self.error(
                                name.span,
                                format!("the type {known} has no field `{}`", name.text),
                            );
                        }
                    }
                }
                for (name, _) in declared {
                    if !fields.iter().any(|(n, _)| n.text == *name) {
                        self.error(span, format!("the field `{name}` of {known} is missing"));
                    }
                }
            }
        }
    }
}

/// The same type, where natural numbers are only integers.
fn erase(ty: &Ty) -> Ty {
    match ty {
        Ty::Nat => Ty::Int,
        Ty::List(t) => Ty::List(Box::new(erase(t))),
        _ => ty.clone(),
    }
}

fn mentions(ty: &Ty, i: usize) -> bool {
    match ty {
        Ty::Unknown(j) => i == *j,
        Ty::List(t) => mentions(t, i),
        _ => false,
    }
}

fn has_unknown(ty: &Ty) -> bool {
    match ty {
        Ty::Unknown(_) => true,
        Ty::List(t) => has_unknown(t),
        _ => false,
    }
}

/// The position of the first sub-expression that satisfies `test`.
fn find(e: &Expr, test: &dyn Fn(&ExprKind) -> bool) -> Option<Span> {
    if test(&e.kind) {
        return Some(e.span);
    }
    match &e.kind {
        ExprKind::Record(fields) => fields.iter().find_map(|(_, e)| find(e, test)),
        ExprKind::Field(e, _) => find(e, test),
        ExprKind::Constructor(_, value) => value.as_deref().and_then(|e| find(e, test)),
        ExprKind::List(items, rest) => {
            items.iter().chain(rest.as_deref()).find_map(|e| find(e, test))
        }
        ExprKind::Binary(_, l, r) => find(l, test).or_else(|| find(r, test)),
        ExprKind::Call(a) => a.args.iter().find_map(|e| find(e, test)),
        _ => None,
    }
}

pub fn wildcard(e: &Expr) -> Option<Span> {
    find(e, &|k| matches!(k, ExprKind::Wildcard))
}

pub fn not_constant(e: &Expr) -> Option<Span> {
    find(e, &|k| {
        !matches!(
            k,
            ExprKind::Int(_)
                | ExprKind::Symbol(_)
                | ExprKind::Constructor(..)
                | ExprKind::Record(_)
                | ExprKind::List(_, None)
        )
    })
}
