//! The core language: relations defined by clauses, without any notation.
//!
//! The parser and `lower` produce it; the static checks, the kernel, the
//! evaluator and the Prolog emitter all read it. `f(x) = y` is the atom
//! `f(x, y)` here.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ast::{Half, LawProof};
use crate::diag::Span;
use crate::lexer::is_bare_symbol;

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Ty {
    Int,
    /// The integers from 0. A value of this type is also an `Int`.
    Nat,
    Named(String),
    List(Box<Ty>),
    /// Only used while types are being inferred.
    Unknown(usize),
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Int => write!(f, "Int"),
            Ty::Nat => write!(f, "Nat"),
            Ty::Named(n) => write!(f, "{n}"),
            Ty::List(t) => write!(f, "[{t}]"),
            Ty::Unknown(_) => write!(f, "?"),
        }
    }
}

impl Ty {
    pub fn is_integer(&self) -> bool {
        matches!(self, Ty::Int | Ty::Nat)
    }

    /// Is each value of this type a value of the other one? They have the same shape.
    pub fn is_included(&self, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Nat, Ty::Int) => true,
            (Ty::List(a), Ty::List(b)) => a.is_included(b),
            _ => self == other,
        }
    }

    /// The type without its conditions: how a value is built. This is all that the kernel knows.
    pub fn shape(&self) -> Ty {
        match self {
            Ty::Nat => Ty::Int,
            Ty::List(t) => Ty::List(Box::new(t.shape())),
            _ => self.clone(),
        }
    }
}

/// The name of the relation that holds for the values of this type. The program cannot write it.
pub fn type_name(ty: &Ty) -> String {
    format!(": {ty}")
}

/// The name of the type of a result that is a record written in the header of this rule. The
/// program cannot write it.
pub fn result_type(rule: &str) -> String {
    format!("{rule}.result")
}

/// Constructor names of lists. They start with a lowercase letter, so they
/// cannot clash with a constructor of the program.
pub const NIL: &str = "nil";
pub const CONS: &str = "cons";

/// Names one case in a message. The cases of an action are relations of their own.
pub fn place(pred: &str, case: &str) -> String {
    match pred.split_once('.') {
        Some((action, _)) => format!("action {action}, case {case}"),
        None => format!("rule {pred}, case {case}"),
    }
}

/// A symbol always has its quotes in a term, so it is never a constructor. They are shown
/// only when a query needs them.
pub fn show_symbol(name: &str) -> &str {
    let inside = name.strip_prefix('"').and_then(|n| n.strip_suffix('"'));
    inside.filter(|n| is_bare_symbol(n)).unwrap_or(name)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Term {
    Var(usize),
    Int(i128),
    /// A constructor, a record (named after its type) or a list cell.
    Con(String, Vec<Term>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Term(Term),
    Bin(Arith, Box<Expr>, Box<Expr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Cmp {
    pub fn negated(self) -> Cmp {
        match self {
            Cmp::Eq => Cmp::Ne,
            Cmp::Ne => Cmp::Eq,
            Cmp::Lt => Cmp::Ge,
            Cmp::Ge => Cmp::Lt,
            Cmp::Gt => Cmp::Le,
            Cmp::Le => Cmp::Gt,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Lit {
    Atom(String, Vec<Term>),
    Not(String, Vec<Term>),
    /// Equality of two values that are not integers.
    Eq(Term, Term),
    Ne(Term, Term),
    /// Comparison of integers.
    Cmp(Cmp, Expr, Expr),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Var {
    /// Empty for a variable introduced by the compiler.
    pub name: String,
    pub ty: Ty,
}

/// `body -> pred(head)`. Variables are indices into `vars`.
#[derive(Debug, Clone, PartialEq)]
pub struct Clause {
    pub name: String,
    pub span: Span,
    pub vars: Vec<Var>,
    /// What the types of the variables say about them. They come before the body.
    pub types: Vec<Lit>,
    /// The last conditions of `types` say that the result has its type: the name of each one,
    /// for messages. The other conditions must imply them.
    pub kept: Vec<String>,
    pub head: Vec<Term>,
    pub body: Vec<Lit>,
}

impl Clause {
    /// The conditions, with those that come from the types.
    pub fn conditions(&self) -> Vec<Lit> {
        self.types.iter().chain(&self.body).cloned().collect()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Input,
    Fact,
    Rule,
    /// One case of an `action`, with what it is given, then the values in its effects.
    Action {
        inputs: usize,
    },
    /// List concatenation, one relation for each type of element.
    Append,
    /// The values of a type that carries a condition: see [`Program::condition`].
    Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Promise {
    /// A plain relation.
    None,
    /// `B?`: the last argument is determined by the others.
    AtMostOne,
    /// `B`: and it always exists.
    ExactlyOne,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Pred {
    pub kind: Kind,
    pub span: Span,
    /// Names and types of the arguments; the result, if any, comes last.
    pub params: Vec<Var>,
    pub promise: Promise,
    /// What the header says about the result. Variables are the parameters, then the fields of
    /// the result.
    pub conditions: Vec<Condition>,
    pub clauses: Vec<Clause>,
}

impl Pred {
    /// Number of arguments, without the result.
    pub fn inputs(&self) -> usize {
        if let Kind::Action { inputs } = self.kind {
            return inputs;
        }
        self.params.len() - usize::from(self.promise != Promise::None)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeDef {
    Symbol,
    /// Each constructor, with the type of its value if it has one.
    Enum(Vec<(String, Option<Ty>)>),
    Record(Record),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Record {
    pub span: Span,
    pub fields: Vec<(String, Ty)>,
    /// What every value satisfies. Variables are the fields.
    pub conditions: Vec<Condition>,
}

/// `valid: rebate <= price`.
#[derive(Debug, Clone, PartialEq)]
pub struct Condition {
    pub name: String,
    pub lit: Lit,
}

/// For all `vars`, if `hyps` hold then there are `ex` such that `goals` hold.
/// The variables of `ex` are numbered after those of `vars`.
#[derive(Debug, Clone, PartialEq)]
pub struct Statement {
    pub vars: Vec<Var>,
    /// What the types of `vars` say about them: these are hypotheses.
    pub types: Vec<Lit>,
    pub hyps: Vec<Lit>,
    pub ex: Vec<Var>,
    pub goals: Vec<Lit>,
    /// What the types of `ex` say about them: these are goals.
    pub ex_types: Vec<Lit>,
}

impl Statement {
    /// Adds what the types say.
    pub fn new(
        program: &Program,
        vars: Vec<Var>,
        hyps: Vec<Lit>,
        ex: Vec<Var>,
        goals: Vec<Lit>,
    ) -> Statement {
        let types = program.conditions(&vars, 0);
        let ex_types = program.conditions(&ex, vars.len());
        Statement { vars, types, hyps, ex, goals, ex_types }
    }

    /// The hypotheses, after those that come from the types.
    pub fn all_hyps(&self) -> Vec<Lit> {
        self.types.iter().chain(&self.hyps).cloned().collect()
    }

    /// The goals, before those that come from the types.
    pub fn all_goals(&self) -> Vec<Lit> {
        self.goals.iter().chain(&self.ex_types).cloned().collect()
    }
}

/// Two results for the same arguments are equal.
pub fn uniqueness(program: &Program, name: &str) -> Statement {
    let pred = &program.preds[name];
    let n = pred.inputs();
    let result = &pred.params[n];
    let mut vars = pred.params[..n].to_vec();
    vars.push(Var { name: String::new(), ty: result.ty.clone() });
    vars.push(vars[n].clone());
    let atom = |r: usize| Lit::Atom(name.into(), (0..n).chain([r]).map(Term::Var).collect());
    let equal = Lit::equal(&result.ty, Term::Var(n), Term::Var(n + 1));
    Statement::new(program, vars, vec![atom(n), atom(n + 1)], vec![], vec![equal])
}

/// There is a result for all arguments.
pub fn totality(program: &Program, name: &str) -> Statement {
    let pred = &program.preds[name];
    let n = pred.inputs();
    let goal = Lit::Atom(name.into(), (0..=n).map(Term::Var).collect());
    let (vars, ex) = (pred.params[..n].to_vec(), vec![pred.params[n].clone()]);
    Statement::new(program, vars, vec![], ex, vec![goal])
}

/// The variables of a header that the statement does not mention.
pub const UNUSED: usize = 1 << 39;

#[derive(Debug, Clone, PartialEq)]
pub struct Law {
    pub name: String,
    pub span: Span,
    pub statement: Statement,
    /// The value of each variable of the header. A field access replaces a record
    /// by its fields; those that are not used have a number above `UNUSED`.
    pub header: Vec<(String, Term)>,
    pub proof: LawProof,
    /// `law total is unique` is about the rule `total`.
    pub promise: Option<(String, Half)>,
}

impl Law {
    /// How a message names it.
    pub fn title(&self) -> String {
        match self.promise {
            Some(_) => format!("the law `{}`", self.name),
            None => format!("the law {}", self.name),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct Program {
    pub types: BTreeMap<String, TypeDef>,
    pub preds: BTreeMap<String, Pred>,
    pub givens: Vec<Law>,
    pub laws: Vec<Law>,
}

impl Program {
    /// The constructors of a type with the types of their arguments, or `None`
    /// when its values cannot be listed by cases (`Int` and symbols).
    pub fn constructors(&self, ty: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match ty {
            Ty::Int | Ty::Nat | Ty::Unknown(_) => None,
            Ty::List(t) => {
                Some(vec![(NIL.into(), vec![]), (CONS.into(), vec![(**t).clone(), ty.clone()])])
            }
            Ty::Named(n) => match self.types.get(n)? {
                TypeDef::Symbol => None,
                TypeDef::Enum(cs) => Some(
                    cs.iter().map(|(c, ty)| (c.clone(), ty.iter().cloned().collect())).collect(),
                ),
                TypeDef::Record(Record { fields, .. }) => {
                    Some(vec![(n.clone(), fields.iter().map(|f| f.1.clone()).collect())])
                }
            },
        }
    }

    /// The type that has this constructor, and the type of its value if it takes one.
    pub fn choice(&self, constructor: &str) -> Option<(&String, Option<&Ty>)> {
        self.types.iter().find_map(|(name, def)| match def {
            TypeDef::Enum(cs) => {
                cs.iter().find(|(c, _)| c == constructor).map(|(_, ty)| (name, ty.as_ref()))
            }
            _ => None,
        })
    }

    /// What each value built with this constructor satisfies. Variables are its arguments.
    pub fn conditions_on(&self, constructor: &str) -> &[Condition] {
        match self.types.get(constructor) {
            Some(TypeDef::Record(r)) => &r.conditions,
            _ => &[],
        }
    }

    /// The first condition of a record that these values do not satisfy.
    pub fn broken(&self, constructor: &str, args: &[Term]) -> Option<&Condition> {
        let value = |v: usize| args[v].clone();
        let fails = |c: &&Condition| c.lit.map(&value).is_true() != Some(true);
        self.conditions_on(constructor).iter().find(fails)
    }

    /// What is known about the result of this rule, when it is a record written in its header.
    /// Variables are the parameters, then the fields.
    pub fn result_conditions(&self, rule: &str) -> Vec<Condition> {
        let pred = &self.preds[rule];
        let n = pred.inputs();
        let own = self
            .conditions_on(&result_type(rule))
            .iter()
            .map(|c| Condition { name: c.name.clone(), lit: c.lit.map(&|v| Term::Var(n + v)) });
        pred.conditions.iter().cloned().chain(own).collect()
    }

    /// Does some value of the same shape not have this type?
    pub fn is_conditional(&self, ty: &Ty) -> bool {
        let mut seen = BTreeSet::new();
        let mut todo = vec![ty.clone()];
        while let Some(ty) = todo.pop() {
            if ty == Ty::Nat || matches!(&ty, Ty::Named(n) if !self.conditions_on(n).is_empty()) {
                return true;
            }
            if seen.insert(ty.clone()) {
                let parts = self.constructors(&ty).unwrap_or_default();
                todo.extend(parts.into_iter().flat_map(|c| c.1));
            }
        }
        false
    }

    /// What says that a value of this shape has this type. `None` if they all have it.
    pub fn condition(&self, ty: &Ty, t: Term) -> Option<Lit> {
        match ty {
            Ty::Nat => Some(Lit::Cmp(Cmp::Ge, Expr::Term(t), Expr::int(0))),
            _ if self.is_conditional(ty) => Some(Lit::Atom(type_name(ty), vec![t])),
            _ => None,
        }
    }

    /// What the types of these variables say about them. The first one has the number `first`.
    pub fn conditions(&self, vars: &[Var], first: usize) -> Vec<Lit> {
        let condition = |(i, v): (usize, &Var)| self.condition(&v.ty, Term::Var(first + i));
        vars.iter().enumerate().filter_map(condition).collect()
    }

    /// The conditions, without the types that a call already checks: a relation only holds for
    /// values of the types of its header. This does not change the meaning of a clause. It is
    /// the theorem `conditions_left_out` in `formal/Typing.v`.
    pub fn without_checked_types(&self, conditions: &[Lit]) -> Vec<Lit> {
        let checked = |name: &str, t: &Term| {
            conditions.iter().any(|l| match l {
                // `++` is the same code for all types: it checks nothing.
                Lit::Atom(p, args) if !self.is_type(p) && self.preds[p].kind != Kind::Append => {
                    let mut params = self.preds[p].params.iter().zip(args);
                    params.any(|(v, a)| a == t && type_name(&v.ty) == name)
                }
                _ => false,
            })
        };
        let needed = |l: &&Lit| match l {
            Lit::Atom(p, args) if self.is_type(p) => !checked(p, &args[0]),
            _ => true,
        };
        conditions.iter().filter(needed).cloned().collect()
    }

    /// Is this relation one of those that [`Program::condition`] uses?
    pub fn is_type(&self, pred: &str) -> bool {
        self.preds.get(pred).is_some_and(|p| p.kind == Kind::Type)
    }

    /// Is it useless to show that this condition of a type holds? No type is wider than a
    /// record: only a number, or a list of them, can be used with two types. For a value that
    /// is known, its parts have their own conditions.
    pub fn goes_without_saying(&self, l: &Lit) -> bool {
        let Lit::Atom(p, args) = l else { return false };
        self.is_type(p)
            && (type_name(&self.preds[p].params[0].ty) == *p || matches!(args[0], Term::Con(..)))
    }

    /// Adds the relation of this type, and of the types inside: one case for each
    /// constructor, where each part has its own type.
    pub fn add_type(&mut self, ty: &Ty) {
        let name = type_name(ty);
        if ty.is_integer() || self.preds.contains_key(&name) || !self.is_conditional(ty) {
            return;
        }
        let span = Span { line: 1, col: 1, len: 1 };
        let var = |ty: &Ty| Var { name: String::new(), ty: ty.shape() };
        let constructors = self.constructors(ty).expect("a symbol has no condition");
        let case = |(c, parts): &(String, Vec<Ty>)| Clause {
            name: c.clone(),
            span,
            vars: parts.iter().map(var).collect(),
            types: vec![],
            kept: vec![],
            head: vec![Term::Con(c.clone(), (0..parts.len()).map(Term::Var).collect())],
            body: (parts.iter().enumerate())
                .filter_map(|(i, ty)| self.condition(ty, Term::Var(i)))
                .chain(self.conditions_on(c).iter().map(|c| c.lit.clone()))
                .collect(),
        };
        let pred = Pred {
            kind: Kind::Type,
            span,
            params: vec![var(ty)],
            promise: Promise::None,
            conditions: vec![],
            clauses: constructors.iter().map(case).collect(),
        };
        self.preds.insert(name, pred);
        constructors.iter().flat_map(|c| &c.1).for_each(|ty| self.add_type(ty));
    }

    /// Adds the relations of all the types in use.
    pub fn add_types(&mut self) {
        let mut used: Vec<Ty> = Vec::new();
        for p in self.preds.values() {
            used.extend(p.params.iter().map(|v| v.ty.clone()));
            used.extend(p.clauses.iter().flat_map(|c| &c.vars).map(|v| v.ty.clone()));
        }
        for law in self.givens.iter().chain(&self.laws) {
            let s = &law.statement;
            used.extend(s.vars.iter().chain(&s.ex).map(|v| v.ty.clone()));
        }
        used.iter().for_each(|ty| self.add_type(ty));
    }

    /// Is there an order on this type, in which every value has finitely many
    /// smaller ones below it? For data, the smaller values are those inside.
    pub fn is_inductive(&self, ty: &Ty) -> bool {
        if *ty == Ty::Nat {
            return true;
        }
        let parts = |t: &Ty| -> Vec<Ty> {
            self.constructors(t).unwrap_or_default().into_iter().flat_map(|c| c.1).collect()
        };
        let mut seen = BTreeSet::new();
        let mut todo = parts(ty);
        while let Some(t) = todo.pop() {
            if t == *ty {
                return true;
            }
            if seen.insert(t.clone()) {
                todo.extend(parts(&t));
            }
        }
        false
    }

    /// Writes a term in the syntax of the language.
    pub fn show(&self, t: &Term, name: &dyn Fn(usize) -> String) -> String {
        match t {
            Term::Var(v) => name(*v),
            Term::Int(n) => n.to_string(),
            Term::Con(c, _) if c == NIL => "[]".into(),
            Term::Con(c, args) if c == CONS => {
                let mut out = format!("[{}", self.show(&args[0], name));
                let mut rest = &args[1];
                loop {
                    match rest {
                        Term::Con(c, args) if c == CONS => {
                            out += &format!(", {}", self.show(&args[0], name));
                            rest = &args[1];
                        }
                        Term::Con(c, _) if c == NIL => return out + "]",
                        other => return format!("{out}, ..{}]", self.show(other, name)),
                    }
                }
            }
            Term::Con(c, args) => match self.types.get(c) {
                Some(TypeDef::Record(Record { fields, .. })) if fields.len() == args.len() => {
                    let fields: Vec<_> = fields
                        .iter()
                        .zip(args)
                        .map(|((f, _), a)| format!("{f}: {}", self.show(a, name)))
                        .collect();
                    format!("{{ {} }}", fields.join(", "))
                }
                _ => match args.as_slice() {
                    [value] => format!("{c}({})", self.show(value, name)),
                    _ => show_symbol(c).into(),
                },
            },
        }
    }

    /// Writes a call, without its result.
    pub fn show_call(&self, p: &str, inputs: &[Term], name: &dyn Fn(usize) -> String) -> String {
        let shown: Vec<String> = inputs.iter().map(|a| self.show(a, name)).collect();
        match (p.starts_with("++"), &shown[..]) {
            (true, [a, b]) => format!("{a} ++ {b}"),
            (_, inputs) => format!("{p}({})", inputs.join(", ")),
        }
    }

    /// Writes a condition in the syntax of the language.
    pub fn show_lit(&self, l: &Lit, name: &dyn Fn(usize) -> String) -> String {
        let atom = |p: &str, args: &[Term]| {
            if let (Some(ty), [t]) = (p.strip_prefix(": "), args) {
                return format!("{}: {ty}", self.show(t, name));
            }
            let n = self.preds.get(p).map_or(args.len(), Pred::inputs);
            let call = self.show_call(p, &args[..n], name);
            match args.get(n) {
                Some(result) => format!("{call} = {}", self.show(result, name)),
                None => call,
            }
        };
        match l {
            Lit::Atom(p, args) => atom(p, args),
            Lit::Not(p, args) => format!("not {}", atom(p, args)),
            Lit::Eq(a, b) => format!("{} = {}", self.show(a, name), self.show(b, name)),
            Lit::Ne(a, b) => format!("{} != {}", self.show(a, name), self.show(b, name)),
            Lit::Cmp(op, a, b) => {
                let op = match op {
                    Cmp::Eq => "=",
                    Cmp::Ne => "!=",
                    Cmp::Lt => "<",
                    Cmp::Le => "<=",
                    Cmp::Gt => ">",
                    Cmp::Ge => ">=",
                };
                format!(
                    "{} {op} {}",
                    self.show_expr(a, false, name),
                    self.show_expr(b, false, name)
                )
            }
        }
    }

    pub fn show_expr(&self, e: &Expr, inner: bool, name: &dyn Fn(usize) -> String) -> String {
        match e {
            Expr::Term(t) => self.show(t, name),
            Expr::Bin(op, a, b) => {
                let s = match op {
                    Arith::Add => "+",
                    Arith::Sub => "-",
                    Arith::Mul => "*",
                };
                let (a, b) = (self.show_expr(a, true, name), self.show_expr(b, true, name));
                if inner { format!("({a} {s} {b})") } else { format!("{a} {s} {b}") }
            }
        }
    }
}

// --- Traversal ---

impl Term {
    pub fn map(&self, f: &dyn Fn(usize) -> Term) -> Term {
        match self {
            Term::Var(v) => f(*v),
            Term::Int(_) => self.clone(),
            Term::Con(c, args) => Term::Con(c.clone(), args.iter().map(|a| a.map(f)).collect()),
        }
    }

    pub fn vars(&self, out: &mut BTreeSet<usize>) {
        match self {
            Term::Var(v) => {
                out.insert(*v);
            }
            Term::Int(_) => {}
            Term::Con(_, args) => args.iter().for_each(|a| a.vars(out)),
        }
    }

    /// Is `self` strictly inside `other`?
    pub fn strictly_inside(&self, other: &Term) -> bool {
        match other {
            Term::Con(_, args) => args.iter().any(|a| a == self || self.strictly_inside(a)),
            _ => false,
        }
    }
}

impl Expr {
    pub fn var(v: usize) -> Expr {
        Expr::Term(Term::Var(v))
    }

    pub fn int(n: i128) -> Expr {
        Expr::Term(Term::Int(n))
    }

    pub fn map(&self, f: &dyn Fn(usize) -> Term) -> Expr {
        match self {
            Expr::Term(t) => Expr::Term(t.map(f)),
            Expr::Bin(op, a, b) => Expr::Bin(*op, Box::new(a.map(f)), Box::new(b.map(f))),
        }
    }

    /// The value, when it has no variable. `None` if it is too large.
    fn value(&self) -> Option<i128> {
        match self {
            Expr::Term(Term::Int(n)) => Some(*n),
            Expr::Term(_) => None,
            Expr::Bin(op, a, b) => {
                let (a, b) = (a.value()?, b.value()?);
                match op {
                    Arith::Add => a.checked_add(b),
                    Arith::Sub => a.checked_sub(b),
                    Arith::Mul => a.checked_mul(b),
                }
            }
        }
    }

    pub fn vars(&self, out: &mut BTreeSet<usize>) {
        match self {
            Expr::Term(t) => t.vars(out),
            Expr::Bin(_, a, b) => {
                a.vars(out);
                b.vars(out);
            }
        }
    }
}

impl Lit {
    /// The equality that suits the type of the operands.
    pub fn equal(ty: &Ty, a: Term, b: Term) -> Lit {
        match ty {
            Ty::Int | Ty::Nat => Lit::Cmp(Cmp::Eq, Expr::Term(a), Expr::Term(b)),
            _ => Lit::Eq(a, b),
        }
    }

    /// Does this comparison hold? `None` if it has variables, calls a relation, or if a number
    /// is too large.
    pub fn is_true(&self) -> Option<bool> {
        let plain = self.var_set().is_empty();
        match self {
            Lit::Eq(a, b) => plain.then(|| a == b),
            Lit::Ne(a, b) => plain.then(|| a != b),
            Lit::Cmp(op, a, b) => {
                let (a, b) = (a.value()?, b.value()?);
                Some(match op {
                    Cmp::Eq => a == b,
                    Cmp::Ne => a != b,
                    Cmp::Lt => a < b,
                    Cmp::Le => a <= b,
                    Cmp::Gt => a > b,
                    Cmp::Ge => a >= b,
                })
            }
            _ => None,
        }
    }

    pub fn negated(&self) -> Lit {
        match self.clone() {
            Lit::Atom(p, a) => Lit::Not(p, a),
            Lit::Not(p, a) => Lit::Atom(p, a),
            Lit::Eq(a, b) => Lit::Ne(a, b),
            Lit::Ne(a, b) => Lit::Eq(a, b),
            Lit::Cmp(op, a, b) => Lit::Cmp(op.negated(), a, b),
        }
    }

    pub fn map(&self, f: &dyn Fn(usize) -> Term) -> Lit {
        let all = |ts: &[Term]| ts.iter().map(|t| t.map(f)).collect();
        match self {
            Lit::Atom(p, a) => Lit::Atom(p.clone(), all(a)),
            Lit::Not(p, a) => Lit::Not(p.clone(), all(a)),
            Lit::Eq(a, b) => Lit::Eq(a.map(f), b.map(f)),
            Lit::Ne(a, b) => Lit::Ne(a.map(f), b.map(f)),
            Lit::Cmp(op, a, b) => Lit::Cmp(*op, a.map(f), b.map(f)),
        }
    }

    pub fn vars(&self, out: &mut BTreeSet<usize>) {
        match self {
            Lit::Atom(_, a) | Lit::Not(_, a) => a.iter().for_each(|t| t.vars(out)),
            Lit::Eq(a, b) | Lit::Ne(a, b) => {
                a.vars(out);
                b.vars(out);
            }
            Lit::Cmp(_, a, b) => {
                a.vars(out);
                b.vars(out);
            }
        }
    }

    pub fn var_set(&self) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        self.vars(&mut out);
        out
    }
}
