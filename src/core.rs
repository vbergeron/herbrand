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
}

/// `v >= 0`, written in the only way the kernel recognises.
pub fn natural(v: usize) -> Lit {
    Lit::Cmp(Cmp::Ge, Expr::var(v), Expr::int(0))
}

/// What the types of these variables say about them.
pub fn naturals(vars: &[Var]) -> impl Iterator<Item = Lit> {
    vars.iter().enumerate().filter(|(_, v)| v.ty == Ty::Nat).map(|(i, _)| natural(i))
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
    pub head: Vec<Term>,
    pub body: Vec<Lit>,
}

impl Clause {
    /// The conditions, with those that come from the types.
    pub fn conditions(&self) -> Vec<Lit> {
        naturals(&self.vars).chain(self.body.iter().cloned()).collect()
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
    Enum(Vec<String>),
    Record(Vec<(String, Ty)>),
}

/// For all `vars`, if `hyps` hold then there are `ex` such that `goals` hold.
/// The variables of `ex` are numbered after those of `vars`.
#[derive(Debug, Clone, PartialEq)]
pub struct Statement {
    pub vars: Vec<Var>,
    pub hyps: Vec<Lit>,
    pub ex: Vec<Var>,
    pub goals: Vec<Lit>,
}

impl Statement {
    /// The hypotheses, with those that come from the types.
    pub fn all_hyps(&self) -> Vec<Lit> {
        naturals(&self.vars).chain(self.hyps.iter().cloned()).collect()
    }

    /// The goals, with those that come from the types.
    pub fn all_goals(&self) -> Vec<Lit> {
        let n = self.vars.len();
        let types = naturals(&self.ex).map(|l| l.map(&|v| Term::Var(n + v)));
        types.chain(self.goals.iter().cloned()).collect()
    }
}

/// Two results for the same arguments are equal.
pub fn uniqueness(name: &str, pred: &Pred) -> Statement {
    let n = pred.inputs();
    let result = &pred.params[n];
    let mut vars = pred.params[..n].to_vec();
    vars.push(Var { name: String::new(), ty: result.ty.clone() });
    vars.push(vars[n].clone());
    let atom = |r: usize| Lit::Atom(name.into(), (0..n).chain([r]).map(Term::Var).collect());
    Statement {
        vars,
        hyps: vec![atom(n), atom(n + 1)],
        ex: vec![],
        goals: vec![Lit::equal(&result.ty, Term::Var(n), Term::Var(n + 1))],
    }
}

/// There is a result for all arguments.
pub fn totality(name: &str, pred: &Pred) -> Statement {
    let n = pred.inputs();
    Statement {
        vars: pred.params[..n].to_vec(),
        hyps: vec![],
        ex: vec![pred.params[n].clone()],
        goals: vec![Lit::Atom(name.into(), (0..=n).map(Term::Var).collect())],
    }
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
                TypeDef::Enum(cs) => Some(cs.iter().map(|c| (c.clone(), vec![])).collect()),
                TypeDef::Record(fields) => {
                    Some(vec![(n.clone(), fields.iter().map(|f| f.1.clone()).collect())])
                }
            },
        }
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
                Some(TypeDef::Record(fields)) if fields.len() == args.len() => {
                    let fields: Vec<_> = fields
                        .iter()
                        .zip(args)
                        .map(|((f, _), a)| format!("{f}: {}", self.show(a, name)))
                        .collect();
                    format!("{{ {} }}", fields.join(", "))
                }
                _ => show_symbol(c).into(),
            },
        }
    }

    /// Writes a condition in the syntax of the language.
    pub fn show_lit(&self, l: &Lit, name: &dyn Fn(usize) -> String) -> String {
        let atom = |p: &str, args: &[Term]| {
            let n = self.preds.get(p).map_or(args.len(), Pred::inputs);
            let shown: Vec<String> = args.iter().map(|a| self.show(a, name)).collect();
            let call = match (p.starts_with("++"), &shown[..n]) {
                (true, [a, b]) => format!("{a} ++ {b}"),
                (_, inputs) => format!("{p}({})", inputs.join(", ")),
            };
            match shown.get(n) {
                Some(result) => format!("{call} = {result}"),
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
