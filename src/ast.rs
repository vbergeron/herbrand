//! The syntax tree produced by the parser.

use crate::diag::Span;

#[derive(Debug, Clone, PartialEq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    pub decls: Vec<Decl>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Decl {
    Symbol(Name),
    Type {
        name: Name,
        def: TypeDef,
    },
    Input {
        name: Name,
        params: Vec<Param>,
    },
    Fact {
        header: Header,
        cases: Vec<Literal>,
    },
    Rule {
        header: Header,
        cases: Vec<Case>,
    },
    Given {
        name: Name,
        vars: Vec<Name>,
        clause: Clause,
    },
    Law {
        name: Name,
        vars: Vec<Name>,
        clause: Clause,
        proof: LawProof,
    },
    Action {
        name: Name,
        params: Vec<Param>,
        cases: Vec<ActionCase>,
    },
    /// `law total is unique`: what the result type of a rule promises.
    Promise {
        rule: Name,
        half: Half,
        proof: LawProof,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeDef {
    Variants(Vec<Variant>),
    Record(Record),
}

/// One of the values of a choice: `None`, or `Rate(Percent)`.
#[derive(Debug, Clone, PartialEq)]
pub struct Variant {
    pub name: Name,
    pub value: Option<TypeExpr>,
}

/// The members of a record. Only the fields exist when the program runs.
#[derive(Debug, Clone, PartialEq)]
pub struct Record {
    pub fields: Vec<Param>,
    pub proofs: Vec<ProofMember>,
}

/// `valid: rebate <= price`: a condition on the fields.
#[derive(Debug, Clone, PartialEq)]
pub struct ProofMember {
    pub name: Name,
    pub condition: Literal,
    /// How many fields are on its left: it can only use these.
    pub left: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Param {
    pub name: Name,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeExpr {
    Named(Name),
    List(Box<TypeExpr>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Header {
    pub name: Name,
    pub params: Vec<Param>,
    /// `None` for a plain relation.
    pub result: Option<ResultType>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ResultType {
    pub ty: TypeExpr,
    /// The type, when it is written in the header. Its conditions can use the parameters.
    pub record: Option<Record>,
    /// `true` for `B?`: at most one result, instead of exactly one.
    pub partial: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Case {
    pub name: Name,
    pub clause: Clause,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ActionCase {
    pub name: Name,
    pub premises: Vec<Literal>,
    pub effects: Vec<Effect>,
}

/// `+ client(c, Vip)` or `- client(c, Vip)`.
#[derive(Debug, Clone, PartialEq)]
pub struct Effect {
    pub add: bool,
    pub atom: Atom,
}

/// A named group of effects, applied together. It is not a part of a program.
#[derive(Debug, Clone, PartialEq)]
pub struct Change {
    pub name: String,
    pub span: Span,
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Item {
    Effect(Effect),
    /// Runs an action.
    Call(Atom),
}

impl Item {
    pub fn atom(&self) -> &Atom {
        match self {
            Item::Effect(Effect { atom, .. }) | Item::Call(atom) => atom,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Clause {
    pub premises: Vec<Literal>,
    pub conclusion: Literal,
}

impl Clause {
    pub fn literals(&self) -> Vec<&Literal> {
        self.premises.iter().chain([&self.conclusion]).collect()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum LawProof {
    /// `admit law`: used without a proof.
    Admitted,
    /// Not written yet.
    Missing,
    Script(Script),
}

/// What a result type says: `B?` promises the second half only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Half {
    /// There is a result.
    Defined,
    /// There is only one.
    Unique,
}

impl Half {
    pub fn word(self) -> &'static str {
        match self {
            Half::Defined => "defined",
            Half::Unique => "unique",
        }
    }

    /// The name of the law: `total is unique`.
    pub fn law(self, rule: &str) -> String {
        format!("{rule} is {}", self.word())
    }
}

/// Tactics applied in order. If the last one leaves several cases, each has a
/// branch.
#[derive(Debug, Clone, PartialEq)]
pub struct Script {
    pub tactics: Vec<Tactic>,
    pub branches: Vec<Branch>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Branch {
    pub label: Label,
    pub span: Span,
    /// `with n = m`: the variable `n` of the rule is called `m`.
    pub renamed: Vec<(Name, Name)>,
    pub script: Script,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Label {
    /// The case of a rule, `yes` or `no`.
    Case(String),
    /// How a value is built: `Vip`, `[]`, `[x, ..r]` or `{ qty: q, price: p }`.
    Shape(Expr),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Tactic {
    pub span: Span,
    pub kind: TacticKind,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TacticKind {
    /// On a variable, or on a premise.
    Induction(Expr),
    /// How a variable is built, or which case gave a fact.
    Cases(Expr),
    Split(Literal),
    Use {
        name: Name,
        case: Option<Name>,
        args: Vec<Expr>,
    },
    Have(Literal),
    /// `use s.valid`: a proof member of the record `s`.
    Member(Name, Name),
    Compute,
    /// The goal is among the facts.
    Exact,
    /// Two facts contradict each other.
    Absurd,
    Arith,
    Auto,
    /// `?`
    Hole,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    Atom(Atom),
    Not(Atom),
    Compare { op: CmpOp, op_span: Span, left: Expr, right: Expr },
}

impl Literal {
    pub fn span(&self) -> Span {
        match self {
            Literal::Atom(a) | Literal::Not(a) => a.name.span,
            Literal::Compare { op_span, .. } => *op_span,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Atom {
    pub name: Name,
    pub args: Vec<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Concat,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    Var(String),
    /// `_`
    Wildcard,
    Int(i64),
    /// `None`, or `Rate(r)`.
    Constructor(String, Option<Box<Expr>>),
    /// The value of a `symbol`, only in a query.
    Symbol(String),
    Record(Vec<(Name, Expr)>),
    Field(Box<Expr>, Name),
    /// `[a, b, ..rest]`
    List(Vec<Expr>, Option<Box<Expr>>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Call(Atom),
}
