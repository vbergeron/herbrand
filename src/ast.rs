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
    Type { name: Name, def: TypeDef },
    Input { name: Name, params: Vec<Param> },
    Fact { header: Header, cases: Vec<Literal> },
    Rule { header: Header, cases: Vec<Case> },
    Given { name: Name, vars: Vec<Name>, clause: Clause },
    Law { name: Name, vars: Vec<Name>, clause: Clause, proof: LawProof },
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeDef {
    Variants(Vec<Name>),
    Record(Vec<Param>),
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
    /// `true` for `B?`: at most one result, instead of exactly one.
    pub partial: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Case {
    pub name: Name,
    pub clause: Clause,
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
    Auto,
    Induction(Name),
    Split(Box<Literal>),
    /// `admit law`: no proof at all.
    Admitted,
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
    Constructor(String),
    Record(Vec<(Name, Expr)>),
    Field(Box<Expr>, Name),
    /// `[a, b, ..rest]`
    List(Vec<Expr>, Option<Box<Expr>>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Call(Atom),
}
