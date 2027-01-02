//! Second pass of the type checker: which integers are natural numbers?
//!
//! A value of type `Nat` can be used where an `Int` is expected, and a `[Nat]` where an
//! `[Int]` is. The other way round, `lower` adds the condition that is missing: the value is
//! at least 0, or each element is.
//!
//! A variable takes the closest common type of its uses. It is a `Nat` when at least one
//! relation, list or record expects a `Nat` there, and none expects an `Int`. Arithmetic and
//! comparisons accept both, so they decide nothing. An expression that nothing is expected
//! from, such as both sides of `a ++ b = c`, takes the closest common type of its parts.

use std::collections::BTreeMap;

use super::{Env, Types};
use crate::ast::*;
use crate::core::Ty;
use crate::diag::{Diag, Span};

/// The clause has already passed the first pass: `vars` and `types` give the
/// types it found. The types of the expressions are made precise.
pub fn separate(
    env: &Env,
    place: &str,
    vars: BTreeMap<String, Ty>,
    literals: &[&Literal],
    defines: bool,
    types: &mut Types,
) -> Vec<Diag> {
    let mut p = Pass {
        env,
        vars: BTreeMap::new(),
        unknowns: vec![],
        numbers: vec![],
        exprs: vec![],
        result: false,
        first: types,
    };
    for (name, ty) in vars {
        let ty = p.template(&ty, true);
        p.vars.insert(name, ty);
    }
    let (last, rest) = literals.split_last().expect("a clause has a literal");
    rest.iter().for_each(|l| p.literal(l));
    p.conclusion(last, defines);
    let solved = decide(&p.unknowns);
    let Pass { exprs, numbers, .. } = p;
    let mut diags = vec![];
    for (n, expected, span) in numbers {
        if n < 0 && resolve(&solved, &expected) == Ty::Nat {
            let message = format!("{place}: expected a value of type Nat, found {n}");
            diags.push(Diag::new(span, message).help("a natural number is at least 0"));
        }
    }
    for (span, ty) in exprs {
        types.exprs.insert(span, resolve(&solved, &ty));
    }
    diags
}

struct Pass<'a> {
    env: &'a Env,
    /// In these types, an unknown is either `Int` or `Nat`.
    vars: BTreeMap<String, Ty>,
    unknowns: Vec<Unknown>,
    numbers: Vec<(i64, Ty, Span)>,
    exprs: Vec<(Span, Ty)>,
    /// Inside the result of a rule.
    result: bool,
    /// What the first pass found.
    first: &'a Types,
}

/// An integer whose type is looked for, alone or inside a list.
struct Unknown {
    /// It comes from a variable, and not from an expression.
    variable: bool,
    /// For a variable, what its uses expect. For an expression, what its parts give.
    met: Vec<Ty>,
}

/// A type for each unknown.
fn decide(unknowns: &[Unknown]) -> Vec<Ty> {
    let type_of = |natural| if natural { Ty::Nat } else { Ty::Int };
    // What an expression becomes says nothing about the variables inside.
    let declared = |u: &Unknown| {
        let uses: Vec<&Ty> = u.met.iter().filter(|t| !matches!(t, Ty::Unknown(_))).collect();
        type_of(!uses.is_empty() && uses.iter().all(|t| **t == Ty::Nat))
    };
    let variables: Vec<Ty> = unknowns.iter().map(declared).collect();
    let common = |u: &Unknown| {
        let natural = |t: &Ty| resolve(&variables, t) == Ty::Nat;
        type_of(!u.met.is_empty() && u.met.iter().all(natural))
    };
    let all = unknowns.iter().zip(&variables);
    all.map(|(u, t)| if u.variable { t.clone() } else { common(u) }).collect()
}

fn resolve(solved: &[Ty], ty: &Ty) -> Ty {
    match ty {
        Ty::Unknown(i) => solved[*i].clone(),
        Ty::List(t) => Ty::List(Box::new(resolve(solved, t))),
        _ => ty.clone(),
    }
}

impl Pass<'_> {
    /// The type, where each `Int` becomes an unknown.
    fn template(&mut self, ty: &Ty, variable: bool) -> Ty {
        match ty {
            Ty::Int => {
                self.unknowns.push(Unknown { variable, met: vec![] });
                Ty::Unknown(self.unknowns.len() - 1)
            }
            Ty::List(t) => Ty::List(Box::new(self.template(t, variable))),
            _ => ty.clone(),
        }
    }

    /// The type found by the first pass.
    fn shape(&self, e: &Expr) -> Ty {
        self.first.of(e).clone()
    }

    /// A value of type `found` is where a value of type `expected` is needed.
    fn flow(&mut self, expected: &Ty, found: &Ty) {
        if let (Ty::List(a), Ty::List(b)) = (expected, found) {
            return self.flow(a, b);
        }
        if let Ty::Unknown(v) = found
            && self.unknowns[*v].variable
            && !self.result
        {
            self.unknowns[*v].met.push(expected.clone());
        }
        if let Ty::Unknown(e) = expected {
            self.unknowns[*e].met.push(found.clone());
        }
    }

    fn literal(&mut self, literal: &Literal) {
        self.conclusion(literal, false);
    }

    /// The type of a result says nothing about the variables in it: it has to be proved. If it
    /// did, `c = a - b -> minus(a, b) = c` would lose its negative results without a word.
    fn conclusion(&mut self, literal: &Literal, defines: bool) {
        match literal {
            Literal::Atom(a) | Literal::Not(a) => self.call(a),
            Literal::Compare { left, right, .. } => {
                let shape = self.shape(left);
                if shape != Ty::Int {
                    let ty = self.template(&shape, false);
                    self.expr(left, Some(&ty));
                    self.result = defines;
                    self.expr(right, Some(&ty));
                    self.result = false;
                    return;
                }
                // `f(x) = y` says something about `y`; `x < y` does not.
                let (l, r) = (self.declared(left), self.declared(right));
                self.expr(left, r.as_ref());
                self.result = defines;
                self.expr(right, l.as_ref());
                self.result = false;
            }
        }
    }

    /// The type that a declaration gives to this expression, if any.
    fn declared(&self, e: &Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::Call(a) => self.env.relations[&a.name.text].result.clone(),
            ExprKind::Field(record, field) => {
                let Ty::Named(n) = self.shape(record) else { return None };
                let fields = self.env.types[&n].as_ref()?;
                fields.iter().find(|(f, _)| *f == field.text).map(|(_, t)| t.clone())
            }
            _ => None,
        }
    }

    fn call(&mut self, a: &Atom) {
        let env = self.env;
        // The arguments of a call are not part of the result.
        let result = std::mem::replace(&mut self.result, false);
        for (arg, expected) in a.args.iter().zip(&env.relations[&a.name.text].params) {
            self.expr(arg, Some(expected));
        }
        self.result = result;
    }

    /// `expected` is `None` for a number whose type does not matter here.
    fn expr(&mut self, e: &Expr, expected: Option<&Ty>) {
        let shape = self.shape(e);
        let ty = match &e.kind {
            ExprKind::Int(n) => {
                if let Some(t) = expected {
                    self.numbers.push((*n, t.clone(), e.span));
                    // A number is a value of both types when it is at least 0.
                    if *n < 0 {
                        self.flow(t, &Ty::Int);
                    }
                }
                Ty::Int
            }
            ExprKind::Var(name) => {
                let ty = self.vars[name].clone();
                if let Some(t) = expected {
                    self.flow(t, &ty);
                }
                ty
            }
            ExprKind::Constructor(name, value) => {
                let env = self.env;
                if let Some(v) = value {
                    self.expr(v, env.values.get(name));
                }
                shape
            }
            ExprKind::Wildcard | ExprKind::Symbol(_) => expected.cloned().unwrap_or(shape),
            ExprKind::Record(fields) => {
                let Ty::Named(n) = &shape else { unreachable!("checked by the first pass") };
                let env = self.env;
                let declared = env.types[n].as_ref().expect("checked by the first pass");
                for (name, value) in fields {
                    let field = declared.iter().find(|(f, _)| *f == name.text);
                    self.expr(value, field.map(|(_, t)| t));
                }
                shape
            }
            ExprKind::List(items, rest) => {
                let ty = expected.cloned().unwrap_or(shape);
                let Ty::List(item) = &ty else { unreachable!("checked by the first pass") };
                items.iter().for_each(|i| self.expr(i, Some(item)));
                if let Some(r) = rest {
                    self.expr(r, Some(&ty));
                }
                ty
            }
            ExprKind::Binary(BinOp::Concat, l, r) => {
                self.expr(l, expected);
                self.expr(r, expected);
                expected.cloned().unwrap_or(shape)
            }
            ExprKind::Binary(_, l, r) => {
                self.expr(l, None);
                self.expr(r, None);
                if let Some(t) = expected {
                    self.flow(t, &Ty::Int);
                }
                Ty::Int
            }
            ExprKind::Call(_) | ExprKind::Field(..) => {
                match &e.kind {
                    ExprKind::Call(a) => self.call(a),
                    ExprKind::Field(record, _) => {
                        let ty = self.shape(record);
                        self.expr(record, Some(&ty));
                    }
                    _ => {}
                }
                let ty = self.declared(e).expect("checked by the first pass");
                if let Some(t) = expected {
                    self.flow(t, &ty);
                }
                ty
            }
        };
        self.exprs.push((e.span, ty));
    }
}
