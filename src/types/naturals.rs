//! Second pass of the type checker: which integers are natural numbers?
//!
//! A value of type `Nat` can be used where an `Int` is expected. The other way
//! round, the condition holds only when the value is at least 0: `lower` adds
//! this condition. Inside a list the types must be the same: `[Nat]` is not
//! `[Int]`.
//!
//! A variable is a `Nat` when at least one relation, list or record expects a
//! `Nat` there, and none expects an `Int`. Arithmetic and comparisons accept
//! both, so they decide nothing.

use std::collections::BTreeMap;

use super::{Env, Types, erase};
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
    types: &mut Types,
) -> Vec<Diag> {
    let mut p = Pass {
        env,
        place,
        vars: BTreeMap::new(),
        solved: vec![],
        uses: vec![],
        numbers: vec![],
        exprs: vec![],
        diags: vec![],
        first: types,
    };
    for (name, ty) in vars {
        let ty = p.template(&ty);
        p.vars.insert(name, ty);
    }
    literals.iter().for_each(|l| p.literal(l));
    p.decide();
    let Pass { solved, exprs, mut diags, numbers, .. } = p;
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
    place: &'a str,
    /// In these types, an unknown is either `Int` or `Nat`.
    vars: BTreeMap<String, Ty>,
    solved: Vec<Option<Ty>>,
    /// An integer variable, and the type expected where it is used.
    uses: Vec<(usize, Ty)>,
    numbers: Vec<(i64, Ty, Span)>,
    exprs: Vec<(Span, Ty)>,
    diags: Vec<Diag>,
    /// What the first pass found.
    first: &'a Types,
}

fn resolve(solved: &[Option<Ty>], ty: &Ty) -> Ty {
    match ty {
        Ty::Unknown(i) => solved[*i].as_ref().map_or(ty.clone(), |t| resolve(solved, t)),
        Ty::List(t) => Ty::List(Box::new(resolve(solved, t))),
        _ => ty.clone(),
    }
}

impl Pass<'_> {
    /// The type, where each `Int` becomes an unknown.
    fn template(&mut self, ty: &Ty) -> Ty {
        match ty {
            Ty::Int => {
                self.solved.push(None);
                Ty::Unknown(self.solved.len() - 1)
            }
            Ty::List(t) => Ty::List(Box::new(self.template(t))),
            _ => ty.clone(),
        }
    }

    /// The type found by the first pass.
    fn shape(&self, e: &Expr) -> Ty {
        self.first.of(e).clone()
    }

    fn same(&mut self, span: Span, expected: &Ty, found: &Ty) {
        let ok = match (resolve(&self.solved, expected), resolve(&self.solved, found)) {
            (a, b) if a == b => true,
            (Ty::Unknown(i), t) | (t, Ty::Unknown(i)) => {
                self.solved[i] = Some(t);
                true
            }
            (Ty::List(a), Ty::List(b)) => {
                self.same(span, &a, &b);
                true
            }
            _ => false,
        };
        if !ok {
            let message = format!("{}: a list of Nat is not a list of Int", self.place);
            self.diags
                .push(Diag::new(span, message).help("use the same type in both declarations"));
        }
    }

    fn literal(&mut self, literal: &Literal) {
        match literal {
            Literal::Atom(a) | Literal::Not(a) => self.call(a),
            Literal::Compare { left, right, .. } => {
                let shape = self.shape(left);
                if shape != Ty::Int {
                    let ty = self.template(&shape);
                    self.expr(left, Some(&ty));
                    self.expr(right, Some(&ty));
                    return;
                }
                // `f(x) = y` says something about `y`; `x < y` does not.
                let (l, r) = (self.declared(left), self.declared(right));
                self.expr(left, r.as_ref());
                self.expr(right, l.as_ref());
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
        for (arg, expected) in a.args.iter().zip(&env.relations[&a.name.text].params) {
            self.expr(arg, Some(expected));
        }
    }

    /// `expected` is `None` for a number whose type does not matter here.
    fn expr(&mut self, e: &Expr, expected: Option<&Ty>) {
        let shape = self.shape(e);
        let ty = match &e.kind {
            ExprKind::Int(n) => {
                if let Some(t) = expected {
                    self.numbers.push((*n, t.clone(), e.span));
                }
                Ty::Int
            }
            ExprKind::Var(name) => {
                let ty = self.vars[name].clone();
                match (&ty, expected) {
                    (Ty::Unknown(v), Some(t)) => self.uses.push((*v, t.clone())),
                    (_, Some(t)) => self.same(e.span, t, &ty),
                    (_, None) => {}
                }
                ty
            }
            ExprKind::Wildcard | ExprKind::Constructor(_) | ExprKind::Symbol(_) => {
                expected.cloned().unwrap_or(shape)
            }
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
                if let Some(t) = expected
                    && erase(&ty) != Ty::Int
                {
                    self.same(e.span, t, &ty);
                }
                ty
            }
        };
        self.exprs.push((e.span, ty));
    }

    /// Gives a value to all the unknowns.
    fn decide(&mut self) {
        let integers: Vec<usize> = self
            .vars
            .values()
            .filter_map(|t| if let Ty::Unknown(v) = t { Some(*v) } else { None })
            .collect();
        // Items of lists first: nothing asks for a `Nat` in the ones left.
        for i in 0..self.solved.len() {
            if self.solved[i].is_none() && !integers.contains(&i) {
                self.solved[i] = Some(Ty::Int);
            }
        }
        for v in integers {
            let expected: Vec<Ty> = self
                .uses
                .iter()
                .filter(|(u, _)| *u == v)
                .map(|(_, t)| resolve(&self.solved, t))
                .collect();
            let natural = !expected.is_empty() && expected.iter().all(|t| *t == Ty::Nat);
            self.solved[v] = Some(if natural { Ty::Nat } else { Ty::Int });
        }
    }
}
