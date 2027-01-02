//! From the expressions of a script to terms, at one point of a proof.

use std::collections::HashMap;

use super::{Node, Res, Runner};
use crate::ast::{self, BinOp, CmpOp, ExprKind, Literal};
use crate::core::*;
use crate::diag::{Diag, Span};
use crate::kernel::arith::Poly;
use crate::kernel::*;
use crate::lower::append_name;
use crate::search::*;

fn is_arithmetic(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Int(_) | ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, ..))
}

impl Runner<'_> {
    /// Opens the records whose fields are read, so that they are known terms.
    pub(super) fn open_fields(&self, node: &mut Node, e: &ast::Expr) -> Res<()> {
        match &e.kind {
            ExprKind::Field(record, _) => {
                self.open_fields(node, record)?;
                let (t, ty) = self.term(node, record, None)?;
                if let Term::Var(v) = t
                    && matches!(&ty, Ty::Named(n)
                        if matches!(self.program().types.get(n), Some(TypeDef::Record(_))))
                {
                    self.push(node, Step::Cases(v)).map_err(|m| Diag::new(e.span, m))?;
                }
                Ok(())
            }
            ExprKind::Record(fields) => {
                fields.iter().try_for_each(|(_, e)| self.open_fields(node, e))
            }
            ExprKind::List(items, rest) => {
                items.iter().chain(rest.as_deref()).try_for_each(|e| self.open_fields(node, e))
            }
            ExprKind::Binary(_, a, b) => {
                self.open_fields(node, a)?;
                self.open_fields(node, b)
            }
            ExprKind::Call(a) => a.args.iter().try_for_each(|e| self.open_fields(node, e)),
            _ => Ok(()),
        }
    }

    pub(super) fn open_fields_of(&self, node: &mut Node, l: &Literal) -> Res<()> {
        match l {
            Literal::Atom(a) | Literal::Not(a) => {
                a.args.iter().try_for_each(|e| self.open_fields(node, e))
            }
            Literal::Compare { left, right, .. } => {
                self.open_fields(node, left)?;
                self.open_fields(node, right)
            }
        }
    }

    pub(super) fn literal(&self, node: &mut Node, l: &Literal) -> Res<Lit> {
        match l {
            Literal::Atom(a) | Literal::Not(a) => {
                let (name, args) = self.atom(node, a)?;
                if self.program().preds[&name].promise != Promise::None {
                    let message = format!("`{name}` gives a result, it is not a condition");
                    return Err(Diag::new(a.name.span, message)
                        .help(format!("compare its result: `{name}(...) = value`")));
                }
                Ok(match l {
                    Literal::Not(_) => Lit::Not(name, args),
                    _ => Lit::Atom(name, args),
                })
            }
            Literal::Compare { op, op_span, left, right } => {
                let mut ty = Some(Ty::Int);
                if !is_arithmetic(left) && !is_arithmetic(right) {
                    // An empty list does not say its type: look at the other side.
                    let first = self.term(node, left, None).map(|(_, ty)| ty);
                    ty = Some(match first {
                        Ok(ty) => ty,
                        Err(d) => self.term(node, right, None).map_err(|_| d)?.1,
                    });
                }
                if ty.as_ref().is_some_and(Ty::is_integer) {
                    let op = match op {
                        CmpOp::Eq => Cmp::Eq,
                        CmpOp::Ne => Cmp::Ne,
                        CmpOp::Lt => Cmp::Lt,
                        CmpOp::Le => Cmp::Le,
                        CmpOp::Gt => Cmp::Gt,
                        CmpOp::Ge => Cmp::Ge,
                    };
                    return Ok(Lit::Cmp(op, self.expr(node, left)?, self.expr(node, right)?));
                }
                let a = self.term(node, left, ty.as_ref())?.0;
                let b = self.term(node, right, ty.as_ref())?.0;
                match op {
                    CmpOp::Eq => Ok(Lit::Eq(a, b)),
                    CmpOp::Ne => Ok(Lit::Ne(a, b)),
                    _ => Err(Diag::new(*op_span, "only integers can be ordered")),
                }
            }
        }
    }

    fn expr(&self, node: &mut Node, e: &ast::Expr) -> Res<Expr> {
        let op = match &e.kind {
            ExprKind::Binary(BinOp::Add, ..) => Arith::Add,
            ExprKind::Binary(BinOp::Sub, ..) => Arith::Sub,
            ExprKind::Binary(BinOp::Mul, ..) => Arith::Mul,
            _ => return Ok(Expr::Term(self.term(node, e, Some(&Ty::Int))?.0)),
        };
        let ExprKind::Binary(_, a, b) = &e.kind else { unreachable!() };
        Ok(Expr::Bin(op, Box::new(self.expr(node, a)?), Box::new(self.expr(node, b)?)))
    }

    /// The value and its type. It has the type `want`, if any.
    pub(super) fn term(
        &self,
        node: &mut Node,
        e: &ast::Expr,
        want: Option<&Ty>,
    ) -> Res<(Term, Ty)> {
        let (t, ty) = self.any_term(node, e, want)?;
        match want {
            Some(want) if want.shape() != ty.shape() => {
                Err(Diag::new(e.span, format!("expected a value of type {want}, found {ty}")))
            }
            _ => Ok((t, ty)),
        }
    }

    fn any_term(&self, node: &mut Node, e: &ast::Expr, want: Option<&Ty>) -> Res<(Term, Ty)> {
        let unknown = || Diag::new(e.span, "the type of this value cannot be determined");
        let types = &self.program().types;
        match &e.kind {
            ExprKind::Int(n) => Ok((Term::Int((*n).into()), Ty::Int)),
            ExprKind::Wildcard => {
                Err(Diag::new(e.span, "`_` has no meaning in a proof").help("write the value"))
            }
            ExprKind::Var(name) => {
                let Some(t) = node.names.get(name).cloned() else {
                    let known: Vec<String> = node.names.keys().map(|n| format!("`{n}`")).collect();
                    let message = format!("`{name}` is not known here");
                    let help = format!("the names are {}", known.join(", "));
                    return Err(Diag::new(e.span, message).help(help));
                };
                let ty = self.type_of(node, &t).or(want.cloned()).ok_or_else(unknown)?;
                Ok((t, ty))
            }
            ExprKind::Symbol(_) => unreachable!("the parser accepts it in a query only"),
            ExprKind::Constructor(c, value) => {
                let Some((owner, ty)) = self.program().choice(c) else {
                    let message = format!("the constructor `{c}` is not declared");
                    return Err(Diag::new(e.span, message));
                };
                let args = match (value, ty) {
                    (Some(v), Some(ty)) => vec![self.term(node, v, Some(ty))?.0],
                    (None, None) => vec![],
                    (None, Some(ty)) => {
                        let message = format!("the constructor `{c}` needs a value of type {ty}");
                        return Err(Diag::new(e.span, message));
                    }
                    (Some(v), None) => {
                        let message = format!("the constructor `{c}` takes no value");
                        return Err(Diag::new(v.span, message));
                    }
                };
                Ok((Term::Con(c.clone(), args), Ty::Named(owner.clone())))
            }
            ExprKind::Record(fields) => {
                let same = |declared: &[(String, Ty)]| {
                    declared.len() == fields.len()
                        && declared.iter().all(|(n, _)| fields.iter().any(|(m, _)| m.text == *n))
                };
                let mut candidates = types.iter().filter_map(|(n, def)| match def {
                    TypeDef::Record(r) if same(&r.fields) => Some((n, &r.fields)),
                    _ => None,
                });
                let named = |n: &str| matches!(want, Some(Ty::Named(w)) if w == n);
                let found = candidates.clone().find(|(n, _)| named(n));
                let only = candidates.next().filter(|_| candidates.next().is_none());
                let (name, declared) = found.or(only).ok_or_else(|| {
                    Diag::new(e.span, "these fields do not identify one declared record type")
                })?;
                let mut args = Vec::new();
                for (n, ty) in declared {
                    let (_, value) = fields.iter().find(|(m, _)| m.text == *n).expect("same");
                    args.push(self.term(node, value, Some(ty))?.0);
                }
                Ok((Term::Con(name.clone(), args), Ty::Named(name.clone())))
            }
            ExprKind::Field(record, field) => {
                let (t, ty) = self.term(node, record, None)?;
                if let (Ty::Named(n), Term::Con(_, args)) = (&ty, t)
                    && let Some(TypeDef::Record(Record { fields, .. })) = types.get(n)
                    && let Some(i) = fields.iter().position(|(f, _)| *f == field.text)
                {
                    return Ok((args[i].clone(), fields[i].1.clone()));
                }
                let message = format!("the type {ty} has no field `{}`", field.text);
                Err(Diag::new(field.span, message))
            }
            ExprKind::List(items, rest) => {
                let mut item = match want {
                    Some(Ty::List(item)) => Some((**item).clone()),
                    _ => None,
                };
                let mut end = Term::Con(NIL.into(), vec![]);
                if let Some(rest) = rest {
                    let list = item.clone().map(|i| Ty::List(Box::new(i)));
                    let (t, ty) = self.term(node, rest, list.as_ref())?;
                    let Ty::List(i) = ty else {
                        let message = format!("expected a list, found a value of type {ty}");
                        return Err(Diag::new(rest.span, message));
                    };
                    (end, item) = (t, Some(*i));
                }
                let mut values = Vec::new();
                for i in items {
                    let (t, ty) = self.term(node, i, item.as_ref())?;
                    item.get_or_insert(ty);
                    values.push(t);
                }
                let cons = |rest, x| Term::Con(CONS.into(), vec![x, rest]);
                let ty = Ty::List(Box::new(item.ok_or_else(unknown)?));
                Ok((values.into_iter().rev().fold(end, cons), ty))
            }
            ExprKind::Binary(BinOp::Concat, ..) | ExprKind::Call(_) => {
                let (p, args) = self.call(node, e, want)?;
                let pred = &self.program().preds[&p];
                if pred.promise == Promise::None {
                    let message = format!("`{p}` is a relation, it has no result");
                    return Err(Diag::new(e.span, message));
                }
                let ty = pred.params[pred.inputs()].ty.clone();
                Ok((self.result(node, &p, &args, e.span)?, ty))
            }
            ExprKind::Binary(..) => {
                let value = self.expr(node, e)?;
                Ok((self.integer_value(node, value, e.span)?, Ty::Int))
            }
        }
    }

    /// A relation and its arguments, without the result.
    pub(super) fn call(
        &self,
        node: &mut Node,
        e: &ast::Expr,
        want: Option<&Ty>,
    ) -> Res<(String, Vec<Term>)> {
        match &e.kind {
            ExprKind::Call(a) => self.atom(node, a),
            ExprKind::Binary(BinOp::Concat, l, r) => {
                let (a, ty) = match self.term(node, l, want) {
                    Ok(found) => found,
                    // Only the other side says what the list contains.
                    Err(d) => {
                        let (_, ty) = self.term(node, r, want).map_err(|_| d)?;
                        self.term(node, l, Some(&ty))?
                    }
                };
                let (b, _) = self.term(node, r, Some(&ty))?;
                let name = append_name(&ty);
                if !self.program().preds.contains_key(&name) {
                    let message = format!("the program never uses `++` on the type {ty}");
                    return Err(Diag::new(e.span, message));
                }
                Ok((name, vec![a, b]))
            }
            _ => Err(Diag::new(e.span, "a call is expected here")),
        }
    }

    fn atom(&self, node: &mut Node, a: &ast::Atom) -> Res<(String, Vec<Term>)> {
        let name = &a.name.text;
        let Some(pred) = self.program().preds.get(name) else {
            return Err(Diag::new(a.name.span, format!("`{name}` is not declared")));
        };
        if a.args.len() != pred.inputs() {
            let message =
                format!("`{name}` takes {} arguments, found {}", pred.inputs(), a.args.len());
            return Err(Diag::new(a.name.span, message));
        }
        let mut args = Vec::new();
        for (e, param) in a.args.iter().zip(&pred.params) {
            args.push(self.term(node, e, Some(&param.ty))?.0);
        }
        Ok((name.clone(), args))
    }

    /// The result of a call: already known, or named now if it always exists.
    pub(super) fn result(
        &self,
        node: &mut Node,
        p: &str,
        inputs: &[Term],
        span: Span,
    ) -> Res<Term> {
        let known = node.sequent.hyps().iter().find_map(|h| match h {
            Lit::Atom(q, args) if q == p && args.starts_with(inputs) => args.last().cloned(),
            _ => None,
        });
        if let Some(t) = known {
            return Ok(t);
        }
        let Some(id) = self.search.totality.get(p) else {
            let call = self.show_call(node, p, inputs);
            return Err(Diag::new(span, format!("{call} may have no result")).help(
                "it is not among the facts: first show that it has one, with `use` and a case",
            ));
        };
        let value = Term::Var(node.sequent.var_count());
        let source = Source::Theorem(*id);
        let step = Step::Use { source, instance: inputs.to_vec(), evidence: vec![] };
        self.push_noted(node, step, span)?;
        Ok(value)
    }

    /// A term equal to this expression: a number, a variable, or a new one.
    pub(super) fn integer_value(&self, node: &mut Node, value: Expr, span: Span) -> Res<Term> {
        if let Expr::Term(t) = value {
            return Ok(t);
        }
        if let Some(n) = Poly::of(&value).and_then(|p| p.as_constant()) {
            return Ok(Term::Int(n));
        }
        if let Some(v) = Definitions::new(node.sequent.hyps()).and_then(|d| d.name(&value)) {
            return Ok(Term::Var(v));
        }
        let v = Term::Var(node.sequent.var_count());
        self.push(node, Step::Let(value)).map_err(|m| Diag::new(span, m))?;
        Ok(v)
    }

    fn type_of(&self, node: &Node, t: &Term) -> Option<Ty> {
        match t {
            Term::Var(v) => node.sequent.var_type(*v).cloned(),
            Term::Int(_) => Some(Ty::Int),
            Term::Con(c, args) if c == CONS => self
                .type_of(node, &args[0])
                .map(|t| Ty::List(Box::new(t)))
                .or_else(|| self.type_of(node, &args[1])),
            Term::Con(c, _) if c == NIL => None,
            Term::Con(c, _) => match self.program().types.get(c) {
                Some(TypeDef::Record(_)) => Some(Ty::Named(c.clone())),
                _ => self.program().choice(c).map(|(n, _)| Ty::Named(n.clone())),
            },
        }
    }

    /// Gives names to the variables of the last case analysis.
    pub(super) fn name_fresh(
        &self,
        node: &mut Node,
        label: &str,
        branch: Option<&ast::Branch>,
        renamed: &[(ast::Name, ast::Name)],
        span: Span,
    ) -> Res<()> {
        let fresh = std::mem::take(&mut node.fresh);
        if let Some(ast::Branch { label: ast::Label::Shape(e), .. }) = branch {
            let parts: HashMap<&str, &ast::Expr> = match &e.kind {
                ExprKind::Record(fields) => {
                    fields.iter().map(|(n, e)| (n.text.as_str(), e)).collect()
                }
                _ => HashMap::new(),
            };
            let in_order: Vec<&ast::Expr> = match &e.kind {
                ExprKind::List(items, rest) => items.iter().chain(rest.as_deref()).collect(),
                ExprKind::Constructor(_, value) => value.as_deref().into_iter().collect(),
                _ => fresh.iter().filter_map(|(n, _)| parts.get(n.as_str()).copied()).collect(),
            };
            for ((_, t), e) in fresh.into_iter().zip(in_order) {
                if let ExprKind::Var(name) = &e.kind {
                    if node.names.contains_key(name) {
                        return Err(Diag::new(e.span, format!("the name `{name}` is taken"))
                            .help("choose another name"));
                    }
                    node.names.insert(name.clone(), t);
                }
            }
            return Ok(());
        }
        for (old, new) in renamed {
            if !fresh.iter().any(|(n, _)| *n == old.text) {
                let message = format!("the case `{label}` has no variable `{}`", old.text);
                return Err(Diag::new(old.span, message));
            }
            if node.names.contains_key(&new.text) {
                return Err(Diag::new(new.span, format!("the name `{}` is taken", new.text)));
            }
        }
        let unnamed = fresh.iter().any(|(n, _)| n.is_empty())
            && (label == "[x, ..r]" || label.ends_with("(x)"));
        let mut taken = None;
        for (n, t) in fresh {
            let new = renamed.iter().find(|(old, _)| old.text == n).map(|(_, new)| &new.text);
            let name = new.unwrap_or(&n).clone();
            if name.is_empty() {
                continue;
            }
            match node.names.get(&name) {
                None => {
                    node.names.insert(name, t);
                }
                Some(other) if *other == t => {}
                Some(_) => {
                    if let Term::Var(v) = t
                        && taken.is_none()
                        && !self.view(node).knows(v)
                    {
                        taken = Some(name);
                    }
                }
            }
        }
        // The fields of a record can be read from it, so they need no name.
        if unnamed {
            let what = if label.starts_with('[') {
                "parts of the list need names"
            } else {
                "value needs a name"
            };
            return Err(Diag::new(span, format!("the {what}"))
                .help(format!("write a branch: `| {label}:`")));
        }
        match taken {
            Some(_) if label.starts_with('{') => Ok(()),
            Some(n) => Err(Diag::new(
                span,
                format!("the case `{label}` has a variable `{n}`, already used"),
            )
            .help(format!("give it another name: `| {label} with {n} = ...:`"))),
            None => Ok(()),
        }
    }
}
