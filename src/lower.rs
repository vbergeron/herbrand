//! Translation of a checked program to the core language.
//!
//! A nested call becomes a condition on a new variable. In a conclusion, that
//! variable is existential: `f(x) <= 5` means "`f(x)` has a result, and it is
//! at most 5".

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ast::{self, BinOp, CmpOp, Decl, ExprKind, Literal};
use crate::core::*;
use crate::diag::{Diag, Span};
use crate::types::Types;

pub fn lower(source: &ast::Program, types: &Types) -> Result<Program, Vec<Diag>> {
    let mut program = Program::default();
    let mut diags = Vec::new();
    for decl in &source.decls {
        match decl {
            Decl::Symbol(n) => {
                program.types.insert(n.text.clone(), TypeDef::Symbol);
            }
            Decl::Type { name, def } => {
                let def = match def {
                    ast::TypeDef::Variants(vs) => {
                        TypeDef::Enum(vs.iter().map(|v| v.text.clone()).collect())
                    }
                    ast::TypeDef::Record(fs) => TypeDef::Record(
                        fs.iter().map(|f| (f.name.text.clone(), lower_type(&f.ty))).collect(),
                    ),
                };
                program.types.insert(name.text.clone(), def);
            }
            Decl::Input { name, params } => {
                let pred = Pred {
                    kind: Kind::Input,
                    span: name.span,
                    params: lower_params(params),
                    promise: Promise::None,
                    clauses: vec![],
                };
                program.preds.insert(name.text.clone(), pred);
            }
            Decl::Fact { header, .. } | Decl::Rule { header, .. } => {
                let mut params = lower_params(&header.params);
                let mut promise = Promise::None;
                if let Some(r) = &header.result {
                    params.push(Var { name: "result".into(), ty: lower_type(&r.ty) });
                    promise = if r.partial { Promise::AtMostOne } else { Promise::ExactlyOne };
                }
                let kind = if matches!(decl, Decl::Fact { .. }) { Kind::Fact } else { Kind::Rule };
                let pred = Pred { kind, span: header.name.span, params, promise, clauses: vec![] };
                program.preds.insert(header.name.text.clone(), pred);
            }
            Decl::Given { .. } | Decl::Law { .. } => {}
        }
    }
    for decl in &source.decls {
        let mut lw = Lowerer::new(&mut program, types);
        match decl {
            Decl::Fact { header, cases } => {
                let clauses = cases
                    .iter()
                    .map(|c| {
                        lw.reset();
                        lw.clause(String::new(), c.span(), &[], c)
                    })
                    .collect();
                program.preds.get_mut(&header.name.text).unwrap().clauses = clauses;
            }
            Decl::Rule { header, cases } => {
                let clauses = cases
                    .iter()
                    .map(|c| {
                        lw.reset();
                        let ast::Clause { premises, conclusion } = &c.clause;
                        lw.clause(c.name.text.clone(), c.name.span, premises, conclusion)
                    })
                    .collect();
                program.preds.get_mut(&header.name.text).unwrap().clauses = clauses;
            }
            Decl::Given { name, vars, clause } => {
                match lw.law(name, vars, clause, &ast::LawProof::Admitted) {
                    Ok(law) => program.givens.push(law),
                    Err(d) => diags.push(d),
                }
            }
            Decl::Law { name, vars, clause, proof } => match lw.law(name, vars, clause, proof) {
                Ok(law) => program.laws.push(law),
                Err(d) => diags.push(d),
            },
            _ => {}
        }
    }
    if diags.is_empty() { Ok(program) } else { Err(diags) }
}

/// The conditions of a query, and their variables. May add a concatenation
/// relation to the program.
pub fn lower_query(
    program: &mut Program,
    query: &[Literal],
    types: &Types,
) -> (Vec<Var>, Vec<Lit>) {
    let mut lw = Lowerer::new(program, types);
    query.iter().for_each(|l| lw.literal(l));
    // A record opened by a field access is still a variable of the query.
    let opened: Vec<(usize, Term)> = lw.subst.iter().map(|(v, t)| (*v, t.clone())).collect();
    let mut lits: Vec<Lit> =
        opened.into_iter().map(|(v, t)| Lit::Eq(Term::Var(v), lw.resolve(&t))).collect();
    lits.extend(lw.out.iter().map(|l| l.map(&|v| lw.resolve(&Term::Var(v)))));
    // Only the variables written in the query are shown.
    let named: BTreeSet<usize> = lw.names.values().copied().collect();
    let vars = lw.vars.into_iter().enumerate().map(|(i, v)| {
        let name = if named.contains(&i) { v.var.name } else { String::new() };
        Var { name, ..v.var }
    });
    (vars.collect(), lits)
}

fn lower_type(t: &ast::TypeExpr) -> Ty {
    match t {
        ast::TypeExpr::Named(n) if n.text == "Int" => Ty::Int,
        ast::TypeExpr::Named(n) if n.text == "Nat" => Ty::Nat,
        ast::TypeExpr::Named(n) => Ty::Named(n.text.clone()),
        ast::TypeExpr::List(t) => Ty::List(Box::new(lower_type(t))),
    }
}

fn lower_params(params: &[ast::Param]) -> Vec<Var> {
    params.iter().map(|p| Var { name: p.name.text.clone(), ty: lower_type(&p.ty) }).collect()
}

/// The name of the concatenation relation for lists of type `list`.
pub fn append_name(list: &Ty) -> String {
    format!("++ {list}")
}

/// `[] ++ ys = ys` and `[x, ..xs] ++ ys = [x, ..xs ++ ys]`.
fn append_pred(list: &Ty) -> Pred {
    let span = Span { line: 1, col: 1, len: 1 };
    let Ty::List(item) = list else { unreachable!("`++` applies to lists") };
    let var = |name: &str, ty: &Ty| Var { name: name.into(), ty: ty.clone() };
    let v = Term::Var;
    let cons = |x, xs| Term::Con(CONS.into(), vec![x, xs]);
    Pred {
        kind: Kind::Append,
        span,
        params: vec![var("a", list), var("b", list), var("result", list)],
        promise: Promise::ExactlyOne,
        clauses: vec![
            Clause {
                name: "empty".into(),
                span,
                vars: vec![var("ys", list)],
                head: vec![Term::Con(NIL.into(), vec![]), v(0), v(0)],
                body: vec![],
            },
            Clause {
                name: "next".into(),
                span,
                vars: vec![var("x", item), var("xs", list), var("ys", list), var("zs", list)],
                head: vec![cons(v(0), v(1)), v(2), cons(v(0), v(3))],
                body: vec![Lit::Atom(append_name(list), vec![v(1), v(2), v(3)])],
            },
        ],
    }
}

struct LocalVar {
    var: Var,
    existential: bool,
}

struct Lowerer<'a> {
    program: &'a mut Program,
    types: &'a Types,
    vars: Vec<LocalVar>,
    names: HashMap<String, usize>,
    /// Records opened by a field access.
    subst: HashMap<usize, Term>,
    /// Conditions produced so far.
    out: Vec<Lit>,
    in_conclusion: bool,
}

impl<'a> Lowerer<'a> {
    fn new(program: &'a mut Program, types: &'a Types) -> Self {
        Lowerer {
            program,
            types,
            vars: vec![],
            names: HashMap::new(),
            subst: HashMap::new(),
            out: vec![],
            in_conclusion: false,
        }
    }

    fn reset(&mut self) {
        self.vars.clear();
        self.names.clear();
        self.subst.clear();
        self.out.clear();
    }

    fn fresh(&mut self, name: &str, ty: Ty, existential: bool) -> Term {
        self.vars.push(LocalVar { var: Var { name: name.into(), ty }, existential });
        Term::Var(self.vars.len() - 1)
    }

    fn temp(&mut self, ty: &Ty) -> Term {
        self.fresh("", ty.clone(), self.in_conclusion)
    }

    /// Applies the opened records.
    fn resolve(&self, t: &Term) -> Term {
        t.map(&|v| match self.subst.get(&v) {
            Some(t) => self.resolve(t),
            None => Term::Var(v),
        })
    }

    /// The value of an expression where a value of type `expected` is needed. An
    /// integer used as a natural number gets a second name, of type `Nat`: this
    /// is what says that it is at least 0.
    fn term_as(&mut self, e: &ast::Expr, expected: &Ty) -> Term {
        if *expected != Ty::Nat || matches!(e.kind, ExprKind::Int(_) | ExprKind::Wildcard) {
            return self.term(e);
        }
        if !is_arithmetic(e) && *self.types.of(e) == Ty::Nat {
            return self.term(e);
        }
        let value = self.expr(e);
        let result = self.temp(&Ty::Nat);
        self.out.push(Lit::Cmp(Cmp::Eq, Expr::Term(result.clone()), value));
        result
    }

    fn term(&mut self, e: &ast::Expr) -> Term {
        let ty = self.types.of(e).clone();
        match &e.kind {
            ExprKind::Int(n) => Term::Int((*n).into()),
            ExprKind::Wildcard => self.temp(&ty),
            ExprKind::Var(name) => {
                if let Some(v) = self.names.get(name) {
                    return Term::Var(*v);
                }
                let v = self.fresh(name, ty, false);
                self.names.insert(name.clone(), self.vars.len() - 1);
                v
            }
            ExprKind::Constructor(c) => Term::Con(c.clone(), vec![]),
            ExprKind::Record(fields) => {
                let (name, declared) = self.record(&ty);
                let types: HashMap<&str, &Ty> =
                    declared.iter().map(|(f, t)| (f.as_str(), t)).collect();
                let values: HashMap<&str, Term> = fields
                    .iter()
                    .map(|(n, e)| (n.text.as_str(), self.term_as(e, types[n.text.as_str()])))
                    .collect();
                Term::Con(name, declared.iter().map(|(f, _)| values[f.as_str()].clone()).collect())
            }
            ExprKind::Field(record, field) => {
                let (name, declared) = self.record(self.types.of(record));
                let t = self.term(record);
                let args = match self.resolve(&t) {
                    Term::Var(v) => {
                        let owner = self.vars[v].var.name.clone();
                        let existential = self.vars[v].existential;
                        let args: Vec<Term> = declared
                            .iter()
                            .map(|(f, ty)| {
                                let name = if owner.is_empty() {
                                    f.clone()
                                } else {
                                    format!("{owner}_{f}")
                                };
                                self.fresh(&name, ty.clone(), existential)
                            })
                            .collect();
                        self.subst.insert(v, Term::Con(name, args.clone()));
                        args
                    }
                    Term::Con(_, args) => args,
                    Term::Int(_) => unreachable!("the type checker rejects fields of integers"),
                };
                args[declared.iter().position(|(f, _)| *f == field.text).unwrap()].clone()
            }
            ExprKind::List(items, rest) => {
                let Ty::List(item) = &ty else { unreachable!("checked by `types`") };
                let items: Vec<Term> = items.iter().map(|i| self.term_as(i, item)).collect();
                let end = match rest {
                    Some(r) => self.term(r),
                    None => Term::Con(NIL.into(), vec![]),
                };
                items.into_iter().rev().fold(end, |rest, i| Term::Con(CONS.into(), vec![i, rest]))
            }
            ExprKind::Binary(BinOp::Concat, ..) | ExprKind::Call(_) => {
                let (name, mut args) = self.call(e);
                let result = self.temp(&ty);
                args.push(result.clone());
                self.out.push(Lit::Atom(name, args));
                result
            }
            ExprKind::Binary(..) => {
                let value = self.expr(e);
                let result = self.temp(&Ty::Int);
                self.out.push(Lit::Cmp(Cmp::Eq, Expr::Term(result.clone()), value));
                result
            }
        }
    }

    fn record(&self, ty: &Ty) -> (String, Vec<(String, Ty)>) {
        if let Ty::Named(n) = ty
            && let Some(TypeDef::Record(fields)) = self.program.types.get(n)
        {
            return (n.clone(), fields.clone());
        }
        unreachable!("the type checker accepts fields of records only")
    }

    /// An arithmetic expression keeps its shape.
    fn expr(&mut self, e: &ast::Expr) -> Expr {
        if let ExprKind::Binary(op, l, r) = &e.kind {
            let op = match op {
                BinOp::Add => Arith::Add,
                BinOp::Sub => Arith::Sub,
                BinOp::Mul => Arith::Mul,
                BinOp::Concat => return Expr::Term(self.term(e)),
            };
            return Expr::Bin(op, Box::new(self.expr(l)), Box::new(self.expr(r)));
        }
        Expr::Term(self.term(e))
    }

    /// The relation and the arguments of a call, without its result.
    fn call(&mut self, e: &ast::Expr) -> (String, Vec<Term>) {
        match &e.kind {
            ExprKind::Call(a) => (a.name.text.clone(), self.terms(a)),
            ExprKind::Binary(BinOp::Concat, l, r) => {
                let ty = self.types.of(e);
                let name = append_name(ty);
                self.program.preds.entry(name.clone()).or_insert_with(|| append_pred(ty));
                (name, vec![self.term(l), self.term(r)])
            }
            _ => unreachable!("not a call"),
        }
    }

    /// The arguments of a call.
    fn terms(&mut self, a: &ast::Atom) -> Vec<Term> {
        let params = &self.program.preds[&a.name.text].params;
        let types: Vec<Ty> = params.iter().map(|p| p.ty.clone()).collect();
        a.args.iter().zip(&types).map(|(e, ty)| self.term_as(e, ty)).collect()
    }

    fn literal(&mut self, l: &Literal) {
        match l {
            Literal::Atom(a) => {
                let args = self.terms(a);
                self.out.push(Lit::Atom(a.name.text.clone(), args));
            }
            Literal::Not(a) => {
                let args = self.terms(a);
                self.out.push(Lit::Not(a.name.text.clone(), args));
            }
            Literal::Compare { op, left, right, .. } => self.compare(*op, left, right),
        }
    }

    fn compare(&mut self, op: CmpOp, left: &ast::Expr, right: &ast::Expr) {
        let ty = self.types.of(left).clone();
        // `f(x) = y` is directly `f(x, y)`. The conclusion of a law keeps the
        // two steps, which leaves the value of `y` to arithmetic.
        if op == CmpOp::Eq && !self.in_conclusion {
            let (call, value) = if is_call(left) { (left, right) } else { (right, left) };
            if is_call(call) && !is_arithmetic(value) {
                let (name, mut args) = self.call(call);
                let result = self.types.of(call).clone();
                args.push(self.term_as(value, &result));
                self.out.push(Lit::Atom(name, args));
                return;
            }
        }
        let lit = if ty.is_integer() {
            let op = match op {
                CmpOp::Eq => Cmp::Eq,
                CmpOp::Ne => Cmp::Ne,
                CmpOp::Lt => Cmp::Lt,
                CmpOp::Le => Cmp::Le,
                CmpOp::Gt => Cmp::Gt,
                CmpOp::Ge => Cmp::Ge,
            };
            Lit::Cmp(op, self.expr(left), self.expr(right))
        } else {
            let (l, r) = (self.term(left), self.term(right));
            if op == CmpOp::Eq { Lit::Eq(l, r) } else { Lit::Ne(l, r) }
        };
        self.out.push(lit);
    }

    fn clause(
        &mut self,
        name: String,
        span: Span,
        premises: &[Literal],
        conclusion: &Literal,
    ) -> Clause {
        premises.iter().for_each(|p| self.literal(p));
        let mut head;
        match conclusion {
            Literal::Compare { left, right, .. } => {
                let ExprKind::Call(a) = &left.kind else { unreachable!("checked by `types`") };
                head = self.terms(a);
                let result = self.types.of(left).clone();
                head.push(self.term_as(right, &result));
            }
            Literal::Atom(a) | Literal::Not(a) => head = self.terms(a),
        }
        let head: Vec<Term> = head.iter().map(|t| self.resolve(t)).collect();
        let body: Vec<Lit> =
            self.out.iter().map(|l| l.map(&|v| self.resolve(&Term::Var(v)))).collect();
        let mut used = BTreeSet::new();
        head.iter().for_each(|t| t.vars(&mut used));
        body.iter().for_each(|l| l.vars(&mut used));
        let (index, vars) = self.renumber(&used);
        let f = |v: usize| Term::Var(index[&v]);
        Clause {
            name,
            span,
            vars,
            head: head.iter().map(|t| t.map(&f)).collect(),
            body: body.iter().map(|l| l.map(&f)).collect(),
        }
    }

    /// Numbers the variables in use from 0.
    fn renumber(&self, used: &BTreeSet<usize>) -> (BTreeMap<usize, usize>, Vec<Var>) {
        let index = used.iter().enumerate().map(|(i, v)| (*v, i)).collect();
        (index, used.iter().map(|v| self.vars[*v].var.clone()).collect())
    }

    fn law(
        &mut self,
        name: &ast::Name,
        vars: &[ast::Name],
        clause: &ast::Clause,
        proof: &ast::LawProof,
    ) -> Result<Law, Diag> {
        clause.premises.iter().for_each(|p| self.literal(p));
        let mut hyps = self.out.len();
        self.in_conclusion = true;
        self.literal(&clause.conclusion);
        let mut goals = self.out.len();
        if let ast::LawProof::Split(l) = proof {
            self.in_conclusion = false;
            self.literal(l);
            if self.out.len() != goals + 1 {
                return Err(Diag::new(l.span(), format!("law {}: `split` needs a simple condition", name.text))
                    .help("a condition with a call is not a yes or no question: the call may have no result"));
            }
        }
        let mut lits: Vec<Lit> =
            self.out.iter().map(|l| l.map(&|v| self.resolve(&Term::Var(v)))).collect();
        // A field access has replaced the record by its fields: name it again.
        if let ast::LawProof::Induction(v) = proof
            && let Some(id) = self.names.get(&v.text)
            && self.subst.contains_key(id)
        {
            lits.insert(0, Lit::Eq(Term::Var(*id), self.resolve(&Term::Var(*id))));
            (hyps, goals) = (hyps + 1, goals + 1);
        }
        let (mut universal, mut existential) = (BTreeSet::new(), BTreeSet::new());
        for v in lits.iter().flat_map(|l| l.var_set()) {
            if self.vars[v].existential {
                existential.insert(v)
            } else {
                universal.insert(v)
            };
        }
        let (mut index, uvars) = self.renumber(&universal);
        let (eindex, evars) = self.renumber(&existential);
        index.extend(eindex.into_iter().map(|(v, i)| (v, i + uvars.len())));
        let lits: Vec<Lit> = lits.iter().map(|l| l.map(&|v| Term::Var(index[&v]))).collect();
        let tactic = match proof {
            ast::LawProof::Admitted => None,
            ast::LawProof::Auto => Some(Tactic::Auto),
            ast::LawProof::Split(_) => Some(Tactic::Split(lits[goals].clone())),
            ast::LawProof::Induction(v) => {
                let declared = vars.iter().find(|n| n.text == v.text).expect("checked by `types`");
                let id = self.names[&declared.text];
                if !self.program.is_inductive(&self.vars[id].var.ty) {
                    return Err(Diag::new(
                        v.span,
                        format!(
                            "law {}: no smaller value can be found inside `{}`",
                            name.text, v.text
                        ),
                    )
                    .help("induction works on lists and on recursive records; use `split` for the other types"));
                }
                Some(Tactic::Induction(index[&id]))
            }
        };
        Ok(Law {
            name: name.text.clone(),
            span: name.span,
            statement: Statement {
                vars: uvars,
                hyps: lits[..hyps].to_vec(),
                ex: evars,
                goals: lits[hyps..goals].to_vec(),
            },
            tactic,
        })
    }
}

fn is_call(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Call(_) | ExprKind::Binary(BinOp::Concat, ..))
}

fn is_arithmetic(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, ..))
}
