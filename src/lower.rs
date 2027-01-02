//! Translation of a checked program to the core language.
//!
//! A nested call becomes a condition on a new variable. In a conclusion, that
//! variable is existential: `f(x) <= 5` means "`f(x)` has a result, and it is
//! at most 5".

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ast::{self, BinOp, CmpOp, Decl, ExprKind, Half, Literal};
use crate::core::*;
use crate::data::Value;
use crate::diag::{Diag, Span};
use crate::types::Types;

/// The only error left is a record of plain values that breaks a condition of its type.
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
                    ast::TypeDef::Variants(vs) => TypeDef::Enum(
                        vs.iter()
                            .map(|v| (v.name.text.clone(), v.value.as_ref().map(lower_type)))
                            .collect(),
                    ),
                    ast::TypeDef::Record(r) => TypeDef::Record(Record {
                        span: name.span,
                        fields: lower_params(&r.fields)
                            .into_iter()
                            .map(|v| (v.name, v.ty))
                            .collect(),
                        conditions: vec![],
                    }),
                };
                program.types.insert(name.text.clone(), def);
            }
            Decl::Input { name, params } => {
                let pred = Pred {
                    kind: Kind::Input,
                    span: name.span,
                    params: lower_params(params),
                    promise: Promise::None,
                    conditions: vec![],
                    clauses: vec![],
                };
                program.preds.insert(name.text.clone(), pred);
            }
            Decl::Fact { header, .. } | Decl::Rule { header, .. } => {
                let mut params = lower_params(&header.params);
                let mut promise = Promise::None;
                if let Some(r) = &header.result {
                    let ty = lower_type(&r.ty);
                    if let (Some(r), Ty::Named(name)) = (&r.record, &ty) {
                        let fields = lower_params(&r.fields).into_iter();
                        let fields = fields.map(|v| (v.name, v.ty)).collect();
                        let def = TypeDef::Record(Record {
                            span: header.name.span,
                            fields,
                            conditions: vec![],
                        });
                        program.types.insert(name.clone(), def);
                    }
                    params.push(Var { name: "result".into(), ty });
                    promise = if r.partial { Promise::AtMostOne } else { Promise::ExactlyOne };
                }
                let kind = if matches!(decl, Decl::Fact { .. }) { Kind::Fact } else { Kind::Rule };
                let (span, conditions, clauses) = (header.name.span, vec![], vec![]);
                let pred = Pred { kind, span, params, promise, conditions, clauses };
                program.preds.insert(header.name.text.clone(), pred);
            }
            Decl::Given { .. } | Decl::Law { .. } | Decl::Action { .. } | Decl::Promise { .. } => {}
        }
    }
    for decl in &source.decls {
        match decl {
            Decl::Type { name, def: ast::TypeDef::Record(r) } => {
                let found = conditions(&mut program, types, &[], r);
                let def = program.types.get_mut(&name.text);
                let Some(TypeDef::Record(def)) = def else { unreachable!("added above") };
                def.conditions = found;
            }
            Decl::Rule { header, .. } | Decl::Fact { header, .. } => {
                let Some(r) = header.result.as_ref().and_then(|r| r.record.as_ref()) else {
                    continue;
                };
                let found = conditions(&mut program, types, &header.params, r);
                // Those about the fields alone belong to the type, and the others to the rule.
                let n = header.params.len();
                let uses = |c: &Condition| c.lit.var_set().iter().any(|v| *v < n);
                let (rule, mut own): (Vec<_>, Vec<_>) = found.into_iter().partition(uses);
                own.iter_mut().for_each(|c| c.lit = c.lit.map(&|v| Term::Var(v - n)));
                let name = result_type(&header.name.text);
                let Some(TypeDef::Record(def)) = program.types.get_mut(&name) else {
                    unreachable!("added above")
                };
                def.conditions = own;
                program.preds.get_mut(&header.name.text).unwrap().conditions = rule;
            }
            _ => {}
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
                diags.append(&mut lw.diags);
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
                diags.append(&mut lw.diags);
                program.preds.get_mut(&header.name.text).unwrap().clauses = clauses;
            }
            Decl::Given { name, vars, clause } => {
                let law = lw.law(name, vars, clause, &ast::LawProof::Admitted);
                diags.append(&mut lw.diags);
                program.givens.push(law);
            }
            Decl::Law { name, vars, clause, proof } => {
                let law = lw.law(name, vars, clause, proof);
                diags.append(&mut lw.diags);
                program.laws.push(law);
            }
            Decl::Promise { rule, half, proof } => {
                let law = promise(&program, rule, *half, proof);
                program.laws.push(law);
            }
            _ => {}
        }
    }
    program.add_types();
    if diags.is_empty() { Ok(program) } else { Err(diags) }
}

/// The conditions of a record, where the variables are these parameters, then its fields.
fn conditions(
    program: &mut Program,
    types: &Types,
    params: &[ast::Param],
    record: &ast::Record,
) -> Vec<Condition> {
    let condition = |p: &ast::ProofMember| {
        let mut lw = Lowerer::new(program, types);
        for (i, v) in
            lower_params(params).into_iter().chain(lower_params(&record.fields)).enumerate()
        {
            lw.names.insert(v.name.clone(), i);
            lw.vars.push(LocalVar { var: v, existential: false });
        }
        lw.literal(&p.condition);
        let lit = lw.out.pop().expect("a comparison gives one condition");
        Condition { name: p.name.text.clone(), lit }
    };
    record.proofs.iter().map(condition).collect()
}

/// The two results of a rule that must be equal, in `law f is unique`.
pub const RESULTS: [&str; 2] = ["first", "second"];

fn promise(program: &Program, rule: &ast::Name, half: Half, proof: &ast::LawProof) -> Law {
    let pred = &program.preds[&rule.text];
    let n = pred.inputs();
    let mut header: Vec<(String, Term)> =
        pred.params[..n].iter().enumerate().map(|(i, p)| (p.name.clone(), Term::Var(i))).collect();
    let statement = match half {
        Half::Defined => totality(program, &rule.text),
        Half::Unique => {
            // A parameter of the same name wins: it is the one that the user sees.
            for (i, result) in RESULTS.iter().enumerate() {
                if !header.iter().any(|(name, _)| name == result) {
                    header.push((result.to_string(), Term::Var(n + i)));
                }
            }
            uniqueness(program, &rule.text)
        }
    };
    Law {
        name: half.law(&rule.text),
        span: rule.span,
        statement,
        header,
        proof: proof.clone(),
        promise: Some((rule.text.clone(), half)),
    }
}

/// The conditions of a query, and their variables. May add a concatenation relation to the
/// program, and the relations of some types.
pub fn lower_query(
    program: &mut Program,
    query: &[Literal],
    types: &Types,
) -> Result<(Vec<Var>, Vec<Lit>), Vec<Diag>> {
    let mut lw = Lowerer::new(program, types);
    query.iter().for_each(|l| lw.literal(l));
    if !lw.diags.is_empty() {
        return Err(lw.diags);
    }
    // A record opened by a field access is still a variable of the query.
    let opened: Vec<(usize, Term)> = lw.subst.iter().map(|(v, t)| (*v, t.clone())).collect();
    let mut lits: Vec<Lit> =
        opened.into_iter().map(|(v, t)| Lit::Eq(Term::Var(v), lw.resolve(&t))).collect();
    lits.extend(lw.out.iter().chain(&lw.facts).map(|l| l.map(&|v| lw.resolve(&Term::Var(v)))));
    // Only the variables written in the query are shown.
    let named: BTreeSet<usize> = lw.names.values().copied().collect();
    let vars = lw.vars.into_iter().enumerate().map(|(i, v)| {
        let name = if named.contains(&i) { v.var.name } else { String::new() };
        Var { name, ..v.var }
    });
    let vars: Vec<Var> = vars.collect();
    vars.iter().for_each(|v| program.add_type(&v.ty));
    program.add_types();
    Ok((vars, lits))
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
fn append_pred(program: &Program, list: &Ty) -> Pred {
    let span = Span { line: 1, col: 1, len: 1 };
    let Ty::List(item) = list else { unreachable!("`++` applies to lists") };
    let var = |name: &str, ty: &Ty| Var { name: name.into(), ty: ty.clone() };
    let v = Term::Var;
    let cons = |x, xs| Term::Con(CONS.into(), vec![x, xs]);
    let case = |name: &str, vars: Vec<Var>, head, body| Clause {
        name: name.into(),
        span,
        types: program.conditions(&vars, 0),
        kept: vec![],
        vars,
        head,
        body,
    };
    Pred {
        kind: Kind::Append,
        span,
        params: vec![var("a", list), var("b", list), var("result", list)],
        promise: Promise::ExactlyOne,
        conditions: vec![],
        clauses: vec![
            case(
                "empty",
                vec![var("ys", list)],
                vec![Term::Con(NIL.into(), vec![]), v(0), v(0)],
                vec![],
            ),
            case(
                "next",
                vec![var("x", item), var("xs", list), var("ys", list), var("zs", list)],
                vec![cons(v(0), v(1)), v(2), cons(v(0), v(3))],
                vec![Lit::Atom(append_name(list), vec![v(1), v(2), v(3)])],
            ),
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
    /// What the types of the opened records say.
    facts: Vec<Lit>,
    /// What says that the result of a rule has its type, with a name for each condition.
    kept: Vec<(String, Lit)>,
    in_conclusion: bool,
    in_result: bool,
    diags: Vec<Diag>,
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
            facts: vec![],
            kept: vec![],
            in_conclusion: false,
            in_result: false,
            diags: vec![],
        }
    }

    fn reset(&mut self) {
        self.vars.clear();
        self.names.clear();
        self.subst.clear();
        self.out.clear();
        self.facts.clear();
        self.kept.clear();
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

    /// The value of an expression where a value of type `expected` is needed. When its type
    /// is wider, this adds the condition that is missing. An integer used as a natural number
    /// gets a second name, of type `Nat`: this is what says that it is at least 0.
    fn term_as(&mut self, e: &ast::Expr, expected: &Ty) -> Term {
        if *expected != Ty::Nat {
            let found = self.types.of(e).clone();
            let t = self.term(e);
            if !found.is_included(expected)
                && let Some(l) = self.program.condition(expected, t.clone())
            {
                self.need(&format!("`{expected}`"), l);
            }
            return t;
        }
        if matches!(e.kind, ExprKind::Int(_) | ExprKind::Wildcard) {
            return self.term(e);
        }
        if !is_arithmetic(e) && *self.types.of(e) == Ty::Nat {
            return self.term(e);
        }
        let value = self.expr(e);
        if self.in_result {
            // Its type has to be proved, so it is not that of a variable.
            let result = match value {
                Expr::Term(t) => t,
                value => {
                    let result = self.temp(&Ty::Int);
                    self.out.push(Lit::Cmp(Cmp::Eq, Expr::Term(result.clone()), value));
                    result
                }
            };
            let natural = self.program.condition(&Ty::Nat, result.clone());
            self.need("`Nat`", natural.expect("`Nat` has a condition"));
            return result;
        }
        let result = self.temp(&Ty::Nat);
        self.out.push(Lit::Cmp(Cmp::Eq, Expr::Term(result.clone()), value));
        result
    }

    /// A condition on a value that is used or given here.
    fn need(&mut self, name: &str, l: Lit) {
        if self.in_result {
            self.kept.push((name.into(), l));
        } else {
            self.out.push(l);
        }
    }

    /// The fields of a record. When it is a variable, it is replaced by a record of variables.
    fn open(&mut self, t: &Term, ty: &Ty) -> Vec<Term> {
        let (name, declared) = self.record(ty);
        let v = match self.resolve(t) {
            Term::Var(v) => v,
            Term::Con(_, args) => return args,
            Term::Int(_) => unreachable!("the type checker rejects fields of integers"),
        };
        let owner = self.vars[v].var.name.clone();
        let existential = self.vars[v].existential;
        let args: Vec<Term> = declared
            .iter()
            .map(|(f, ty)| {
                let name = if owner.is_empty() { f.clone() } else { format!("{owner}_{f}") };
                self.fresh(&name, ty.clone(), existential)
            })
            .collect();
        let value = |v: usize| args[v].clone();
        self.facts.extend(self.program.conditions_on(&name).iter().map(|c| c.lit.map(&value)));
        self.subst.insert(v, Term::Con(name, args.clone()));
        args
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
            ExprKind::Constructor(c, value) => {
                let value = value.as_deref().map(|v| {
                    let (_, ty) = self.program.choice(c).expect("checked by `types`");
                    let ty = ty.expect("checked by `types`").clone();
                    self.term_as(v, &ty)
                });
                Term::Con(c.clone(), value.into_iter().collect())
            }
            ExprKind::Symbol(s) => Value::Symbol(s.clone()).term(),
            ExprKind::Record(fields) => {
                let (name, declared) = self.record(&ty);
                let types: HashMap<&str, &Ty> =
                    declared.iter().map(|(f, t)| (f.as_str(), t)).collect();
                let values: HashMap<&str, Term> = fields
                    .iter()
                    .map(|(n, e)| (n.text.as_str(), self.term_as(e, types[n.text.as_str()])))
                    .collect();
                let args: Vec<Term> =
                    declared.iter().map(|(f, _)| values[f.as_str()].clone()).collect();
                let value = |v: usize| self.resolve(&args[v]);
                let all = self.program.conditions_on(&name).iter();
                let all: Vec<Condition> = all
                    .map(|c| Condition { name: c.name.clone(), lit: c.lit.map(&value) })
                    .collect();
                for c in all {
                    self.member(&name, c, e.span);
                }
                Term::Con(name, args)
            }
            ExprKind::Field(record, field) => {
                let ty = self.types.of(record).clone();
                let (_, declared) = self.record(&ty);
                let t = self.term(record);
                let args = self.open(&t, &ty);
                args[declared.iter().position(|(f, _)| *f == field.text).unwrap()].clone()
            }
            ExprKind::List(items, rest) => {
                let Ty::List(item) = &ty else { unreachable!("checked by `types`") };
                let items: Vec<Term> = items.iter().map(|i| self.term_as(i, item)).collect();
                let end = match rest {
                    Some(r) => self.term_as(r, &ty),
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

    /// A condition of the record that is built here.
    fn member(&mut self, ty: &str, c: Condition, span: Span) {
        let name = format!("{}.{}", ty.trim_end_matches(".result"), c.name);
        match c.lit.is_true() {
            Some(true) => {}
            Some(false) => {
                let shown = self.program.show_lit(&c.lit, &|_| String::new());
                let message = format!("this breaks the condition `{name}`: `{shown}` is false");
                self.diags.push(Diag::new(span, message));
            }
            None if c.lit.var_set().is_empty() => {
                let message = format!("the condition `{name}` needs numbers that are too large");
                self.diags.push(Diag::new(span, message));
            }
            None => self.need(&format!("`{name}`"), c.lit),
        }
    }

    fn record(&self, ty: &Ty) -> (String, Vec<(String, Ty)>) {
        if let Ty::Named(n) = ty
            && let Some(TypeDef::Record(Record { fields, .. })) = self.program.types.get(n)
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
        // The arguments of a call are not part of the result.
        let in_result = std::mem::replace(&mut self.in_result, false);
        let call = self.call_inside(e);
        self.in_result = in_result;
        call
    }

    fn call_inside(&mut self, e: &ast::Expr) -> (String, Vec<Term>) {
        match &e.kind {
            ExprKind::Call(a) => (a.name.text.clone(), self.terms(a)),
            ExprKind::Binary(BinOp::Concat, l, r) => {
                let ty = self.types.of(e).clone();
                let name = append_name(&ty);
                if !self.program.preds.contains_key(&name) {
                    let pred = append_pred(self.program, &ty);
                    self.program.preds.insert(name.clone(), pred);
                }
                (name, vec![self.term_as(l, &ty), self.term_as(r, &ty)])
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
                self.in_result = true;
                let value = self.term_as(right, &result);
                let conditions = self.program.preds[&a.name.text].conditions.clone();
                if !conditions.is_empty() {
                    let fields = self.open(&value, &result);
                    let all: Vec<Term> = head.iter().chain(&fields).cloned().collect();
                    for Condition { name, lit } in conditions {
                        let lit = lit.map(&|v| self.resolve(&all[v]));
                        self.member(&a.name.text, Condition { name, lit }, right.span);
                    }
                }
                self.in_result = false;
                head.push(value);
            }
            Literal::Atom(a) | Literal::Not(a) => head = self.terms(a),
        }
        let head: Vec<Term> = head.iter().map(|t| self.resolve(t)).collect();
        let resolve = |l: &Lit| l.map(&|v| self.resolve(&Term::Var(v)));
        let body: Vec<Lit> = self.out.iter().map(resolve).collect();
        let facts: Vec<Lit> = self.facts.iter().map(resolve).collect();
        let kept: Vec<Lit> = self.kept.iter().map(|(_, l)| resolve(l)).collect();
        let mut used = BTreeSet::new();
        head.iter().for_each(|t| t.vars(&mut used));
        body.iter().chain(&facts).for_each(|l| l.vars(&mut used));
        let (index, vars) = self.renumber(&used);
        let f = |v: usize| Term::Var(index[&v]);
        let mut types = self.program.conditions(&vars, 0);
        types.extend(facts.iter().chain(&kept).map(|l| l.map(&f)));
        Clause {
            name,
            span,
            types,
            kept: self.kept.iter().map(|(name, _)| name.clone()).collect(),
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
    ) -> Law {
        clause.premises.iter().for_each(|p| self.literal(p));
        let mut hyps = self.out.len();
        self.in_conclusion = true;
        self.literal(&clause.conclusion);
        let mut lits: Vec<Lit> =
            self.out.iter().map(|l| l.map(&|v| self.resolve(&Term::Var(v)))).collect();
        // A field access has replaced the record by its fields: name it again.
        if let ast::LawProof::Script(ast::Script { tactics, .. }) = proof
            && let ast::TacticKind::Induction(e) = &tactics[0].kind
            && let ExprKind::Var(v) = &e.kind
            && let Some(id) = self.names.get(v)
            && self.subst.contains_key(id)
        {
            lits.insert(0, Lit::Eq(Term::Var(*id), self.resolve(&Term::Var(*id))));
            hyps += 1;
        }
        let facts: Vec<Lit> =
            self.facts.iter().map(|l| l.map(&|v| self.resolve(&Term::Var(v)))).collect();
        let (mut universal, mut existential) = (BTreeSet::new(), BTreeSet::new());
        for v in lits.iter().chain(&facts).flat_map(|l| l.var_set()) {
            if self.vars[v].existential {
                existential.insert(v)
            } else {
                universal.insert(v)
            };
        }
        let (mut index, uvars) = self.renumber(&universal);
        let (eindex, evars) = self.renumber(&existential);
        index.extend(eindex.into_iter().map(|(v, i)| (v, i + uvars.len())));
        let renamed = |l: &Lit| l.map(&|v| Term::Var(index[&v]));
        let lits: Vec<Lit> = lits.iter().map(renamed).collect();
        let (unknown, known): (Vec<Lit>, Vec<Lit>) = (facts.iter().map(renamed))
            .partition(|l| l.var_set().iter().any(|v| *v >= uvars.len()));
        let header = vars
            .iter()
            .map(|n| {
                let id = self.names[&n.text];
                let value = match index.get(&id) {
                    Some(i) => Term::Var(*i),
                    None => self
                        .resolve(&Term::Var(id))
                        .map(&|v| Term::Var(index.get(&v).copied().unwrap_or(UNUSED + v))),
                };
                (n.text.clone(), value)
            })
            .collect();
        let (hyps, goals) = (lits[..hyps].to_vec(), lits[hyps..].to_vec());
        let mut statement = Statement::new(self.program, uvars, hyps, evars, goals);
        statement.types.extend(known);
        statement.ex_types.extend(unknown);
        Law {
            name: name.text.clone(),
            span: name.span,
            statement,
            header,
            proof: proof.clone(),
            promise: None,
        }
    }
}

fn is_call(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Call(_) | ExprKind::Binary(BinOp::Concat, ..))
}

fn is_arithmetic(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, ..))
}
