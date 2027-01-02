//! The proof kernel. Only this module can build a `Theorem`.
//!
//! A proof is a tree of `Step`s. `Sequent::step` is the only definition of what
//! a step does: it checks the step and returns what remains to be proved. The
//! search calls it to explore, and `Kernel::prove` calls it again on the
//! finished proof. The kernel never calls the search.
//!
//! Soundness rests on the meaning of programs given in `docs/semantics.md`: one
//! intended model, where each relation is the least one closed under its
//! clauses. A sequent is valid when, for every well-typed value of its free
//! variables that satisfies the hypotheses, the goal holds in that model.
//!
//! The kernel only knows the shape of a type. What a type says besides, such as `n >= 0` for a
//! `Nat`, is an ordinary literal of the program and of each statement.

pub mod arith;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use crate::core::*;
use arith::{Certificate, is_absurd};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TheoremId(usize);

/// A statement accepted by the kernel.
#[derive(Debug, Clone)]
pub struct Theorem {
    name: String,
    statement: Statement,
    /// The admitted laws it depends on.
    admitted: BTreeSet<String>,
}

impl Theorem {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn statement(&self) -> &Statement {
        &self.statement
    }

    pub fn admitted(&self) -> &BTreeSet<String> {
        &self.admitted
    }
}

/// Where a general statement comes from.
#[derive(Debug, Clone, PartialEq)]
pub enum Source {
    /// A case of a relation, read as `body -> head`.
    Clause(String, usize),
    Theorem(TheoremId),
    /// The statement being proved, for something strictly smaller. For
    /// `Measure::Int`, the evidence shows `t >= 0` then `t < bound`, where `t` is
    /// the new value; for the others, there is none to give.
    Induction(Vec<Evidence>),
}

/// What gets smaller in an induction. None of these can decrease for ever.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Measure {
    /// The size of a variable: the new value is a strict part of it.
    Data(usize),
    /// An integer variable, going down but never below 0.
    Int(usize),
    /// The height of the derivation of a premise: the new one comes from inside.
    Derivation(usize),
}

/// How a hypothesis compares with the derivation that an induction is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mark {
    /// It is this derivation.
    Upto,
    /// It is strictly inside.
    Below,
}

/// Why a literal holds.
#[derive(Debug, Clone, PartialEq)]
pub enum Evidence {
    /// It is a hypothesis.
    Hyp(usize),
    /// `t = t`
    Same,
    /// `a != b` where no value of the variables makes the two equal.
    Clash,
    /// A comparison whose opposite is absurd. The opposite of `a = b` has two
    /// parts, `a < b` then `a > b`; the others have one.
    Arithmetic(Vec<Certificate>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    /// Proves the goal: a value for each existential variable, and evidence for
    /// each literal, those that come from the types last.
    Exact { witness: Vec<Term>, evidence: Vec<Evidence> },
    /// Adds the conclusion of an instance of a general statement. There is evidence for each
    /// hypothesis, those that come from the types first.
    Use { source: Source, instance: Vec<Term>, evidence: Vec<Evidence> },
    /// Which case produced this hypothesis?
    Unfold(usize),
    /// Which constructor built this variable?
    Cases(usize),
    /// The literal, then its opposite.
    Split(Lit),
    /// Names the value of an arithmetic expression.
    Let(Expr),
    /// Adds a consequence of the hypotheses.
    Note(Lit, Evidence),
    /// Uses a hypothesis `a = b` between values that are not integers.
    Equate(usize),
    /// Replaces an integer variable by an equal variable or number.
    Replace { var: usize, value: Term, evidence: Evidence },
    /// From a hypothesis `a != b` on integers: `a < b`, then `a > b`.
    Unequal(usize),
    /// Two opposite hypotheses, the positive one first.
    Contradiction(usize, usize),
    /// A hypothesis `t != t`.
    Irreflexive(usize),
    /// The arithmetic hypotheses have no solution.
    Absurd(Certificate),
    /// First step only: allows `Source::Induction`.
    Induction(Measure),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Proof {
    pub step: Step,
    pub children: Vec<Proof>,
}

#[derive(Debug, Clone)]
struct InductionHyp {
    statement: Rc<Statement>,
    measure: Measure,
    /// The present value of the variable. Not used for a derivation.
    bound: Term,
}

/// What remains to be proved at one point of a proof. Hypotheses keep their
/// index: they are never removed, only added or rewritten.
#[derive(Debug, Clone)]
pub struct Sequent {
    /// `None` for the existential variables of the goal.
    vars: Vec<Option<Ty>>,
    hyps: Vec<Lit>,
    /// Only for the hypotheses about which something is known.
    marks: BTreeMap<usize, Mark>,
    ex: Vec<(usize, Ty)>,
    goals: Vec<Lit>,
    /// More goals: what the types of `ex` say about them.
    ex_types: Vec<Lit>,
    induction: Option<InductionHyp>,
    /// The whole statement, as long as no step has been taken.
    root: Option<Rc<Statement>>,
}

type Res<T> = Result<T, &'static str>;

impl Sequent {
    fn new(s: &Statement) -> Sequent {
        let free = s.vars.iter().map(|v| Some(v.ty.shape()));
        Sequent {
            vars: free.chain(s.ex.iter().map(|_| None)).collect(),
            hyps: s.all_hyps(),
            marks: BTreeMap::new(),
            ex: (s.vars.len()..).zip(&s.ex).map(|(i, v)| (i, v.ty.shape())).collect(),
            goals: s.goals.clone(),
            ex_types: s.ex_types.clone(),
            induction: None,
            root: Some(Rc::new(s.clone())),
        }
    }

    pub fn hyps(&self) -> &[Lit] {
        &self.hyps
    }

    pub fn goals(&self) -> &[Lit] {
        &self.goals
    }

    /// What the types say about the existential variables. These are goals too.
    pub fn ex_types(&self) -> &[Lit] {
        &self.ex_types
    }

    /// The existential variables of the goal.
    pub fn existentials(&self) -> &[(usize, Ty)] {
        &self.ex
    }

    /// The number of variables: a new one gets this index.
    pub fn var_count(&self) -> usize {
        self.vars.len()
    }

    /// The shape of a free variable; `None` for an existential one.
    pub fn var_type(&self, v: usize) -> Option<&Ty> {
        self.vars.get(v)?.as_ref()
    }

    /// The measure of the induction, and the present value of its variable.
    pub fn induction(&self) -> Option<(Measure, &Term)> {
        self.induction.as_ref().map(|i| (i.measure, &i.bound))
    }

    /// Is this hypothesis strictly inside the derivation of the induction?
    pub fn is_below(&self, hyp: usize) -> bool {
        self.marks.get(&hyp) == Some(&Mark::Below)
    }

    /// New variables of these shapes. Nothing else is known about them.
    fn fresh(&mut self, vars: &[Var]) -> Vec<Term> {
        let start = self.vars.len();
        self.vars.extend(vars.iter().map(|v| Some(v.ty.shape())));
        (start..self.vars.len()).map(Term::Var).collect()
    }

    fn substitute(&mut self, s: &HashMap<usize, Term>) {
        let f = |v: usize| resolve(&Term::Var(v), s);
        self.hyps.iter_mut().for_each(|h| *h = h.map(&f));
        self.goals.iter_mut().chain(&mut self.ex_types).for_each(|g| *g = g.map(&f));
        if let Some(i) = &mut self.induction {
            i.bound = i.bound.map(&f);
        }
    }

    /// Checks one step and returns the sequents left to prove.
    pub fn step(&self, kernel: &Kernel, step: &Step) -> Res<Vec<Sequent>> {
        let mut next = self.clone();
        next.root = None;
        match step {
            Step::Exact { witness, evidence } => {
                if witness.len() != self.ex.len()
                    || evidence.len() != self.goals.len() + self.ex_types.len()
                {
                    return Err("wrong number of witnesses");
                }
                for (w, (_, ty)) in witness.iter().zip(&self.ex) {
                    self.has_shape(kernel, w, ty)?;
                }
                let f = |v: usize| match self.ex.iter().position(|(e, _)| *e == v) {
                    Some(i) => witness[i].clone(),
                    None => Term::Var(v),
                };
                for (g, e) in self.goals.iter().chain(&self.ex_types).zip(evidence) {
                    self.holds(&g.map(&f), e)?;
                }
                Ok(vec![])
            }
            Step::Use { source, instance, evidence } => {
                let statement = kernel.statement(source, self)?;
                let hyps = statement.all_hyps();
                if instance.len() != statement.vars.len() || evidence.len() != hyps.len() {
                    return Err("wrong number of arguments");
                }
                for (t, v) in instance.iter().zip(&statement.vars) {
                    self.has_shape(kernel, t, &v.ty.shape())?;
                }
                if let (Source::Induction(order), Some(i)) = (source, &self.induction) {
                    self.is_smaller(i, instance, evidence, order)?;
                }
                let witnesses = next.fresh(&statement.ex);
                let f = |v: usize| match v.checked_sub(instance.len()) {
                    None => instance[v].clone(),
                    Some(i) => witnesses[i].clone(),
                };
                for (h, e) in hyps.iter().zip(evidence) {
                    self.holds(&h.map(&f), e)?;
                }
                let goals = statement.ex_types.iter().chain(&statement.goals);
                next.hyps.extend(goals.map(|g| g.map(&f)));
                Ok(vec![next])
            }
            Step::Unfold(h) => {
                let Some(Lit::Atom(p, args)) = self.hyps.get(*h) else {
                    return Err("this hypothesis is not a relation");
                };
                let pred = kernel.pred(p)?;
                if pred.kind == Kind::Input {
                    return Err("nothing is known about how an input is produced");
                }
                let mut out = Vec::new();
                for c in &pred.clauses {
                    let mut branch = next.clone();
                    let vars = branch.fresh(&c.vars);
                    let f = |v: usize| vars[v].clone();
                    let mut s = HashMap::new();
                    if !args.iter().zip(&c.head).all(|(a, h)| unify(a, &h.map(&f), &mut s)) {
                        continue;
                    }
                    branch.hyps.extend(c.types.iter().map(|l| l.map(&f)));
                    // What is inside a derivation is strictly smaller.
                    if self.marks.contains_key(h) {
                        let new = (branch.hyps.len()..).zip(&c.body);
                        let atoms = new.filter(|(_, l)| matches!(l, Lit::Atom(..)));
                        branch.marks.extend(atoms.map(|(i, _)| (i, Mark::Below)));
                    }
                    branch.hyps.extend(c.body.iter().map(|l| l.map(&f)));
                    branch.substitute(&s);
                    out.push(branch);
                }
                Ok(out)
            }
            Step::Cases(v) => {
                let ty = self.var_type(*v).ok_or("unknown variable")?;
                let constructors =
                    kernel.program.constructors(ty).ok_or("this type has no constructors")?;
                Ok(constructors
                    .into_iter()
                    .map(|(name, args)| {
                        let mut branch = next.clone();
                        let vars: Vec<Var> =
                            args.into_iter().map(|ty| Var { name: String::new(), ty }).collect();
                        let args = branch.fresh(&vars);
                        branch.substitute(&HashMap::from([(*v, Term::Con(name, args))]));
                        branch
                    })
                    .collect())
            }
            Step::Split(l) => {
                self.well_formed(kernel, l)?;
                let mut other = next.clone();
                next.hyps.push(l.clone());
                other.hyps.push(l.negated());
                Ok(vec![next, other])
            }
            Step::Let(e) => {
                self.integer(e)?;
                let v = next.fresh(&[Var { name: String::new(), ty: Ty::Int }]).remove(0);
                next.hyps.push(Lit::Cmp(Cmp::Eq, Expr::Term(v), e.clone()));
                Ok(vec![next])
            }
            Step::Note(l, evidence) => {
                self.well_formed(kernel, l)?;
                self.holds(l, evidence)?;
                next.hyps.push(l.clone());
                Ok(vec![next])
            }
            Step::Equate(h) => {
                let Some(Lit::Eq(a, b)) = self.hyps.get(*h) else {
                    return Err("this hypothesis is not an equality");
                };
                let mut s = HashMap::new();
                if !unify(a, b, &mut s) {
                    return Ok(vec![]);
                }
                next.substitute(&s);
                Ok(vec![next])
            }
            Step::Replace { var, value, evidence } => {
                if !self.var_type(*var).is_some_and(Ty::is_integer) || *value == Term::Var(*var) {
                    return Err("only an integer variable can be replaced");
                }
                self.has_shape(kernel, value, &Ty::Int)?;
                let equal = Lit::Cmp(Cmp::Eq, Expr::var(*var), Expr::Term(value.clone()));
                self.holds(&equal, evidence)?;
                next.substitute(&HashMap::from([(*var, value.clone())]));
                Ok(vec![next])
            }
            Step::Unequal(h) => {
                let Some(Lit::Cmp(Cmp::Ne, a, b)) = self.hyps.get(*h) else {
                    return Err("this hypothesis is not a difference");
                };
                let mut other = next.clone();
                next.hyps.push(Lit::Cmp(Cmp::Lt, a.clone(), b.clone()));
                other.hyps.push(Lit::Cmp(Cmp::Gt, a.clone(), b.clone()));
                Ok(vec![next, other])
            }
            Step::Contradiction(p, n) => match (self.hyps.get(*p), self.hyps.get(*n)) {
                (Some(Lit::Atom(p, a)), Some(Lit::Not(q, b))) if p == q && a == b => Ok(vec![]),
                _ => Err("these hypotheses are not opposite"),
            },
            Step::Irreflexive(h) => match self.hyps.get(*h) {
                Some(Lit::Ne(a, b)) if a == b => Ok(vec![]),
                _ => Err("this hypothesis is not `t != t`"),
            },
            Step::Absurd(c) if is_absurd(&self.hyps, None, c) => Ok(vec![]),
            Step::Absurd(_) => Err("the arithmetic certificate is wrong"),
            Step::Induction(measure) => {
                let Some(statement) = self.root.clone() else {
                    return Err("induction must be the first step");
                };
                let bound = match *measure {
                    Measure::Data(v) => {
                        self.var_type(v).ok_or("unknown variable")?;
                        Term::Var(v)
                    }
                    Measure::Int(v) => {
                        self.integer(&Expr::var(v))?;
                        Term::Var(v)
                    }
                    Measure::Derivation(i) => {
                        let Some(Lit::Atom(..)) = statement.hyps.get(i) else {
                            return Err("this premise is not a relation");
                        };
                        // The premises come after what the types say.
                        let first = self.hyps.len() - statement.hyps.len();
                        next.marks.insert(first + i, Mark::Upto);
                        Term::Int(0)
                    }
                };
                next.induction = Some(InductionHyp { statement, measure: *measure, bound });
                Ok(vec![next])
            }
        }
    }

    /// The order used by induction. It has no infinite descent.
    fn is_smaller(
        &self,
        i: &InductionHyp,
        instance: &[Term],
        evidence: &[Evidence],
        order: &[Evidence],
    ) -> Res<()> {
        let ok = match (i.measure, order) {
            (Measure::Data(v), []) => instance[v].strictly_inside(&i.bound),
            (Measure::Int(v), [low, high]) => {
                let new = || Expr::Term(instance[v].clone());
                let positive = Lit::Cmp(Cmp::Ge, new(), Expr::int(0));
                let less = Lit::Cmp(Cmp::Lt, new(), Expr::Term(i.bound.clone()));
                self.holds(&positive, low).is_ok() && self.holds(&less, high).is_ok()
            }
            (Measure::Derivation(p), []) => {
                matches!(evidence[i.statement.types.len() + p], Evidence::Hyp(h) if self.is_below(h))
            }
            _ => false,
        };
        if ok { Ok(()) } else { Err("the induction hypothesis needs something strictly smaller") }
    }

    fn holds(&self, l: &Lit, evidence: &Evidence) -> Res<()> {
        let ok = match (evidence, l) {
            (Evidence::Hyp(i), _) => self.hyps.get(*i) == Some(l),
            (Evidence::Same, Lit::Eq(a, b)) => a == b,
            (Evidence::Clash, Lit::Ne(a, b)) => !unify(a, b, &mut HashMap::new()),
            (Evidence::Arithmetic(cs), Lit::Cmp(op, a, b)) => {
                let opposite: &[Cmp] =
                    if *op == Cmp::Eq { &[Cmp::Lt, Cmp::Gt] } else { &[op.negated()] };
                cs.len() == opposite.len()
                    && opposite.iter().zip(cs).all(|(op, c)| {
                        let assumed = Lit::Cmp(*op, a.clone(), b.clone());
                        is_absurd(&self.hyps, Some(&assumed), c)
                    })
            }
            _ => false,
        };
        if ok { Ok(()) } else { Err("the evidence does not prove the literal") }
    }

    // --- Scope and types of the terms supplied by a proof ---

    fn in_scope(&self, t: &Term) -> Res<()> {
        let mut vars = BTreeSet::new();
        t.vars(&mut vars);
        if vars.iter().all(|v| self.var_type(*v).is_some()) {
            Ok(())
        } else {
            Err("a term uses a variable out of its scope")
        }
    }

    fn has_shape(&self, kernel: &Kernel, t: &Term, ty: &Ty) -> Res<()> {
        let ok = match t {
            Term::Var(v) => self.var_type(*v) == Some(ty),
            Term::Int(_) => *ty == Ty::Int,
            Term::Con(c, args) => {
                let constructors = kernel.program.constructors(ty).unwrap_or_default();
                match constructors.iter().find(|(n, tys)| n == c && tys.len() == args.len()) {
                    Some((_, tys)) => {
                        return args
                            .iter()
                            .zip(tys)
                            .try_for_each(|(a, ty)| self.has_shape(kernel, a, &ty.shape()));
                    }
                    None => false,
                }
            }
        };
        if ok { Ok(()) } else { Err("a term has the wrong type") }
    }

    fn integer(&self, e: &Expr) -> Res<()> {
        match e {
            Expr::Term(Term::Int(_)) => Ok(()),
            Expr::Term(Term::Var(v)) if self.var_type(*v).is_some_and(Ty::is_integer) => Ok(()),
            Expr::Term(_) => Err("an integer is expected"),
            Expr::Bin(_, a, b) => self.integer(a).and_then(|_| self.integer(b)),
        }
    }

    fn well_formed(&self, kernel: &Kernel, l: &Lit) -> Res<()> {
        match l {
            Lit::Atom(p, args) | Lit::Not(p, args) => {
                let params = &kernel.pred(p)?.params;
                if params.len() != args.len() {
                    return Err("wrong number of arguments");
                }
                args.iter()
                    .zip(params)
                    .try_for_each(|(a, p)| self.has_shape(kernel, a, &p.ty.shape()))
            }
            Lit::Eq(a, b) | Lit::Ne(a, b) => self.in_scope(a).and_then(|_| self.in_scope(b)),
            Lit::Cmp(_, a, b) => self.integer(a).and_then(|_| self.integer(b)),
        }
    }
}

/// The program, and the theorems accepted so far.
#[derive(Clone)]
pub struct Kernel {
    program: Program,
    theorems: Vec<Theorem>,
}

impl Kernel {
    /// The program must have passed the static checks: they guarantee that it
    /// has a well-defined meaning.
    pub fn new(program: Program) -> Kernel {
        Kernel { program, theorems: vec![] }
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn theorems(&self) -> impl Iterator<Item = (TheoremId, &Theorem)> {
        self.theorems.iter().enumerate().map(|(i, t)| (TheoremId(i), t))
    }

    pub fn theorem(&self, id: TheoremId) -> &Theorem {
        &self.theorems[id.0]
    }

    /// A `given` holds in every world, by definition of a world.
    pub fn assume_given(&mut self, given: &Law) -> TheoremId {
        self.add(&given.name, given.statement.clone(), BTreeSet::new())
    }

    /// An `admit law`: usable, but every theorem that uses it says so.
    pub fn admit(&mut self, law: &Law) -> TheoremId {
        self.add(&law.name, law.statement.clone(), BTreeSet::from([law.name.clone()]))
    }

    /// The only way to obtain a proved theorem.
    pub fn prove(&mut self, name: &str, statement: Statement, proof: &Proof) -> Res<TheoremId> {
        let mut admitted = BTreeSet::new();
        let mut todo = vec![(Sequent::new(&statement), proof)];
        while let Some((sequent, proof)) = todo.pop() {
            let left = sequent.step(self, &proof.step)?;
            if left.len() != proof.children.len() {
                return Err("wrong number of branches");
            }
            if let Step::Use { source: Source::Theorem(id), .. } = &proof.step {
                admitted.extend(self.theorem(*id).admitted.iter().cloned());
            }
            todo.extend(left.into_iter().zip(&proof.children));
        }
        Ok(self.add(name, statement, admitted))
    }

    /// Where a proof of `statement` starts.
    pub fn start(&self, statement: &Statement) -> Sequent {
        Sequent::new(statement)
    }

    fn add(&mut self, name: &str, statement: Statement, admitted: BTreeSet<String>) -> TheoremId {
        self.theorems.push(Theorem { name: name.into(), statement, admitted });
        TheoremId(self.theorems.len() - 1)
    }

    fn pred(&self, name: &str) -> Res<&Pred> {
        self.program.preds.get(name).ok_or("unknown relation")
    }

    /// The general statement behind a source.
    pub fn statement(&self, source: &Source, at: &Sequent) -> Res<Statement> {
        match source {
            Source::Theorem(id) => {
                self.theorems.get(id.0).map(|t| t.statement.clone()).ok_or("unknown theorem")
            }
            Source::Clause(p, i) => {
                let c = self.pred(p)?.clauses.get(*i).ok_or("unknown case")?;
                Ok(clause_statement(p, c))
            }
            Source::Induction(_) => match &at.induction {
                Some(i) => Ok((*i.statement).clone()),
                None => Err("there is no induction hypothesis"),
            },
        }
    }
}

/// A case read as `body -> head`.
pub fn clause_statement(pred: &str, c: &Clause) -> Statement {
    Statement {
        vars: c.vars.clone(),
        types: c.types.clone(),
        hyps: c.body.clone(),
        ex: vec![],
        goals: vec![Lit::Atom(pred.into(), c.head.clone())],
        ex_types: vec![],
    }
}

// --- Unification of first-order terms ---

/// Applies a substitution completely.
pub fn resolve(t: &Term, s: &HashMap<usize, Term>) -> Term {
    t.map(&|v| match s.get(&v) {
        Some(t) => resolve(t, s),
        None => Term::Var(v),
    })
}

/// Extends `s` to the most general substitution that makes the terms equal, or
/// returns `false` when no value of the variables does.
pub fn unify(a: &Term, b: &Term, s: &mut HashMap<usize, Term>) -> bool {
    match (resolve(a, s), resolve(b, s)) {
        (a, b) if a == b => true,
        (Term::Var(v), t) | (t, Term::Var(v)) => {
            // Values are finite: a variable cannot be inside itself.
            if Term::Var(v).strictly_inside(&t) {
                return false;
            }
            s.insert(v, t);
            true
        }
        (Term::Con(c, xs), Term::Con(d, ys)) => {
            c == d && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| unify(x, y, s))
        }
        _ => false,
    }
}
