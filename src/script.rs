//! Runs the proofs written with tactics.
//!
//! Each tactic becomes steps of the kernel, which checks them again at the end:
//! a mistake here can only lose a proof. After each tactic, equalities are
//! applied. Only `exact`, `absurd`, `arith` and `auto` close a branch: nothing is closed
//! without being written.

mod terms;
mod view;

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::ast::{self, Branch, ExprKind, Half, Label, Script, Tactic, TacticKind};
use crate::core::*;
use crate::diag::{Diag, Span};
use crate::kernel::arith::Poly;
use crate::kernel::*;
use crate::linear;
use crate::lower::RESULTS;
use crate::search::*;

/// Facts opened by one `compute`.
const MAX_OPENED: usize = 50;

type Res<T> = Result<T, Diag>;

pub struct Outcome {
    /// `None` when there are problems.
    pub proof: Option<Proof>,
    /// What prevents the proof, at most one for each branch.
    pub problems: Vec<Diag>,
    /// Parts of the script that are not needed.
    pub superfluous: Vec<Diag>,
}

pub fn run(kernel: &Kernel, law: &Law, script: &Script) -> Outcome {
    let mut search = Search::new(kernel, true);
    search.arithmetic = false;
    let mut r = Runner { kernel, law, search, problems: vec![], superfluous: vec![] };
    let proof = r.start(script);
    let proof = if r.problems.is_empty() { proof } else { None };
    Outcome { proof, problems: r.problems, superfluous: r.superfluous }
}

/// A step above a point of the proof, with the proofs of its other branches.
struct Frame {
    step: Step,
    before: Vec<Proof>,
    after: Vec<Proof>,
}

/// One point of a proof under construction.
struct Node {
    sequent: Sequent,
    /// The steps since the last branches.
    frames: Vec<Frame>,
    names: BTreeMap<String, Term>,
    /// The variables brought by the last case analysis, not named yet.
    fresh: Vec<(String, Term)>,
    /// The facts that `compute` has opened.
    opened: HashSet<usize>,
}

impl Node {
    fn close(self, last: Proof) -> Proof {
        self.frames.into_iter().rev().fold(last, |p, f| {
            let children = f.before.into_iter().chain([p]).chain(f.after).collect();
            Proof { step: f.step, children }
        })
    }

    /// The same point, without what leads to it.
    fn copy(&self) -> Node {
        Node {
            sequent: self.sequent.clone(),
            frames: vec![],
            names: self.names.clone(),
            fresh: vec![],
            opened: HashSet::new(),
        }
    }

    fn known(&self, v: usize) -> bool {
        self.sequent.var_type(v).is_some()
    }
}

/// The name of a case, its new variables, and the values that it gives.
type Case = (String, Vec<(String, Term)>, HashMap<usize, Term>);

/// One result of a case analysis.
struct Child {
    /// The name of its branch, as an example.
    label: String,
    node: Node,
}

struct Runner<'a> {
    kernel: &'a Kernel,
    law: &'a Law,
    search: Search<'a>,
    problems: Vec<Diag>,
    superfluous: Vec<Diag>,
}

impl<'a> Runner<'a> {
    fn program(&self) -> &'a Program {
        self.kernel.program()
    }

    /// Is this `law f is unique`?
    fn is_unique(&self) -> bool {
        matches!(self.law.promise, Some((_, Half::Unique)))
    }

    fn start(&mut self, script: &Script) -> Option<Proof> {
        let statement = &self.law.statement;
        let node = Node {
            sequent: self.kernel.start(statement),
            frames: vec![],
            names: self.law.header.iter().cloned().collect(),
            fresh: vec![],
            opened: HashSet::new(),
        };
        let first = &script.tactics[0];
        match &first.kind {
            TacticKind::Auto => match prove(self.kernel, statement) {
                Ok(proof) => {
                    self.not_needed(script, 1);
                    Some(proof)
                }
                Err(_) => {
                    let node = self.settle(node);
                    self.problem(&node, Diag::new(first.span, "`auto` does not find a proof").help(
                        "write the first tactic yourself: `induction`, `cases`, `split` or `use`",
                    ))
                }
            },
            TacticKind::Induction(e) => {
                let names = node.names.clone();
                match self.induction(node, e) {
                    Ok((node, step, children)) => self.go_on(node, step, children, script, 0),
                    Err(d) => {
                        let sequent = self.kernel.start(statement);
                        let (frames, fresh, opened) = (vec![], vec![], HashSet::new());
                        let node = Node { sequent, frames, names, fresh, opened };
                        self.problem(&node, d)
                    }
                }
            }
            _ => {
                let node = self.settle(node);
                self.run(node, script, 0, first.span)
            }
        }
    }

    fn problem<T>(&mut self, node: &Node, d: Diag) -> Option<T> {
        self.problems.push(Diag { detail: Some(self.show(node)), ..d });
        None
    }

    fn not_needed(&mut self, script: &Script, from: usize) {
        let span = script.tactics.get(from).map(|t| t.span);
        if let Some(span) = span.or_else(|| script.branches.first().map(|b| b.span)) {
            let d = Diag::new(span, "nothing is left to prove here");
            self.superfluous.push(d.help("remove the rest of this branch"));
        }
    }

    // --- Structure of a script ---

    /// Runs the tactics from the number `i`.
    fn run(&mut self, node: Node, script: &Script, i: usize, last: Span) -> Option<Proof> {
        let Some(tactic) = script.tactics.get(i) else {
            if let Some(b) = script.branches.first() {
                return self.problem(
                    &node,
                    Diag::new(b.span, "the last tactic does not make cases: there is no branch"),
                );
            }
            let d = Diag::new(last, "this branch is not finished");
            let d = self.advise(&node, d);
            return self.problem(&node, d);
        };
        let before = node.copy();
        match self.apply_tactic(node, tactic) {
            Ok(Applied::Done(proof)) => {
                self.not_needed(script, i + 1);
                Some(proof)
            }
            Ok(Applied::One(node)) => self.run(node, script, i + 1, tactic.span),
            Ok(Applied::Cases(node, step, children)) => self.go_on(node, step, children, script, i),
            Err(d) => self.problem(&before, d),
        }
    }

    /// After the tactic number `i`, which made these cases.
    fn go_on(
        &mut self,
        node: Node,
        step: Step,
        children: Vec<Child>,
        script: &Script,
        i: usize,
    ) -> Option<Proof> {
        let span = script.tactics[i].span;
        let last = i + 1 == script.tactics.len();
        if last && !script.branches.is_empty() {
            return self.branches(node, step, children, script, span);
        }
        let open = children.len();
        if open == 0 {
            self.not_needed(script, i + 1);
        }
        let labels: Vec<String> = children.iter().map(|c| format!("`| {}:`", c.label)).collect();
        let mut proofs = Vec::new();
        for Child { label, node: mut child } in children {
            let named = self.name_fresh(&mut child, &label, None, &[], span);
            let proof = if open == 1 {
                match named {
                    Err(d) if !last => self.problem(&child, d),
                    _ => {
                        self.name_rest(&mut child);
                        self.run(child, script, i + 1, span)
                    }
                }
            } else {
                self.name_rest(&mut child);
                let message = format!("the branch `{label}` is missing");
                let help = format!("write one branch for each case: {}", labels.join(", "));
                let d = Diag::new(span, message).help(help);
                let d = self.advise(&child, d);
                self.problem(&child, d)
            };
            proofs.extend(proof);
        }
        self.problems.is_empty().then(|| node.close(Proof { step, children: proofs }))
    }

    fn branches(
        &mut self,
        node: Node,
        step: Step,
        children: Vec<Child>,
        script: &Script,
        span: Span,
    ) -> Option<Proof> {
        if matches!(step, Step::Induction(_)) {
            let d = Diag::new(script.branches[0].span, "induction on an integer has no branch");
            let help = "the law can be used at once for smaller values; make cases with `split`";
            let node = children.into_iter().next().map_or(node, |c| c.node);
            return self.problem(&node, d.help(help));
        }
        let cases = self.labels(&node, &step);
        let mut used = HashSet::new();
        for b in &script.branches {
            let label = self.label(b);
            if !cases.contains(&label) {
                let list: Vec<String> = cases.iter().map(|c| format!("`{c}`")).collect();
                let d = Diag::new(b.span, format!("there is no case `{label}` here"));
                let help = format!("the cases are {}", list.join(", "));
                self.problem::<()>(&node, d.help(help));
            } else if !used.insert(label.clone()) {
                let message = format!("the branch `{label}` is written twice");
                self.problem::<()>(&node, Diag::new(b.span, message));
            } else if !children.iter().any(|c| c.label == label) {
                let d = Diag::new(b.span, format!("the case `{label}` is impossible here"));
                self.superfluous.push(d.help("remove it"));
            }
        }
        let mut proofs = Vec::new();
        for c in children {
            let mut child = c.node;
            let branch = script.branches.iter().find(|b| self.label(b) == c.label);
            let Some(b) = branch else {
                let _ = self.name_fresh(&mut child, &c.label, None, &[], span);
                self.name_rest(&mut child);
                let d = Diag::new(span, format!("the branch `{}` is missing", c.label));
                let d = self.advise(&child, d);
                self.problem::<()>(&child, d);
                continue;
            };
            let named = self.name_fresh(&mut child, &c.label, Some(b), &b.renamed, b.span);
            self.name_rest(&mut child);
            proofs.extend(match named {
                Err(d) => self.problem(&child, d),
                Ok(()) => self.run(child, &b.script, 0, b.span),
            });
        }
        self.problems.is_empty().then(|| node.close(Proof { step, children: proofs }))
    }

    /// The branch of a case, written in one way.
    fn label(&self, b: &Branch) -> String {
        match &b.label {
            Label::Case(name) => name.clone(),
            Label::Shape(e) => match &e.kind {
                ExprKind::Constructor(c, None) => c.clone(),
                ExprKind::Constructor(c, Some(_)) => format!("{c}(x)"),
                ExprKind::List(items, _) if items.is_empty() => "[]".into(),
                ExprKind::List(..) => "[x, ..r]".into(),
                ExprKind::Record(fields) => {
                    let mut names: Vec<&str> = fields.iter().map(|f| f.0.text.as_str()).collect();
                    names.sort();
                    format!("{{ {} }}", names.join(", "))
                }
                _ => unreachable!("checked by the parser"),
            },
        }
    }

    fn shape(&self, constructor: &str) -> String {
        match (constructor, self.program().types.get(constructor)) {
            (NIL, _) => "[]".into(),
            (CONS, _) => "[x, ..r]".into(),
            (_, Some(TypeDef::Record(Record { fields, .. }))) => {
                let mut names: Vec<&str> = fields.iter().map(|f| f.0.as_str()).collect();
                names.sort();
                format!("{{ {} }}", names.join(", "))
            }
            _ => match self.program().choice(constructor) {
                Some((_, Some(_))) => format!("{constructor}(x)"),
                _ => constructor.into(),
            },
        }
    }

    /// All the cases that this step looks at, even those that are impossible.
    fn labels(&self, node: &Node, step: &Step) -> Vec<String> {
        match step {
            Step::Split(_) => vec!["yes".into(), "no".into()],
            Step::Cases(v) => {
                let ty = node.sequent.var_type(*v);
                let constructors = ty.and_then(|ty| self.program().constructors(ty));
                constructors.unwrap_or_default().iter().map(|c| self.shape(&c.0)).collect()
            }
            Step::Unfold(h) => match &node.sequent.hyps()[*h] {
                Lit::Atom(p, _) => {
                    self.program().preds[p].clauses.iter().map(|c| c.name.clone()).collect()
                }
                _ => vec![],
            },
            _ => vec![],
        }
    }

    // --- Steps of the kernel ---

    /// The branches of a step, where the names follow the values.
    fn apply(&self, node: &Node, step: &Step) -> Result<Vec<(String, Node)>, &'static str> {
        let s = &node.sequent;
        let start = s.var_count();
        let mut cases: Vec<Case> = Vec::new();
        match step {
            Step::Unfold(h) => {
                let Some(Lit::Atom(p, args)) = s.hyps().get(*h) else { return Err("not a fact") };
                let is_type = self.program().is_type(p);
                for c in &self.program().preds[p].clauses {
                    let f = |v: usize| Term::Var(start + v);
                    let mut found = HashMap::new();
                    if args.iter().zip(&c.head).all(|(a, t)| unify(a, &t.map(&f), &mut found)) {
                        let vars = c.vars.iter().enumerate();
                        // The parts of a value have a name already.
                        let vars = vars.filter(|_| !is_type);
                        let fresh = vars.map(|(i, v)| (v.name.clone(), f(i))).collect();
                        cases.push((c.name.clone(), fresh, found));
                    }
                }
            }
            Step::Cases(v) => {
                let ty = s.var_type(*v).ok_or("unknown variable")?;
                for (c, args) in self.program().constructors(ty).unwrap_or_default() {
                    let vars: Vec<Term> = (0..args.len()).map(|i| Term::Var(start + i)).collect();
                    let names = match self.program().types.get(&c) {
                        Some(TypeDef::Record(r)) => r.fields.iter().map(|f| f.0.clone()).collect(),
                        _ => vec![String::new(); args.len()],
                    };
                    let fresh = names.into_iter().zip(vars.clone()).collect();
                    let value = HashMap::from([(*v, Term::Con(c.clone(), vars))]);
                    cases.push((self.shape(&c), fresh, value));
                }
            }
            Step::Split(_) => {
                cases = ["yes", "no"].map(|l| (l.into(), vec![], HashMap::new())).into();
            }
            Step::Equate(h) => {
                let Some(Lit::Eq(a, b)) = s.hyps().get(*h) else { return Err("not an equality") };
                let mut found = HashMap::new();
                unify(a, b, &mut found);
                cases.push((String::new(), vec![], found));
            }
            Step::Replace { var, value, .. } => {
                let value = HashMap::from([(*var, value.clone())]);
                cases.push((String::new(), vec![], value));
            }
            _ => cases.push((String::new(), vec![], HashMap::new())),
        }
        let left = s.step(self.kernel, step)?;
        let mut out = Vec::new();
        for (sequent, (label, fresh, values)) in left.into_iter().zip(cases) {
            let f = |t: &Term| resolve(t, &values);
            let names = node.names.iter().map(|(n, t)| (n.clone(), f(t))).collect();
            let old = node.fresh.iter().cloned();
            let fresh = old.chain(fresh).map(|(n, t)| (n, f(&t))).collect();
            let opened = node.opened.clone();
            out.push((label, Node { sequent, frames: vec![], names, fresh, opened }));
        }
        Ok(out)
    }

    /// Applies a step that leaves a single case.
    fn push(&self, node: &mut Node, step: Step) -> Result<(), &'static str> {
        let mut left = self.apply(node, &step)?;
        if left.len() != 1 {
            return Err("this step was expected to leave one case");
        }
        let mut next = left.remove(0).1;
        next.frames = std::mem::take(&mut node.frames);
        let opened = matches!(step, Step::Cases(_));
        next.frames.push(Frame { step, before: vec![], after: vec![] });
        *node = next;
        // What the type of the value says about its parts.
        while opened && let Some(step) = self.search.open_type(&node.sequent) {
            self.push(node, step)?;
        }
        Ok(())
    }

    /// The same, with the evidence that the types need.
    fn push_noted(&self, node: &mut Node, step: Step, span: Span) -> Res<()> {
        let steps = self.search.complete(&node.sequent, step).map_err(|l| {
            Diag::new(span, format!("cannot show {}", self.quote(node, &l)))
                .help("show it first with `have`, or reason by cases with `split`")
        })?;
        for step in steps {
            self.push(node, step).map_err(|m| Diag::new(span, m))?;
        }
        Ok(())
    }

    /// Applies the equalities. This never closes the branch.
    fn settle(&self, mut node: Node) -> Node {
        // Each round removes a variable.
        for _ in 0..BUDGET {
            let left = |step: &Step| node.sequent.step(self.kernel, step).map_or(0, |l| l.len());
            let hyps = node.sequent.hyps().iter().enumerate();
            let step = hyps
                .filter(|(_, h)| matches!(h, Lit::Eq(a, b) if a != b))
                .map(|(i, _)| Step::Equate(i))
                .find(|step| left(step) == 1)
                .or_else(|| equality(node.sequent.hyps()))
                .or_else(|| self.search.open_type(&node.sequent))
                .or_else(|| self.same_result(&node));
            let Some(step) = step else { break };
            if self.push_noted(&mut node, step, self.law.span).is_err() {
                break;
            }
        }
        node
    }

    // --- Closing a branch ---

    /// Closes the branch with facts that contradict each other.
    fn contradiction(&self, s: &Sequent) -> Option<Proof> {
        let hyps = s.hyps();
        let names = Definitions::new(hyps);
        let value = |e: &Expr| names.as_ref()?.expand(Poly::of(e)?);
        hyps.iter().enumerate().find_map(|(i, h)| {
            let step = match h {
                Lit::Ne(a, b) if a == b => Step::Irreflexive(i),
                Lit::Eq(a, b) if a != b => Step::Equate(i),
                Lit::Atom(p, a) => {
                    let opposite = Lit::Not(p.clone(), a.clone());
                    Step::Contradiction(i, hyps.iter().position(|h| *h == opposite)?)
                }
                Lit::Cmp(Cmp::Ne, a, b) if value(a)? == value(b)? => Step::Unequal(i),
                _ => return None,
            };
            let children = s.step(self.kernel, &step).ok()?;
            let children = children.iter().map(|s| impossible(s.hyps())).collect::<Option<_>>()?;
            Some(Proof { step, children })
        })
    }

    /// What closes the branch, with this tactic.
    fn close_with(&mut self, node: &Node, kind: &TacticKind) -> Option<Proof> {
        let last = |step| Proof { step, children: vec![] };
        if matches!(kind, TacticKind::Absurd) {
            return self.contradiction(&node.sequent);
        }
        self.search.budget = BUDGET;
        let line = Line { sequent: node.sequent.clone(), steps: vec![] };
        if !matches!(kind, TacticKind::Arith) {
            return self.search.reach_goal(&line, 0);
        }
        // What is quick first, on each goal and on the facts.
        self.search.arithmetic = true;
        let hyps = node.sequent.hyps();
        let mut found = self.search.reach_goal(&line, 0);
        found = found.or_else(|| linear::absurd(hyps).map(|c| last(Step::Absurd(c))));
        self.search.hard = true;
        found = found.or_else(|| self.search.reach_goal(&line, 0));
        (self.search.arithmetic, self.search.hard) = (false, false);
        found.or_else(|| linear::absurd_hard(hyps).map(|c| last(Step::Absurd(c))))
    }

    /// Says which tactic closes this branch, if one does.
    fn advise(&mut self, node: &Node, d: Diag) -> Diag {
        for kind in [TacticKind::Exact, TacticKind::Absurd, TacticKind::Arith] {
            if self.close_with(node, &kind).is_some() {
                let (name, why) = closing(&kind);
                return d.help(format!("write `{name}`: {why}"));
            }
        }
        d
    }

    /// A call has one result: two names for it are equal.
    fn same_result(&self, node: &Node) -> Option<Step> {
        let hyps = node.sequent.hyps();
        for (i, h) in hyps.iter().enumerate() {
            let Lit::Atom(p, a) = h else { continue };
            let pred = &self.program().preds[p];
            if pred.promise == Promise::None {
                continue;
            }
            let n = pred.inputs();
            for (j, other) in hyps.iter().enumerate().skip(i + 1) {
                let Lit::Atom(q, b) = other else { continue };
                if p != q || a[..n] != b[..n] || a[n] == b[n] {
                    continue;
                }
                let equal = Lit::equal(&pred.params[n].ty, a[n].clone(), b[n].clone());
                let name = one_result(p);
                let theorem = self.kernel.theorems().find(|(_, t)| t.name() == name);
                if let Some((id, _)) = theorem
                    && !hyps.contains(&equal)
                {
                    let instance = a.iter().cloned().chain([b[n].clone()]).collect();
                    let evidence = vec![Evidence::Hyp(i), Evidence::Hyp(j)];
                    return Some(Step::Use { source: Source::Theorem(id), instance, evidence });
                }
            }
        }
        None
    }

    fn fork(&self, node: &Node, step: &Step, span: Span) -> Res<Vec<Child>> {
        let left = self.apply(node, step).map_err(|m| Diag::new(span, m))?;
        Ok(left
            .into_iter()
            .map(|(label, child)| Child { label, node: self.settle(child) })
            .collect())
    }

    // --- Tactics ---

    fn apply_tactic(&mut self, mut node: Node, tactic: &Tactic) -> Res<Applied> {
        let span = tactic.span;
        let step = match &tactic.kind {
            TacticKind::Hole => {
                return Err(Diag::new(span, "this part of the proof is left to write"));
            }
            TacticKind::Induction(_) => {
                return Err(Diag::new(span, "`induction` must be the first tactic")
                    .help("prove what is needed here in a separate law"));
            }
            TacticKind::Auto => {
                return match finish(self.kernel, &node.sequent) {
                    Ok(proof) => Ok(Applied::Done(node.close(proof))),
                    Err(_) => Err(Diag::new(span, "`auto` does not find a proof")),
                };
            }
            TacticKind::Compute => return self.compute(node, span),
            kind @ (TacticKind::Exact | TacticKind::Absurd | TacticKind::Arith) => {
                if let Some(proof) = self.close_with(&node, kind) {
                    return Ok(Applied::Done(node.close(proof)));
                }
                let (name, _) = closing(kind);
                let d = Diag::new(span, format!("`{name}` does not close this branch"));
                return Err(match kind {
                    TacticKind::Arith => d.help(
                        "it only uses the comparisons among the facts: add one with `use`, \
                         or reason by cases with `split`",
                    ),
                    _ => self.advise(&node, d),
                });
            }
            TacticKind::Use { name, case, args } => {
                self.use_law(&mut node, name, case.as_ref(), args)?;
                return Ok(self.one(node));
            }
            TacticKind::Member(record, proof) => {
                self.use_member(&mut node, record, proof)?;
                return Ok(self.one(node));
            }
            TacticKind::Have(l) => {
                self.open_fields_of(&mut node, l)?;
                let lit = self.literal(&mut node, l)?;
                if !matches!(lit, Lit::Cmp(..)) {
                    return Err(Diag::new(l.span(), "`have` takes a comparison of integers")
                        .help("state anything else as a separate law, then `use` it"));
                }
                let evidence = linear::entails_hard(node.sequent.hyps(), &lit);
                let Some(evidence) = evidence else {
                    let message = format!("cannot show {}", self.quote(&node, &lit));
                    return Err(Diag::new(l.span(), message).help(
                        "only arithmetic on the facts is tried; prove it as a separate law",
                    ));
                };
                self.push(&mut node, Step::Note(lit, evidence)).map_err(|m| Diag::new(span, m))?;
                return Ok(self.one(node));
            }
            TacticKind::Split(l) => {
                if let ast::Literal::Not(a) = l {
                    return Err(Diag::new(a.name.span, "`split` takes a condition without `not`")
                        .help("the branch `no` is the one where the condition is false"));
                }
                self.open_fields_of(&mut node, l)?;
                let lit = self.literal(&mut node, l)?;
                if let Lit::Atom(p, args) = &lit {
                    self.search.in_domain(&node.sequent, p, args).map_err(|l| {
                        Diag::new(span, format!("cannot show {}", self.quote(&node, &l)))
                    })?;
                }
                Step::Split(lit)
            }
            TacticKind::Cases(e) => self.cases(&mut node, e)?,
        };
        let children = self.fork(&node, &step, span)?;
        Ok(Applied::Cases(node, step, children))
    }

    fn one(&mut self, node: Node) -> Applied {
        let mut node = self.settle(node);
        self.name_rest(&mut node);
        Applied::One(node)
    }

    /// The case analysis on a variable or on a fact.
    fn cases(&mut self, node: &mut Node, e: &ast::Expr) -> Res<Step> {
        if let Some(h) = self.fact(node, e)? {
            return Ok(Step::Unfold(h));
        }
        self.open_fields(node, e)?;
        let (t, ty) = self.term(node, e, None)?;
        let shown = self.show_term(node, &t);
        match t {
            Term::Var(v) if self.program().constructors(&ty).is_some() => Ok(Step::Cases(v)),
            Term::Con(..) => Err(Diag::new(e.span, format!("the value is already known: {shown}"))),
            _ => Err(Diag::new(e.span, format!("the values of type {ty} have no cases"))
                .help("use `split` with a condition")),
        }
    }

    /// The number of a fact written as a call, or `None` for something else.
    fn fact(&mut self, node: &mut Node, e: &ast::Expr) -> Res<Option<usize>> {
        let is_call =
            matches!(e.kind, ExprKind::Call(_) | ExprKind::Binary(ast::BinOp::Concat, ..));
        if let ExprKind::Var(name) = &e.kind {
            return Ok(self.result_fact(name));
        }
        if !is_call {
            return Ok(None);
        }
        self.open_fields(node, e)?;
        let (p, args) = self.call(node, e, None)?;
        let pred = &self.program().preds[&p];
        if pred.kind == Kind::Input {
            return Err(Diag::new(e.span, "nothing is known about how an input is produced"));
        }
        if pred.promise != Promise::None {
            self.result(node, &p, &args, e.span)?;
        }
        let same =
            |h: &Lit| matches!(h, Lit::Atom(q, given) if *q == p && given.starts_with(&args));
        // The smallest derivation, so that the induction hypothesis applies to it.
        let mut found: Vec<usize> = Vec::new();
        found.extend((0..node.sequent.hyps().len()).filter(|i| same(&node.sequent.hyps()[*i])));
        found.sort_by_key(|i| !node.sequent.is_below(*i));
        match found.first() {
            Some(h) => Ok(Some(*h)),
            None => {
                let shown = self.quote(node, &Lit::Atom(p, args));
                Err(Diag::new(e.span, format!("{shown} is not among the facts"))
                    .help("`split` on it gives a branch where it holds"))
            }
        }
    }

    /// The fact that gives `first` or `second`. A step of the kernel never moves a fact.
    fn result_fact(&self, name: &str) -> Option<usize> {
        let i = RESULTS.iter().position(|r| *r == name)?;
        let unique = self.is_unique();
        let (_, t) = self.law.header.iter().find(|(n, _)| n == name)?;
        let parameters = self.law.statement.vars.len() - RESULTS.len();
        let all = self.kernel.start(&self.law.statement).hyps().len();
        (unique && *t == Term::Var(parameters + i)).then(|| all - RESULTS.len() + i)
    }

    fn induction(&mut self, mut node: Node, e: &ast::Expr) -> Res<(Node, Step, Vec<Child>)> {
        let (measure, next) = match &e.kind {
            ExprKind::Var(name) if self.result_fact(name).is_none() => {
                let (t, ty) = self.term(&mut node, e, None)?;
                let Term::Var(v) = t else { unreachable!("kept as a variable by `lower`") };
                if !ty.is_integer() && !self.program().is_inductive(&ty) {
                    let message = format!("no smaller value can be found inside `{name}`");
                    return Err(Diag::new(e.span, message).help(
                        "induction works on integers, lists, recursive records, and on a premise; \
                         use `cases` or `split` for the rest",
                    ));
                }
                let next = if ty.is_integer() { None } else { Some(Step::Cases(v)) };
                (on_value(&self.law.statement, v), next)
            }
            _ => {
                let h = self.fact(&mut node, e)?;
                let premises = self.law.statement.hyps.len();
                let first = node.sequent.hyps().len() - premises;
                match h {
                    Some(h) if node.frames.is_empty() && h >= first => {
                        (Measure::Derivation(h - first), Some(Step::Unfold(h)))
                    }
                    _ => {
                        return Err(Diag::new(e.span, "this is not a premise of the law")
                            .help("induction works on a variable, or on a premise"));
                    }
                }
            }
        };
        let step = Step::Induction(measure);
        self.push(&mut node, step.clone()).map_err(|m| Diag::new(e.span, m))?;
        if let Some(step) = next {
            let children = self.fork(&node, &step, e.span)?;
            return Ok((node, step, children));
        }
        // On an integer there are no cases: go on in the same branch.
        node.frames.pop();
        let above = Node {
            sequent: self.kernel.start(&self.law.statement),
            frames: vec![],
            names: BTreeMap::new(),
            fresh: vec![],
            opened: HashSet::new(),
        };
        let node = self.settle(node);
        Ok((above, step, vec![Child { label: String::new(), node }]))
    }

    /// Adds a condition of this record to the facts.
    fn use_member(&self, node: &mut Node, record: &ast::Name, proof: &ast::Name) -> Res<()> {
        let e = ast::Expr { kind: ExprKind::Var(record.text.clone()), span: record.span };
        let (t, ty) = self.term(node, &e, None)?;
        let conditions = match &ty {
            Ty::Named(n) => self.program().conditions_on(n),
            _ => &[],
        };
        let Some(c) = conditions.iter().find(|c| c.name == proof.text) else {
            let message = format!("the type {ty} has no condition `{}`", proof.text);
            let d = Diag::new(proof.span, message);
            return Err(d.help("to use a case of a rule, give its arguments: `use rule.case(x)`"));
        };
        if let Term::Var(v) = t {
            self.push(node, Step::Cases(v)).map_err(|m| Diag::new(record.span, m))?;
        }
        let (Term::Con(_, args), _) = self.term(node, &e, None)? else {
            unreachable!("a record is known once it is opened")
        };
        let lit = c.lit.map(&|v| args[v].clone());
        if node.sequent.hyps().contains(&lit) {
            return Ok(());
        }
        let Some(evidence) = self.search.evidence(&node.sequent, &lit) else {
            let message = format!("cannot show {}", self.quote(node, &lit));
            return Err(Diag::new(proof.span, message));
        };
        self.push(node, Step::Note(lit, evidence)).map_err(|m| Diag::new(proof.span, m))
    }

    /// Adds the conclusion of a law, a `given`, a case, or of the law itself.
    fn use_law(
        &mut self,
        node: &mut Node,
        name: &ast::Name,
        case: Option<&ast::Name>,
        args: &[ast::Expr],
    ) -> Res<()> {
        for e in args {
            self.open_fields(node, e)?;
        }
        let program = self.program();
        let shown = match case {
            Some(c) => format!("{}.{}", name.text, c.text),
            None => name.text.clone(),
        };
        let (source, mut header) = self.source(node, name, case)?;
        // Two results for the same arguments, when the promise is used in its own proof.
        let one_result = matches!(source, Source::Induction(_)) && self.is_unique();
        if one_result {
            header.truncate(self.law.statement.vars.len() - RESULTS.len());
        }
        let statement =
            self.kernel.statement(&source, &node.sequent).map_err(|m| Diag::new(name.span, m))?;
        if args.len() != header.len() {
            let message = format!("`{shown}` takes {} values, found {}", header.len(), args.len());
            return Err(Diag::new(name.span, message));
        }
        let base = self.search.next_hole;
        self.search.next_hole += statement.vars.len();
        let hole = |v: usize| if v < UNUSED { Term::Var(base + v) } else { Term::Var(HOLE + v) };
        let param = |i: usize| match &source {
            Source::Clause(p, _) => Some(program.preds[p].params[i].ty.clone()),
            _ => None,
        };
        let type_of = |t: &Term| match t {
            Term::Var(v) => statement.vars.get(*v).map(|v| v.ty.clone()),
            Term::Con(c, _) if program.types.contains_key(c) => Some(Ty::Named(c.clone())),
            _ => None,
        };
        // A record given to a law about its fields must be opened first.
        let holes = 'again: loop {
            let mut holes = HashMap::new();
            for (i, (h, e)) in header.iter().zip(args).enumerate() {
                let (t, ty) = self.term(node, e, param(i).or(type_of(h)).as_ref())?;
                if let (Term::Con(c, _), Term::Var(v)) = (h, &t)
                    && program.types.contains_key(c)
                    && program.constructors(&ty).is_some_and(|cs| cs.len() == 1)
                {
                    self.push(node, Step::Cases(*v)).map_err(|m| Diag::new(e.span, m))?;
                    continue 'again;
                }
                if !fill(&h.map(&hole), &t, &mut holes, &|v| v >= UNUSED) {
                    let value = self.show_term(node, &t);
                    return Err(Diag::new(
                        e.span,
                        format!("`{shown}` does not apply to the value {value}"),
                    )
                    .help("find how this value is built with `cases` first"));
                }
            }
            break holes;
        };
        let mut holes = holes;
        if one_result {
            let inputs: Vec<Term> = (0..header.len()).map(|v| resolve(&hole(v), &holes)).collect();
            let results = self.two_results(node, &name.text, &inputs).ok_or_else(|| {
                let call = self.show_call(node, &name.text, &inputs);
                Diag::new(name.span, format!("there are not two results of {call} here"))
                    .help("use it when the facts give two: they become equal")
            })?;
            for (i, t) in results.into_iter().enumerate() {
                fill(&hole(header.len() + i), &t, &mut holes, &|v| v >= UNUSED);
            }
        }
        let needed: Vec<Lit> = statement.hyps.iter().map(|h| h.map(&hole)).collect();
        // The premises, looked for in order: the first one that fails is reported.
        let mut found = None;
        for n in 0..=needed.len() {
            let depth = 0;
            let tasks = needed[..n].iter().map(|l| Task::Prove { lit: l.clone(), depth });
            let line = Line { sequent: node.sequent.clone(), steps: vec![] };
            self.search.budget = BUDGET;
            let tasks: VecDeque<Task> = tasks.collect();
            let Some(result) = self.search.achieve(line, holes.clone(), tasks) else {
                let (_, holes) = found.unwrap_or_else(|| unreachable!("no premise, no failure"));
                let missing = needed[n - 1].map(&|v| resolve(&Term::Var(v), &holes));
                let mut with = needed[..n - 1].to_vec();
                with.iter_mut().for_each(|l| *l = l.map(&|v| resolve(&Term::Var(v), &holes)));
                let missing = self.quote_with(node, &missing, &with);
                let help = match needed[n - 1] {
                    Lit::Cmp(..) => "it is not among the facts: show it first with `have`",
                    _ => "it is not among the facts: prove it first, or `split` on it",
                };
                return Err(Diag::new(name.span, format!("`{shown}` needs {missing}")).help(help));
            };
            found = Some(result);
        }
        let (line, holes): (Line, _) = found.expect("tried at least once");
        for step in line.steps {
            self.push(node, step).map_err(|m| Diag::new(name.span, m))?;
        }
        let f = |v: usize| resolve(&hole(v), &holes);
        let instance: Vec<Term> = (0..statement.vars.len()).map(f).collect();
        let unknown = instance.iter().position(|t| {
            let mut vars = Default::default();
            t.vars(&mut vars);
            vars.iter().any(|v| *v >= UNUSED)
        });
        if let Some(i) = unknown {
            let v = &statement.vars[i].name;
            let message = format!("`{shown}`: the value of `{v}` cannot be found");
            return Err(Diag::new(name.span, message));
        }
        let mut evidence = Vec::new();
        for h in &statement.hyps {
            match self.search.evidence(&node.sequent, &h.map(&f)) {
                Some(e) => evidence.push(e),
                None => return Err(Diag::new(name.span, format!("`{shown}` does not apply"))),
            }
        }
        let mut source = source;
        if let Source::Induction(order) = &mut source {
            *order = self.smaller(node, name.span, &statement, &instance, &mut evidence)?;
        }
        self.push_noted(node, Step::Use { source, instance, evidence }, name.span)
    }

    /// Two different results of this call among the facts, from the smallest derivations.
    fn two_results(&self, node: &Node, p: &str, inputs: &[Term]) -> Option<[Term; 2]> {
        let s = &node.sequent;
        let mut found: Vec<(bool, &Term)> = Vec::new();
        for (i, h) in s.hyps().iter().enumerate() {
            if let Lit::Atom(q, args) = h
                && q == p
                && args.starts_with(inputs)
            {
                found.push((!s.is_below(i), args.last()?));
            }
        }
        found.sort_by_key(|(above, _)| *above);
        let (_, first) = *found.first()?;
        let (_, second) = found.iter().find(|(_, t)| *t != first)?;
        Some([first.clone(), (*second).clone()])
    }

    /// Why the induction hypothesis applies.
    fn smaller(
        &self,
        node: &Node,
        span: Span,
        statement: &Statement,
        instance: &[Term],
        evidence: &mut [Evidence],
    ) -> Res<Vec<Evidence>> {
        let s = &node.sequent;
        let (measure, bound) = s.induction().expect("checked by `source`");
        let refuse = |message: String| Diag::new(span, message);
        match measure {
            Measure::Int(v) => self.search.order(s, instance).ok_or_else(|| {
                let value = self.show_term(node, &instance[v]);
                let bound = self.show_term(node, bound);
                refuse(format!("cannot show that {value} is at least 0 and less than {bound}"))
                    .help("the law can only be used on smaller values in its own proof: if this one is, show why with `have`")
            }),
            Measure::Data(v) if instance[v].strictly_inside(bound) => Ok(vec![]),
            Measure::Data(v) => {
                let value = self.show_term(node, &instance[v]);
                let bound = self.show_term(node, bound);
                Err(refuse(format!("{value} is not a part of {bound}"))
                    .help("the law can only be used on smaller values in its own proof"))
            }
            Measure::Derivation(i) => {
                let f = |v: usize| instance[v].clone();
                let l = statement.hyps[i].map(&f);
                let hyps = || s.hyps().iter().enumerate().filter(|(i, _)| s.is_below(*i));
                if let Some((h, _)) = hyps().find(|(_, h)| **h == l) {
                    evidence[i] = Evidence::Hyp(h);
                    return Ok(vec![]);
                }
                let list: Vec<String> = hyps().map(|(_, h)| self.quote(node, h)).collect();
                let d = refuse(format!(
                    "{} is not smaller than the premise of the induction",
                    self.quote(node, &l)
                ));
                Err(match list.is_empty() {
                    true => d.help("nothing smaller is known here"),
                    false => d.help(format!("smaller: {}", list.join(", "))),
                })
            }
        }
    }

    /// What `use` names, with the values that it expects.
    fn source(
        &self,
        node: &Node,
        name: &ast::Name,
        case: Option<&ast::Name>,
    ) -> Res<(Source, Vec<Term>)> {
        let program = self.program();
        let text = &name.text;
        if let Some(case) = case {
            let Some(pred) = program.preds.get(text).filter(|p| p.kind == Kind::Rule) else {
                return Err(Diag::new(name.span, format!("there is no rule `{text}`")));
            };
            let condition = one_condition(text, &case.text);
            if let Some((id, _)) = self.kernel.theorems().find(|(_, t)| t.name() == condition) {
                let header = (0..pred.inputs()).map(Term::Var).collect();
                return Ok((Source::Theorem(id), header));
            }
            let Some(i) = pred.clauses.iter().position(|c| c.name == case.text) else {
                let message = format!("the rule `{text}` has no case `{}`", case.text);
                let all: Vec<String> =
                    pred.clauses.iter().map(|c| format!("`{}`", c.name)).collect();
                let help = format!("its cases are {}", all.join(", "));
                return Err(Diag::new(case.span, message).help(help));
            };
            let header = pred.clauses[i].head[..pred.inputs()].to_vec();
            return Ok((Source::Clause(text.clone(), i), header));
        }
        let own = self.law.promise.as_ref().is_some_and(|(rule, _)| rule == text);
        let law = if own { Some(self.law) } else { None };
        let Some(law) =
            law.or_else(|| program.givens.iter().chain(&program.laws).find(|l| l.name == *text))
        else {
            let d = Diag::new(name.span, format!("there is no law or `given` called `{text}`"));
            return Err(match program.preds.get(text) {
                Some(p) if p.kind == Kind::Rule => {
                    d.help(format!("to apply a case of the rule, write `{text}.case(...)`"))
                }
                _ => d,
            });
        };
        let header = law.header.iter().map(|(_, t)| t.clone()).collect();
        if own || *text == self.law.name {
            if node.sequent.induction().is_none() {
                return Err(Diag::new(name.span, format!("`{text}` is used in its own proof"))
                    .help("this is allowed after `induction`, on smaller values"));
            }
            return Ok((Source::Induction(vec![]), header));
        }
        match self.kernel.theorems().find(|(_, t)| t.name() == text) {
            Some((id, _)) => Ok((Source::Theorem(id), header)),
            None => Err(Diag::new(name.span, format!("`{text}` is not proved at this point"))
                .help("a law can use those that are proved before it in the file")),
        }
    }

    /// Opens the calls and the facts that leave one case.
    fn compute(&mut self, mut node: Node, span: Span) -> Res<Applied> {
        let mut changed = false;
        'rounds: for _ in 0..MAX_OPENED {
            if self.name_goal_call(&mut node) {
                // The name of a sum opens nothing.
                changed |= matches!(node.frames.last(), Some(f) if !matches!(f.step, Step::Let(_)));
                node = self.settle(node);
                continue;
            }
            for h in 0..node.sequent.hyps().len() {
                let Lit::Atom(p, _) = &node.sequent.hyps()[h] else { continue };
                let kind = self.program().preds[p].kind;
                if matches!(kind, Kind::Input | Kind::Type) || node.opened.contains(&h) {
                    continue;
                }
                let step = Step::Unfold(h);
                let children = self.fork(&node, &step, span)?;
                // The cases that the facts exclude. When all of them are, only `cases` shows why.
                let (mut before, mut after, mut next) = (vec![], vec![], None);
                let (mut several, only) = (false, children.len() == 1);
                for c in children {
                    if only {
                        next = Some(c.node);
                        break;
                    }
                    let s = &c.node.sequent;
                    match self.contradiction(s).or_else(|| impossible(s.hyps())) {
                        Some(proof) => {
                            let proof = c.node.close(proof);
                            if next.is_none() { &mut before } else { &mut after }.push(proof);
                        }
                        None if next.is_none() => next = Some(c.node),
                        None => {
                            several = true;
                            break;
                        }
                    }
                }
                let Some(mut next) = next.filter(|_| !several) else { continue };
                node.frames.push(Frame { step, before, after });
                node.frames.append(&mut next.frames);
                next.frames = node.frames;
                next.opened.insert(h);
                node = next;
                changed = true;
                continue 'rounds;
            }
            break;
        }
        if !changed {
            return Err(Diag::new(span, "`compute` finds nothing that leaves a single case")
                .help("choose a case first, with `cases` or `split`"));
        }
        // Names of the rules are taken when they are free.
        for (name, t) in std::mem::take(&mut node.fresh) {
            if !name.is_empty() && !node.names.contains_key(&name) {
                node.names.insert(name, t);
            }
        }
        self.name_rest(&mut node);
        Ok(Applied::One(node))
    }

    /// Names the result of a call of the goal whose arguments are known.
    fn name_goal_call(&self, node: &mut Node) -> bool {
        let mut holes = HashMap::new();
        for g in node.sequent.goals().to_vec() {
            let g = g.map(&|v| resolve(&Term::Var(v), &holes));
            let open: Vec<usize> = g.var_set().into_iter().filter(|v| !node.known(*v)).collect();
            match &g {
                Lit::Atom(p, args) if self.program().preds[p].promise != Promise::None => {
                    let Some((Term::Var(result), inputs)) = args.split_last() else { continue };
                    if open != [*result] {
                        continue;
                    }
                    let before = node.frames.len();
                    let span = self.law.span;
                    let Ok(value) = self.result(node, p, inputs, span) else { continue };
                    if node.frames.len() > before {
                        return true;
                    }
                    holes.insert(*result, value);
                }
                Lit::Cmp(Cmp::Eq, a, b) if open.len() == 1 => {
                    let Some(value) = isolate(a, b, open[0]) else { continue };
                    let before = node.frames.len();
                    let Ok(value) = self.integer_value(node, value, self.law.span) else {
                        continue;
                    };
                    if node.frames.len() > before {
                        return true;
                    }
                    holes.insert(open[0], value);
                }
                _ => {}
            }
        }
        false
    }
}

/// No number satisfies these facts.
fn impossible(hyps: &[Lit]) -> Option<Proof> {
    Some(Proof { step: Step::Absurd(linear::impossible(hyps)?), children: vec![] })
}

/// The name of a tactic that closes a branch, and when it does.
fn closing(kind: &TacticKind) -> (&'static str, &'static str) {
    match kind {
        TacticKind::Exact => ("exact", "the goal is among the facts"),
        TacticKind::Absurd => ("absurd", "two facts contradict each other"),
        _ => ("arith", "the goal follows from the numbers"),
    }
}

enum Applied {
    Done(Proof),
    One(Node),
    Cases(Node, Step, Vec<Child>),
}
