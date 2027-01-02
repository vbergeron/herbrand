//! Proves what a program promises: first the results of its functions, then its
//! laws.

use std::collections::BTreeSet;

use crate::ast::{Half, LawProof, PromiseProof, Script, Tactic, TacticKind};
use crate::core::*;
use crate::diag::{Diag, Severity};
use crate::eval::{Evaluator, World};
use crate::kernel::Kernel;
use crate::script;
use crate::search::{self, Stuck};
use crate::statics::{below, dependency_order};

/// What to do with a statement that is not proved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// It is a warning. Nothing relies on it: it is not a theorem.
    Normal,
    /// It is an error, and so is an admitted law. For releases.
    Strict,
}

pub struct Report {
    pub kernel: Kernel,
    pub laws: Vec<LawReport>,
    /// The promises that have a written proof. Their names are like `total: exists`.
    pub proofs: Vec<LawReport>,
    pub warnings: Vec<Diag>,
}

pub struct LawReport {
    pub name: String,
    pub status: Status,
    /// Its warnings, also among those of the report.
    pub problems: Vec<Diag>,
}

#[derive(Debug, PartialEq)]
pub enum Status {
    /// With the admitted laws the proof depends on.
    Proved(BTreeSet<String>),
    Admitted,
    /// This does not say that it is false: see the warnings.
    Unproved,
}

/// Proves every promise and every law.
pub fn verify(program: Program, mode: Mode) -> Result<Report, Vec<Diag>> {
    let mut kernel = Kernel::new(program.clone());
    let mut diags = Vec::new();
    for g in &program.givens {
        kernel.assume_given(g);
    }
    let doubt = match contradiction(&program, &kernel) {
        Some(d) if d.is_error() => return Err(vec![d]),
        doubt => doubt,
    };
    let mut promises = Promises::new(&program);
    promises.search(&mut kernel, &mut diags);
    // A law may use the promises: when one is false, its failure would say little.
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    diags.extend(empty_inputs(&program, &kernel));
    let mut laws = Vec::new();
    let mut proofs = Vec::new();
    for (i, law) in program.laws.iter().enumerate() {
        for (_, proof) in program.proofs.iter().filter(|(before, _)| *before == i) {
            proofs.push(promises.proof(&mut kernel, proof, &mut diags));
        }
        let from = diags.len();
        let status = match &law.proof {
            LawProof::Admitted => {
                if mode == Mode::Strict {
                    let message = format!("the law {} is admitted without a proof", law.name);
                    diags.push(Diag::new(law.span, message).help("strict mode needs a proof"));
                }
                kernel.admit(law);
                Status::Admitted
            }
            LawProof::Missing => {
                let message = format!("the law {} has no proof", law.name);
                let d = Diag::new(law.span, message).warning().help(
                    "write `proof` and its tactics after the law, or `proof auto` to search for one",
                );
                let hole = Tactic { span: law.span, kind: TacticKind::Hole };
                let empty = Script { tactics: vec![hole], branches: vec![] };
                let detail =
                    script::run(&kernel, law, &empty).problems.pop().and_then(|p| p.detail);
                diags.push(Diag { detail, ..d });
                Status::Unproved
            }
            LawProof::Script(script) => {
                let outcome = script::run(&kernel, law, script);
                if let Some(proof) = outcome.proof {
                    let id = kernel.prove(&law.name, law.statement.clone(), &proof).expect(REFUSED);
                    diags.extend(outcome.superfluous.into_iter().map(|d| about(&law.name, d)));
                    let on = kernel.theorem(id).admitted().clone();
                    if on.is_empty() && is_absurd(&law.statement) {
                        let message = format!("the law {} proves a contradiction", law.name);
                        diags.push(Diag::new(law.span, message).help(CONTRADICTORY));
                    }
                    Status::Proved(on)
                } else {
                    diags.extend(outcome.problems.into_iter().map(|d| about(&law.name, d)));
                    Status::Unproved
                }
            }
        };
        laws.push(LawReport { name: law.name.clone(), status, problems: diags[from..].to_vec() });
    }
    for (_, proof) in program.proofs.iter().filter(|(before, _)| *before == program.laws.len()) {
        proofs.push(promises.proof(&mut kernel, proof, &mut diags));
    }
    if mode == Mode::Strict {
        diags.iter_mut().for_each(|d| d.severity = Severity::Error);
    }
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    // Even in strict mode: the author cannot prove that some data exists, only give it.
    diags.extend(doubt);
    Ok(Report { kernel, laws, proofs, warnings: diags })
}

const CONTRADICTORY: &str = "from these hypotheses, everything can be proved: correct one `given`";

struct Obligation {
    name: String,
    half: Half,
    statement: Statement,
    /// Its proof is written: the search does not try it.
    written: bool,
}

impl Obligation {
    /// The name of the theorem.
    fn title(&self) -> String {
        match self.half {
            Half::Exists => format!("{}, a result", self.name),
            Half::Unique => search::one_result(&self.name),
        }
    }
}

/// The promises of relations that call each other.
struct Group {
    names: BTreeSet<String>,
    /// The other relations that they call, directly or not.
    below: BTreeSet<String>,
    left: Vec<Obligation>,
    /// Something new is known since the last search.
    changed: bool,
}

/// What is not proved yet, in the order of the calls.
struct Promises<'a> {
    program: &'a Program,
    groups: Vec<Group>,
}

impl<'a> Promises<'a> {
    fn new(program: &'a Program) -> Self {
        let group = |names: Vec<String>| {
            let mut left = Vec::new();
            for name in &names {
                let pred = &program.preds[name];
                if pred.kind == Kind::Input || pred.promise == Promise::None {
                    continue;
                }
                let mut add = |half, statement| {
                    let same = |p: &PromiseProof| p.rule.text == *name && p.half == half;
                    let written = program.proofs.iter().any(|(_, p)| same(p));
                    left.push(Obligation { name: name.clone(), half, statement, written });
                };
                add(Half::Unique, uniqueness(name, pred));
                if pred.promise == Promise::ExactlyOne {
                    add(Half::Exists, totality(name, pred));
                }
            }
            let names: BTreeSet<String> = names.into_iter().collect();
            let below = names.iter().flat_map(|n| below(program, n)).collect();
            Group { below: &below - &names, names, left, changed: true }
        };
        Promises { program, groups: dependency_order(program).into_iter().map(group).collect() }
    }

    /// Searches what has no written proof. A rule waits for the written proofs of those that it
    /// calls: before, the search would fail for this reason only.
    fn search(&mut self, kernel: &mut Kernel, diags: &mut Vec<Diag>) {
        for i in 0..self.groups.len() {
            let (before, rest) = self.groups.split_at_mut(i);
            let group = &mut rest[0];
            let waits = |g: &Group| !g.left.is_empty() && !g.names.is_disjoint(&group.below);
            if !group.changed || before.iter().any(waits) {
                continue;
            }
            group.changed = false;
            let (written, mut searched): (Vec<_>, Vec<_>) =
                std::mem::take(&mut group.left).into_iter().partition(|o| o.written);
            // Rules that call each other need each other's promises, in an order that
            // is not known: try again as long as something new gets proved.
            let failed = loop {
                let before = searched.len();
                let mut failed = Vec::new();
                for o in searched {
                    let simple = match o.half {
                        Half::Exists => None,
                        Half::Unique => search::compose(kernel, &o.name, &o.statement).ok(),
                    };
                    if let Some(proof) = simple {
                        kernel.prove(&o.title(), o.statement, &proof).expect(REFUSED);
                    } else if let Err(stuck) = establish(kernel, &o.title(), &o.statement) {
                        failed.push((o, stuck));
                    }
                }
                if failed.is_empty() || failed.len() == before {
                    break failed;
                }
                searched = failed.into_iter().map(|(o, _)| o).collect();
            };
            if !written.is_empty() {
                group.left = written.into_iter().chain(failed.into_iter().map(|f| f.0)).collect();
                continue;
            }
            for (o, stuck) in failed {
                let describe = match o.half {
                    Half::Exists => no_result,
                    Half::Unique => two_results,
                };
                let d = describe(&o.name, &self.program.preds[&o.name]);
                diags.push(explain(d, self.program, &o.statement, &stuck));
            }
        }
    }

    /// Runs a written proof, then searches what was waiting for it.
    fn proof(
        &mut self,
        kernel: &mut Kernel,
        proof: &PromiseProof,
        diags: &mut Vec<Diag>,
    ) -> LawReport {
        let same = |o: &Obligation| o.name == proof.rule.text && o.half == proof.half;
        let mut groups = self.groups.iter_mut();
        let (group, i) = groups
            .find_map(|g| g.left.iter().position(same).map(|i| (g, i)))
            .expect("each promise has at most one proof");
        let o = group.left.remove(i);
        group.changed = true;
        let outcome = script::run_promise(kernel, proof, &o.statement);
        let name = proof.name();
        let about = |d: Diag| Diag { message: format!("{name}: {}", d.message), ..d }.warning();
        let (status, problems) = match outcome.proof {
            Some(p) => {
                let id = kernel.prove(&o.title(), o.statement, &p).expect(REFUSED);
                let on = kernel.theorem(id).admitted().clone();
                (Status::Proved(on), outcome.superfluous)
            }
            None => (Status::Unproved, outcome.problems),
        };
        let problems: Vec<Diag> = problems.into_iter().map(about).collect();
        diags.extend(problems.iter().cloned());
        self.search(kernel, diags);
        LawReport { name, status, problems }
    }
}

/// A law without premises, whose conclusion is never true, such as `0 = 1`.
fn is_absurd(s: &Statement) -> bool {
    let never = |l: &Lit| {
        matches!(l, Lit::Cmp(..)) && crate::linear::absurd(std::slice::from_ref(l)).is_some()
    };
    s.hyps.is_empty() && s.goals.iter().any(never)
}

/// From hypotheses that contradict each other, everything could be proved.
///
/// When they hold without any data, they do not. Otherwise, one `given` is broken by the facts
/// of the program: if the kernel shows that its premises always hold, and that they are absurd,
/// no data can help.
fn contradiction(program: &Program, kernel: &Kernel) -> Option<Diag> {
    let evaluator = Evaluator::new(program);
    let empty = World::new();
    let mut doubt = None;
    for g in &program.givens {
        let broken = evaluator.broken(&empty, &g.statement, 20_000);
        if let Ok(None) = broken {
            continue;
        }
        if let Ok(Some(values)) = broken {
            let value = |v: usize| values.get(&v).cloned().unwrap_or(Term::Var(v));
            let premises: Vec<Lit> = g.statement.all_hyps().iter().map(|l| l.map(&value)).collect();
            let closed = |hyps: Vec<Lit>, goal: Lit| Statement {
                vars: vec![],
                hyps,
                ex: vec![],
                goals: vec![goal],
            };
            let holds = |s: Statement| establish(&mut kernel.clone(), "contradiction", &s).is_ok();
            let never = Lit::Cmp(Cmp::Eq, Expr::int(0), Expr::int(1));
            if premises.iter().all(|l| holds(closed(vec![], l.clone())))
                && holds(closed(premises, never))
            {
                let message = format!("the hypothesis {} contradicts the program", g.name);
                return Some(Diag::new(g.span, message).help(CONTRADICTORY));
            }
        }
        let message = format!("the hypothesis {} does not hold without data", g.name);
        doubt.get_or_insert(Diag::new(g.span, message).warning().help(
            "nothing shows that some data satisfies it: if none does, every law would be proved",
        ));
    }
    doubt
}

/// The inputs that no data can fill, according to the `given`s. Any law about
/// them is proved, and says nothing. Each warning relies on a proof.
fn empty_inputs(program: &Program, kernel: &Kernel) -> Vec<Diag> {
    let mut diags = Vec::new();
    for (name, pred) in &program.preds {
        let used = |g: &&Law| {
            let mut hyps = g.statement.hyps.iter();
            hyps.any(|h| matches!(h, Lit::Atom(p, _) if p == name))
        };
        let Some(given) = program.givens.iter().rfind(used) else { continue };
        if pred.kind != Kind::Input {
            continue;
        }
        let nothing = Statement {
            vars: pred.params.clone(),
            hyps: vec![Lit::Atom(name.clone(), (0..pred.params.len()).map(Term::Var).collect())],
            ex: vec![],
            goals: vec![Lit::Cmp(Cmp::Eq, Expr::int(0), Expr::int(1))],
        };
        // Not kept as a theorem: the laws must not depend on this check.
        if establish(&mut kernel.clone(), name, &nothing).is_ok() {
            let message = format!("the hypotheses do not allow any data in `{name}`");
            diags.push(Diag::new(given.span, message).warning().help(
                "one `given` may contradict another one; every law about this input would be proved",
            ));
        }
    }
    diags
}

/// The search builds its proofs with the steps of the kernel: a refusal is a bug.
const REFUSED: &str = "the kernel refused a proof built by the search";

fn establish(kernel: &mut Kernel, name: &str, s: &Statement) -> Result<(), Box<Stuck>> {
    let proof = search::prove(kernel, s)?;
    kernel.prove(name, s.clone(), &proof).expect(REFUSED);
    Ok(())
}

/// Adds the situation in which the search stopped.
fn explain(d: Diag, program: &Program, s: &Statement, stuck: &Stuck) -> Diag {
    let name = |v: usize| match s.vars.iter().chain(&s.ex).nth(v) {
        Some(var) if !var.name.is_empty() => var.name.clone(),
        _ => format!("_{v}"),
    };
    let show = |l: &Lit| program.show_lit(l, &name);
    let trivial = |l: &Lit| match l {
        Lit::Eq(a, b) => a == b,
        Lit::Cmp(_, a, b) => a == b,
        _ => false,
    };
    let mut lines = Vec::new();
    for h in stuck.sequent.hyps().iter().filter(|h| !trivial(h)).map(show) {
        if !lines.contains(&h) {
            lines.push(h);
        }
    }
    let goals: Vec<String> = stuck.sequent.goals().iter().map(show).collect();
    let limit = if stuck.out_of_budget { " (out of steps)" } else { "" };
    let known = if lines.is_empty() { "nothing".into() } else { lines.join("\n    ") };
    let detail = format!(
        "stuck{limit}, knowing\n    {known}\nwhen looking for\n    {}",
        goals.join("\n    ")
    );
    Diag { detail: Some(detail), ..d }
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

/// The name of a relation as the user knows it.
pub fn title(name: &str, pred: &Pred) -> String {
    if pred.kind == Kind::Append { "`++`".into() } else { format!("`{name}`") }
}

fn two_results(name: &str, pred: &Pred) -> Diag {
    let message = format!("cannot prove that {} gives at most one result", title(name, pred));
    Diag::new(pred.span, message)
        .help(format!(
            "make the cases exclude each other, state a `given` about the inputs, or write `proof {name}: unique`"
        ))
        .warning()
}

fn no_result(name: &str, pred: &Pred) -> Diag {
    let ty = &pred.params[pred.inputs()].ty;
    let title = title(name, pred);
    let message = format!("{title} promises a result (: {ty}), but this could not be proved");
    Diag::new(pred.span, message)
        .help(format!("add a case, declare the result as {ty}?, or write `proof {name}: exists`"))
        .warning()
}

/// A remark on the proof of a law.
fn about(law: &str, d: Diag) -> Diag {
    Diag { message: format!("the law {law}: {}", d.message), ..d }.warning()
}
