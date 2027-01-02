//! Proves what a program promises: first the results of its functions, then its
//! laws.

use std::collections::BTreeSet;

use crate::ast::{Half, LawProof, Script, Tactic, TacticKind};
use crate::core::*;
use crate::diag::{Diag, Severity};
use crate::eval::{Evaluator, World};
use crate::kernel::{Kernel, Proof, Step};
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
    diags.extend(empty_types(&program, &kernel));
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    keep_conditions(&program, &mut kernel);
    let mut promises = Promises::new(&program);
    promises.search(&mut kernel, &mut diags);
    let lost = lost_results(&program, &kernel);
    if !lost.is_empty() {
        return Err(lost);
    }
    // A law may use the promises: when one is false, its failure would say little.
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    diags.extend(empty_inputs(&program, &kernel));
    let mut laws = Vec::new();
    for law in &program.laws {
        let report = judge(&mut kernel, law, mode);
        diags.extend(report.problems.iter().cloned());
        if let Some((rule, half)) = &law.promise {
            promises.written(rule, *half);
            promises.search(&mut kernel, &mut diags);
        }
        laws.push(report);
    }
    if mode == Mode::Strict {
        diags.iter_mut().for_each(|d| d.severity = Severity::Error);
    }
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    // Even in strict mode: the author cannot prove that some data exists, only give it.
    diags.extend(doubt);
    Ok(Report { kernel, laws, warnings: diags })
}

/// Checks the proof of a law.
fn judge(kernel: &mut Kernel, law: &Law, mode: Mode) -> LawReport {
    let about =
        |d: Diag| Diag { message: format!("{}: {}", law.title(), d.message), ..d }.warning();
    let mut problems = Vec::new();
    let status = match &law.proof {
        LawProof::Admitted => {
            if mode == Mode::Strict {
                let message = format!("{} is admitted without a proof", law.title());
                problems.push(Diag::new(law.span, message).help("strict mode needs a proof"));
            }
            kernel.admit(law);
            Status::Admitted
        }
        LawProof::Missing => {
            let message = format!("{} has no proof", law.title());
            let d = Diag::new(law.span, message).warning().help(
                "write `proof` and its tactics after the law, or `proof auto` to search for one",
            );
            let hole = Tactic { span: law.span, kind: TacticKind::Hole };
            let empty = Script { tactics: vec![hole], branches: vec![] };
            let detail = script::run(kernel, law, &empty).problems.pop().and_then(|p| p.detail);
            problems.push(Diag { detail, ..d });
            Status::Unproved
        }
        LawProof::Script(script) => {
            let outcome = script::run(kernel, law, script);
            if let Some(proof) = outcome.proof {
                let id = kernel.prove(&law.name, law.statement.clone(), &proof).expect(REFUSED);
                problems.extend(outcome.superfluous.into_iter().map(about));
                let on = kernel.theorem(id).admitted().clone();
                if on.is_empty() && is_absurd(&law.statement) {
                    let message = format!("{} proves a contradiction", law.title());
                    problems.push(Diag::new(law.span, message).help(CONTRADICTORY));
                }
                Status::Proved(on)
            } else {
                problems.extend(outcome.problems.into_iter().map(about));
                Status::Unproved
            }
        }
    };
    LawReport { name: law.name.clone(), status, problems }
}

const CONTRADICTORY: &str = "from these hypotheses, everything can be proved: correct one `given`";

struct Obligation {
    name: String,
    half: Half,
    statement: Statement,
    /// A law states it: the search does not try it.
    written: bool,
}

impl Obligation {
    /// The name of the theorem, the same as that of the written law.
    fn title(&self) -> String {
        self.half.law(&self.name)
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
                    let law = Some((name.clone(), half));
                    let written = program.laws.iter().any(|l| l.promise == law);
                    left.push(Obligation { name: name.clone(), half, statement, written });
                };
                add(Half::Unique, uniqueness(program, name));
                if pred.promise == Promise::ExactlyOne {
                    add(Half::Defined, totality(program, name));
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
                        Half::Defined => None,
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
                    Half::Defined => no_result,
                    Half::Unique => two_results,
                };
                let d = describe(&o.name, &self.program.preds[&o.name]);
                diags.push(explain(d, self.program, &o.statement, &stuck));
            }
        }
    }

    /// The law that states this promise has been judged.
    fn written(&mut self, rule: &str, half: Half) {
        for group in &mut self.groups {
            let before = group.left.len();
            group.left.retain(|o| o.name != rule || o.half != half);
            group.changed |= group.left.len() < before;
        }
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
            let closed = |hyps: Vec<Lit>, goal: Lit| {
                Statement::new(program, vec![], hyps, vec![], vec![goal])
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
        let any = Lit::Atom(name.clone(), (0..pred.params.len()).map(Term::Var).collect());
        let never = Lit::Cmp(Cmp::Eq, Expr::int(0), Expr::int(1));
        let nothing = Statement::new(program, pred.params.clone(), vec![any], vec![], vec![never]);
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

/// The record types whose conditions contradict each other: every law about them would be
/// proved.
fn empty_types(program: &Program, kernel: &Kernel) -> Vec<Diag> {
    let mut diags = Vec::new();
    for (name, def) in &program.types {
        let TypeDef::Record(r) = def else { continue };
        let fields = r.fields.iter().map(|(f, ty)| Var { name: f.clone(), ty: ty.clone() });
        let all = r.conditions.iter().map(|c| c.lit.clone()).collect();
        let never = Lit::Cmp(Cmp::Eq, Expr::int(0), Expr::int(1));
        let nothing = Statement::new(program, fields.collect(), all, vec![], vec![never]);
        if !r.conditions.is_empty() && search::prove(kernel, &nothing).is_ok() {
            let message = format!("no value of type `{name}` can be built");
            diags.push(Diag::new(r.span, message).help("its conditions contradict each other"));
        }
    }
    diags
}

/// The theorems that say what the header of a rule promises about its result. Each case
/// contains these conditions, so they only need to be read there.
fn keep_conditions(program: &Program, kernel: &mut Kernel) {
    for (name, pred) in &program.preds {
        let Some(Var { ty: Ty::Named(ty), .. }) = pred.params.get(pred.inputs()) else { continue };
        let Some(TypeDef::Record(result)) = program.types.get(ty) else { continue };
        if *ty != result_type(name) {
            continue;
        }
        let n = pred.inputs();
        let mut vars = pred.params[..n].to_vec();
        vars.extend(result.fields.iter().map(|(f, ty)| Var { name: f.clone(), ty: ty.clone() }));
        let mut args: Vec<Term> = (0..n).map(Term::Var).collect();
        args.push(Term::Con(ty.clone(), (n..vars.len()).map(Term::Var).collect()));
        let call = Lit::Atom(name.clone(), args);
        for c in program.result_conditions(name) {
            let s = Statement::new(program, vars.clone(), vec![call.clone()], vec![], vec![c.lit]);
            let step = Step::Unfold(s.types.len());
            let cases = kernel.start(&s).step(kernel, &step).expect("it is a call of a rule");
            let cases = cases.iter().map(|s| search::finish(kernel, s).ok());
            if let Some(children) = cases.collect() {
                let title = search::one_condition(name, &c.name);
                kernel.prove(&title, s, &Proof { step, children }).expect(REFUSED);
            }
        }
    }
}

/// The cases whose result may not have its type. Such a result would not exist, and nothing
/// would say so.
fn lost_results(program: &Program, kernel: &Kernel) -> Vec<Diag> {
    let mut diags = Vec::new();
    for (name, pred) in &program.preds {
        for c in &pred.clauses {
            let (types, kept) = c.types.split_at(c.types.len() - c.kept.len());
            for (what, l) in c.kept.iter().zip(kept) {
                let s = Statement {
                    vars: c.vars.clone(),
                    types: types.to_vec(),
                    hyps: c.body.clone(),
                    ex: vec![],
                    goals: vec![l.clone()],
                    ex_types: vec![],
                };
                let Err(stuck) = search::prove(kernel, &s) else { continue };
                let shown = shown(program, c, l);
                let place = place(name, &c.name);
                let message = format!("{place}: the result may not satisfy {what}: {shown}");
                let d = Diag::new(c.span, message).help(
                    "this result would be lost: add the condition to the case, or one that implies it",
                );
                diags.push(explain(d, program, &s, &stuck));
            }
        }
    }
    diags
}

/// A variable of a case: its name, or the call that gives its value.
fn written(program: &Program, c: &Clause, v: usize) -> String {
    if !c.vars[v].name.is_empty() {
        return c.vars[v].name.clone();
    }
    let call = c.body.iter().find_map(|l| match l {
        Lit::Atom(p, args) if args.last() == Some(&Term::Var(v)) => {
            let inputs = args.len() - 1;
            // A call only depends on the variables that come before its result.
            let plain = args[..inputs].iter().all(|t| {
                let mut vars = BTreeSet::new();
                t.vars(&mut vars);
                !vars.contains(&v)
            });
            (plain && program.preds[p].promise != Promise::None).then(|| (p, &args[..inputs]))
        }
        _ => None,
    });
    match call {
        Some((p, inputs)) => program.show_call(p, inputs, &|v| written(program, c, v)),
        None => format!("_{v}"),
    }
}

/// A condition on the result of a case, as the author would write it.
fn shown(program: &Program, c: &Clause, l: &Lit) -> String {
    let value = |e: &Expr| {
        let Expr::Term(Term::Var(v)) = e else { return e.clone() };
        let named = !c.vars[*v].name.is_empty();
        let definition = c.body.iter().find_map(|l| match l {
            Lit::Cmp(Cmp::Eq, a, b) if a == e => Some(b.clone()),
            _ => None,
        });
        definition.filter(|_| !named).unwrap_or(e.clone())
    };
    let l = match l {
        Lit::Cmp(op, a, b) => Lit::Cmp(*op, value(a), value(b)),
        _ => l.clone(),
    };
    format!("`{}`", program.show_lit(&l, &|v| written(program, c, v)))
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
        Lit::Atom(..) => program.goes_without_saying(l),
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

/// The name of a relation as the user knows it.
pub fn title(name: &str, pred: &Pred) -> String {
    if pred.kind == Kind::Append { "`++`".into() } else { format!("`{name}`") }
}

fn two_results(name: &str, pred: &Pred) -> Diag {
    let message = format!("cannot prove that {} gives at most one result", title(name, pred));
    Diag::new(pred.span, message)
        .help(format!(
            "make the cases exclude each other, state a `given` about the inputs, or write `law {name} is unique`"
        ))
        .warning()
}

fn no_result(name: &str, pred: &Pred) -> Diag {
    let ty = &pred.params[pred.inputs()].ty;
    let title = title(name, pred);
    let message = format!("{title} promises a result (: {ty}), but this could not be proved");
    Diag::new(pred.span, message)
        .help(format!("add a case, declare the result as {ty}?, or write `law {name} is defined`"))
        .warning()
}
