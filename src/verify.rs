//! Proves what a program promises: first the results of its functions, then its
//! laws.

use std::collections::BTreeSet;

use crate::ast::{LawProof, Script, Tactic, TacticKind};
use crate::core::*;
use crate::diag::{Diag, Severity};
use crate::eval::{Evaluator, World};
use crate::kernel::Kernel;
use crate::script;
use crate::search::{self, Stuck};
use crate::statics::dependency_order;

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
    for group in dependency_order(&program) {
        let mut promises = Vec::new();
        for name in group {
            let pred = &program.preds[&name];
            if pred.kind == Kind::Input || pred.promise == Promise::None {
                continue;
            }
            promises.push((name.clone(), pred, false, uniqueness(&name, pred)));
            if pred.promise == Promise::ExactlyOne {
                let total = totality(&name, pred);
                promises.push((name, pred, true, total));
            }
        }
        // Rules that call each other need each other's promises, in an order that
        // is not known: try again as long as something new gets proved.
        loop {
            let mut left = Vec::new();
            let before = promises.len();
            for (name, pred, total, statement) in promises {
                let title =
                    if total { format!("{name}, a result") } else { search::one_result(&name) };
                let simple = match total {
                    true => None,
                    false => search::compose(&kernel, &name, &statement).ok(),
                };
                if let Some(proof) = simple {
                    kernel.prove(&title, statement, &proof).expect(REFUSED);
                } else if let Err(stuck) = establish(&mut kernel, &title, &statement) {
                    left.push(((name, pred, total, statement), stuck));
                }
            }
            if left.is_empty() {
                break;
            }
            if left.len() == before {
                for ((name, pred, total, statement), stuck) in left {
                    let describe = if total { no_result } else { two_results };
                    let d = describe(&name, pred);
                    diags.push(explain(d, &program, &statement, &stuck));
                }
                break;
            }
            promises = left.into_iter().map(|(p, _)| p).collect();
        }
    }
    // A law may use the promises: when one is false, its failure would say little.
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    diags.extend(empty_inputs(&program, &kernel));
    let mut laws = Vec::new();
    for law in &program.laws {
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
                    diags.extend(outcome.superfluous.into_iter().map(|d| about(law, d)));
                    let on = kernel.theorem(id).admitted().clone();
                    if on.is_empty() && is_absurd(&law.statement) {
                        let message = format!("the law {} proves a contradiction", law.name);
                        diags.push(Diag::new(law.span, message).help(CONTRADICTORY));
                    }
                    Status::Proved(on)
                } else {
                    diags.extend(outcome.problems.into_iter().map(|d| about(law, d)));
                    Status::Unproved
                }
            }
        };
        laws.push(LawReport { name: law.name.clone(), status, problems: diags[from..].to_vec() });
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

const CONTRADICTORY: &str = "from these hypotheses, everything can be proved: correct one `given`";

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
        .help("make the cases exclude each other, or state a `given` about the inputs")
        .warning()
}

fn no_result(name: &str, pred: &Pred) -> Diag {
    let ty = &pred.params[pred.inputs()].ty;
    let title = title(name, pred);
    let message = format!("{title} promises a result (: {ty}), but this could not be proved");
    Diag::new(pred.span, message)
        .help(format!("add a case, or declare the result as {ty}?"))
        .warning()
}

/// A remark on the proof of a law.
fn about(law: &Law, d: Diag) -> Diag {
    Diag { message: format!("the law {}: {}", law.name, d.message), ..d }.warning()
}
