//! Proves what a program promises: first the results of its functions, then its
//! laws.

use std::collections::BTreeSet;

use crate::ast::LawProof;
use crate::core::*;
use crate::diag::{Diag, Severity};
use crate::eval::Evaluator;
use crate::kernel::Kernel;
use crate::script;
use crate::search::{self, Stuck};
use crate::statics::dependency_order;

/// What to do with a statement that has neither a proof nor a counterexample.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// To ask questions: a false law is only a warning, because it does not
    /// change what the rules compute. A false promise stays an error.
    Explore,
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
    /// Neither proved nor refuted: see the warnings.
    Unproved,
    /// A counterexample exists. Only in `Mode::Explore`: otherwise it is an error.
    Refuted,
}

/// Proves every promise and every law.
pub fn verify(program: Program, mode: Mode) -> Result<Report, Vec<Diag>> {
    let mut kernel = Kernel::new(program.clone());
    let evaluator = Evaluator::new(&program);
    let mut diags = Vec::new();
    // From hypotheses that contradict each other, everything could be proved.
    if let Some(g) = program.givens.first()
        && !evaluator.has_world()
    {
        let message = "no small data satisfies the hypotheses of this program";
        return Err(vec![
            Diag::new(g.span, message).help("one `given` may contradict another one, or a fact"),
        ]);
    }
    for g in &program.givens {
        kernel.assume_given(g);
    }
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
                    let d = describe(&program, &evaluator, &name, pred, &statement);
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
            LawProof::Admitted => match evaluator.counterexample(&law.statement) {
                Some(c) => {
                    let example = c.show(&program, &law.statement);
                    let message = format!("the admitted law {} is false: {example}", law.name);
                    diags.push(Diag::new(law.span, message));
                    Status::Refuted
                }
                None => {
                    if mode == Mode::Strict {
                        let message = format!("the law {} is admitted without a proof", law.name);
                        diags.push(Diag::new(law.span, message).help("strict mode needs a proof"));
                    }
                    kernel.admit(law);
                    Status::Admitted
                }
            },
            LawProof::Missing => refuted(&program, &evaluator, law, &mut diags).unwrap_or_else(|| {
                let message = format!("the law {} has no proof", law.name);
                diags.push(Diag::new(law.span, message).warning().help(
                    "write `proof` and its tactics after the law, or `proof auto` to search for one",
                ));
                Status::Unproved
            }),
            LawProof::Script(script) => {
                let outcome = script::run(&kernel, law, script);
                if let Some(proof) = outcome.proof {
                    let id = kernel.prove(&law.name, law.statement.clone(), &proof).expect(REFUSED);
                    diags.extend(outcome.superfluous.into_iter().map(|d| about(law, d)));
                    Status::Proved(kernel.theorem(id).admitted().clone())
                } else {
                    refuted(&program, &evaluator, law, &mut diags).unwrap_or_else(|| {
                        diags.extend(outcome.problems.into_iter().map(|d| about(law, d)));
                        Status::Unproved
                    })
                }
            }
        };
        if mode == Mode::Explore {
            diags[from..].iter_mut().for_each(|d| d.severity = Severity::Warning);
        }
        laws.push(LawReport { name: law.name.clone(), status, problems: diags[from..].to_vec() });
    }
    if mode == Mode::Strict {
        diags.iter_mut().for_each(|d| d.severity = Severity::Error);
    }
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    Ok(Report { kernel, laws, warnings: diags })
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

/// Adds the situation in which the search stopped, unless the statement is false.
fn explain(d: Diag, program: &Program, s: &Statement, stuck: &Stuck) -> Diag {
    if d.is_error() {
        return d;
    }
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
fn uniqueness(name: &str, pred: &Pred) -> Statement {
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
fn totality(name: &str, pred: &Pred) -> Statement {
    let n = pred.inputs();
    Statement {
        vars: pred.params[..n].to_vec(),
        hyps: vec![],
        ex: vec![pred.params[n].clone()],
        goals: vec![Lit::Atom(name.into(), (0..=n).map(Term::Var).collect())],
    }
}

/// The name of a relation as the user knows it.
fn title(name: &str, pred: &Pred) -> String {
    if pred.kind == Kind::Append { "`++`".into() } else { format!("`{name}`") }
}

fn two_results(program: &Program, e: &Evaluator, name: &str, pred: &Pred, s: &Statement) -> Diag {
    let title = title(name, pred);
    let Some(c) = e.counterexample(s) else {
        return Diag::new(pred.span, format!("cannot prove that {title} gives at most one result"))
            .help("make the cases exclude each other, or state a `given` about the inputs")
            .warning();
    };
    let n = pred.inputs();
    let show = |v: usize| program.show(&c.values[&v], &|_| "_".into());
    Diag::new(
        pred.span,
        format!(
            "{title} gives two results, {} and {}, for {}",
            show(n),
            show(n + 1),
            c.show(program, s)
        ),
    )
    .help("make the cases exclude each other, or state a `given` about the inputs")
}

fn no_result(program: &Program, e: &Evaluator, name: &str, pred: &Pred, s: &Statement) -> Diag {
    let title = title(name, pred);
    let ty = &pred.params[pred.inputs()].ty;
    let help = format!("add a case, or declare the result as {ty}?");
    let promise = format!("{title} promises a result (: {ty}), but");
    match e.counterexample(s) {
        Some(c) => Diag::new(pred.span, format!("{promise} no case covers {}", c.show(program, s))),
        None => Diag::new(pred.span, format!("{promise} this could not be proved")).warning(),
    }
    .help(help)
}

/// Reports a law that has a counterexample.
fn refuted(program: &Program, e: &Evaluator, law: &Law, diags: &mut Vec<Diag>) -> Option<Status> {
    let mut example = e.counterexample(&law.statement)?.show(program, &law.statement);
    if example.is_empty() {
        example = "it has no variable to blame".into();
    }
    diags.push(Diag::new(law.span, format!("the law {} is false: {example}", law.name)));
    Some(Status::Refuted)
}

/// A remark on the proof of a law.
fn about(law: &Law, d: Diag) -> Diag {
    Diag { message: format!("the law {}: {}", law.name, d.message), ..d }.warning()
}
