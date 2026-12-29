//! Proves what a program promises: first the results of its functions, then its
//! laws.

use std::collections::BTreeSet;

use crate::core::*;
use crate::diag::{Diag, Severity};
use crate::eval::Evaluator;
use crate::kernel::Kernel;
use crate::search;
use crate::statics::dependency_order;

/// What to do with a statement that has neither a proof nor a counterexample.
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
}

#[derive(Debug, PartialEq)]
pub enum Status {
    /// With the admitted laws the proof depends on.
    Proved(BTreeSet<String>),
    Admitted,
    /// Neither proved nor refuted: see the warnings.
    Unproved,
}

/// Proves every promise and every law. A false one is an error in both modes.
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
    for name in dependency_order(&program) {
        let pred = &program.preds[&name];
        if pred.kind == Kind::Input || pred.promise == Promise::None {
            continue;
        }
        let unique = uniqueness(&name, pred);
        if !establish(&mut kernel, &format!("{name}, one result"), &unique, &Tactic::Auto) {
            diags.push(two_results(&program, &evaluator, &name, pred, &unique));
        }
        if pred.promise == Promise::ExactlyOne {
            let total = totality(&name, pred);
            if !establish(&mut kernel, &format!("{name}, a result"), &total, &Tactic::Auto) {
                diags.push(no_result(&program, &evaluator, &name, pred, &total));
            }
        }
    }
    // A law may use the promises: when one is false, its failure would say little.
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    let mut laws = Vec::new();
    for law in &program.laws {
        let status = match &law.tactic {
            None => {
                if let Some(c) = evaluator.counterexample(&law.statement) {
                    let example = c.show(&program, &law.statement);
                    let message = format!("the admitted law {} is false: {example}", law.name);
                    diags.push(Diag::new(law.span, message));
                }
                if mode == Mode::Strict {
                    let message = format!("the law {} is admitted without a proof", law.name);
                    diags.push(Diag::new(law.span, message).help("strict mode needs a proof"));
                }
                kernel.admit(law);
                Status::Admitted
            }
            Some(tactic) => {
                let proof = search::prove(&kernel, &law.statement, tactic);
                match proof.map(|p| kernel.prove(&law.name, law.statement.clone(), &p)) {
                    Some(Ok(id)) => Status::Proved(kernel.theorem(id).admitted().clone()),
                    // A proof refused by the kernel is a bug of the search. The
                    // law stays unproved.
                    Some(Err(_)) | None => {
                        diags.push(unproved(&program, &evaluator, law));
                        Status::Unproved
                    }
                }
            }
        };
        laws.push(LawReport { name: law.name.clone(), status });
    }
    if mode == Mode::Strict {
        diags.iter_mut().for_each(|d| d.severity = Severity::Error);
    }
    if diags.iter().any(Diag::is_error) {
        return Err(diags);
    }
    Ok(Report { kernel, laws, warnings: diags })
}

fn establish(kernel: &mut Kernel, name: &str, s: &Statement, tactic: &Tactic) -> bool {
    let Some(proof) = search::prove(kernel, s, tactic) else { return false };
    kernel.prove(name, s.clone(), &proof).is_ok()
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

fn unproved(program: &Program, e: &Evaluator, law: &Law) -> Diag {
    match e.counterexample(&law.statement) {
        Some(c) => {
            let example = c.show(program, &law.statement);
            let example =
                if example.is_empty() { "it has no variable to blame".into() } else { example };
            Diag::new(law.span, format!("the law {} is false: {example}", law.name))
        }
        None => Diag::new(law.span, format!("the law {} is not proved", law.name)).warning().help(
            "no small counterexample was found, so it may be true: try `by induction(list)` \
             or `by split(condition)`, or prove an intermediate law first",
        ),
    }
}
