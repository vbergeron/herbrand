//! Runs the examples of `tests/cases/*.herbrand`.
//!
//! A file starts with declarations shared by its examples. Each example starts
//! with a line `=== EXPECTED`, where EXPECTED is one of:
//!
//! - `valid`: the program is well formed. Nothing is said about its proofs.
//! - `error N: TEXT`: the program is refused, with one error on line N of the
//!   example, whose message contains TEXT.
//! - `proved`: every promise and every law is proved.
//! - `unproved: TEXT`: exactly one warning, usually a statement that has no proof, and no
//!   counterexample that this test can find.
//! - `false: TEXT`: exactly one statement is not proved and has a counterexample. Herbrand does
//!   not look for it: this test does. Or the program is refused because of its hypotheses.
//!
//! All the mismatches are reported at once. To run some examples only: `CASE=text cargo test --test cases`.

use std::fmt::Write;
use std::panic::catch_unwind;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use herbrand::core::{Pred, Program, Promise, Statement};
use herbrand::diag::Diag;
use herbrand::search::one_result;
use herbrand::verify::{Mode, Report, Status, title, totality, uniqueness};
use herbrand::{analyse, check};

mod worlds;

use worlds::counterexample;

/// Far above the usual time (a few milliseconds): a search that explodes.
const SLOW: Duration = Duration::from_secs(5);

struct Case<'a> {
    /// The line of the header, from 1.
    line: usize,
    expected: &'a str,
    /// The shared declarations and the example, at the same lines as in the file.
    source: String,
}

fn cases(text: &str) -> Vec<Case<'_>> {
    let lines: Vec<&str> = text.lines().collect();
    let headers: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].starts_with("===")).collect();
    let shared = headers.first().copied().unwrap_or(lines.len());
    let build = |(k, start): (usize, &usize)| {
        let end = headers.get(k + 1).copied().unwrap_or(lines.len());
        let mut source = String::new();
        for (i, line) in lines[..end].iter().enumerate() {
            let kept = i < shared || i > *start;
            source += if kept { line } else { "" };
            source += "\n";
        }
        Case { line: start + 1, expected: lines[*start][3..].trim(), source }
    };
    headers.iter().enumerate().map(build).collect()
}

/// The statements that are not proved and have a counterexample. A law may use the promises: when
/// one of them is false, nothing is said about the laws.
fn refuted(report: &Report) -> Vec<String> {
    let program: &Program = report.kernel.program();
    let proved = |name: &str| report.kernel.theorems().any(|(_, t)| t.name() == name);
    let example = |s: &Statement| counterexample(program, s).map(|c| (c.show(program, s), c));
    let two = |name: &str, pred: &Pred| {
        let (shown, c) = example(&uniqueness(name, pred))?;
        let result = |i: usize| program.show(&c.values[&(pred.inputs() + i)], &|_| "_".into());
        let (name, a, b) = (title(name, pred), result(0), result(1));
        Some(format!("{name} gives two results, {a} and {b}, for {shown}"))
    };
    let none = |name: &str, pred: &Pred| {
        let (shown, _) = example(&totality(name, pred))?;
        let ty = &pred.params[pred.inputs()].ty;
        Some(format!(
            "{} promises a result (: {ty}), but no case covers {shown}",
            title(name, pred)
        ))
    };
    let mut found = Vec::new();
    for (name, pred) in &program.preds {
        if pred.promise != Promise::None && !proved(&one_result(name)) {
            found.extend(two(name, pred));
        }
        if pred.promise == Promise::ExactlyOne && !proved(&format!("{name}, a result")) {
            found.extend(none(name, pred));
        }
    }
    if found.is_empty() {
        for (law, l) in program.laws.iter().zip(&report.laws) {
            if !matches!(l.status, Status::Proved(_))
                && let Some((shown, _)) = example(&law.statement)
            {
                let admitted = if l.status == Status::Admitted { "admitted " } else { "" };
                found.push(format!("the {admitted}law {} is false: {shown}", l.name));
            }
        }
    }
    found
}

/// What happens, written like an expectation.
fn outcome(case: &Case, only_form: bool) -> String {
    let one = |kind: &str, diags: &[Diag]| match diags {
        [d] => format!("{kind}: {}", d.message),
        _ => {
            let all: Vec<&str> = diags.iter().map(|d| d.message.as_str()).collect();
            format!("{} problems: {}", diags.len(), all.join(" / "))
        }
    };
    if let Err(diags) = analyse(&case.source) {
        let line = diags[0].span.line.saturating_sub(case.line);
        return one(&format!("error {line}"), &diags);
    }
    if only_form {
        return "valid".into();
    }
    match check(&case.source, Mode::Normal) {
        Err(diags) => one("false", &diags),
        Ok(report) if !refuted(&report).is_empty() => match refuted(&report).as_slice() {
            [one] => format!("false: {one}"),
            all => format!("{} problems: {}", all.len(), all.join(" / ")),
        },
        Ok(report) if !report.warnings.is_empty() => {
            let mut text = one("unproved", &report.warnings);
            for detail in report.warnings.iter().filter_map(|d| d.detail.as_ref()) {
                write!(text, "\n{detail}").unwrap();
            }
            text
        }
        Ok(report) => match report
            .laws
            .iter()
            .chain(&report.proofs)
            .find(|l| l.status != Status::Proved([].into()))
        {
            Some(law) => format!("{} is {:?}", law.name, law.status),
            None => "proved".into(),
        },
    }
}

/// Explains the difference between what is expected and what happens.
fn mismatch(case: &Case) -> Option<String> {
    let start = Instant::now();
    let only_form = case.expected == "valid" || case.expected.starts_with("error ");
    let Ok(actual) = catch_unwind(|| outcome(case, only_form)) else {
        return Some("the program crashed: see the message above".into());
    };
    if start.elapsed() > SLOW {
        return Some(format!("too slow: {:.1?}", start.elapsed()));
    }
    let matches = match case.expected.split_once(": ") {
        Some((kind, text)) => {
            let first = actual.lines().next().unwrap_or("");
            first.strip_prefix(kind).is_some_and(|m| m.starts_with(": ") && m.contains(text))
        }
        None => ["valid", "proved"].contains(&case.expected) && actual == case.expected,
    };
    if matches {
        return None;
    }
    let wrong_example = !case.expected.starts_with("error") && actual.starts_with("error");
    let hint = if wrong_example { "the example itself is not well formed\n" } else { "" };
    let actual = actual.replace('\n', "\n            ");
    Some(format!("{hint}  expected: {}\n  actual:   {actual}", case.expected))
}

#[test]
fn cases_give_the_expected_result() {
    let filter = std::env::var("CASE").unwrap_or_default();
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/cases");
    let mut paths: Vec<_> =
        std::fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().path()).collect();
    paths.sort();
    let texts: Vec<(String, String)> = paths
        .iter()
        .map(|p| {
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read_to_string(p).unwrap())
        })
        .collect();
    let mut jobs = Vec::new();
    for (name, text) in &texts {
        let all = cases(text);
        assert!(!all.is_empty(), "{name} has no example");
        jobs.extend(all.into_iter().map(|case| (name, case)));
    }
    let example = |case: &Case| {
        let lines: Vec<&str> = case.source.lines().skip(case.line).collect();
        lines.join("\n").trim_end().to_string()
    };
    jobs.retain(|(name, case)| {
        [name, case.expected, &example(case)].iter().any(|t| t.contains(&filter))
    });
    let count = jobs.len();
    // Each thread takes the next example, and the failures keep their order.
    let next = AtomicUsize::new(0);
    let work = || {
        let mut failures = Vec::new();
        while let Some((name, case)) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
            if let Some(m) = mismatch(case) {
                let text = format!("\ntests/cases/{name}:{}\n{}\n{m}\n", case.line, example(case));
                failures.push((*name, case.line, text));
            }
        }
        failures
    };
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut failures: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    failures.sort();
    let failures: String = failures.into_iter().map(|(_, _, text)| text).collect();
    println!("{count} examples");
    assert!(count > 0, "no example contains {filter:?}");
    assert!(failures.is_empty(), "{failures}");
}

/// The harness must notice a wrong expectation of every kind.
#[test]
fn a_wrong_expectation_is_reported() {
    let kinds = ["valid", "error 1: `y`", "proved", "unproved: square", "false: l is false"];
    let examples = [
        ("law l(n): n > 0", vec![0, 4]),
        ("law l(n): n > y", vec![1]),
        ("law l(n): n + 0 = n proof auto", vec![0, 2]),
        ("law square(n): n * n >= 0 proof ?", vec![0, 3]),
        ("admit law square(n): n * n >= 0", vec![0]),
        ("law l(n): n > 0\nlaw m(n): n > 1", vec![0]),
        ("law l(n): n > y\nlaw m(n): n > y", vec![]),
    ];
    for (example, right) in examples {
        for (i, kind) in kinds.iter().enumerate() {
            let text = format!("symbol Shared\n=== {kind}\n{example}\n=== proved\n");
            let all = cases(&text);
            assert_eq!(all.len(), 2);
            assert_eq!(mismatch(&all[0]).is_none(), right.contains(&i), "{kind}\n{example}");
        }
    }
    for text in ["=== prooved\n", "=== \n", "=== error: x\nlaw l(n): n > y"] {
        assert!(mismatch(&cases(text)[0]).is_some(), "{text}");
    }
    let wrong_line = "=== error 2: `y`\nlaw l(n): n > y";
    assert!(mismatch(&cases(wrong_line)[0]).is_some());
}
