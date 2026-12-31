use std::io::Write;
use std::process::{Command, ExitCode, Stdio};

use herbrand::diag::Diag;
use herbrand::verify::{LawReport, Mode, Report, Status};
use herbrand::{check, prolog, query};

const USAGE: &str = "usage:
  herbrand check FILE          check the program and its proofs
  herbrand prove FILE LAW      show what is left to prove in one law
  herbrand emit FILE           print the Prolog program
  herbrand query FILE QUERY    answer a query with SWI-Prolog, for example
                               'total([{ qty: q?, price: 10 }]) = 50'

  --strict                     refuse what is not proved, instead of a warning
  --explain                    show where each missing proof stops
  --json                       with `prove`, print the same content as JSON";

/// Answers printed for one query.
const LIMIT: usize = 10;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut args: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut flag = |name: &str| {
        let before = args.len();
        args.retain(|a| *a != name);
        args.len() < before
    };
    let (strict, explain, json) = (flag("--strict"), flag("--explain"), flag("--json"));
    let (command, path, text) = match args.as_slice() {
        [command @ ("check" | "emit"), path] => (*command, *path, ""),
        [command @ ("query" | "prove"), path, text] => (*command, *path, *text),
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let mode = match command {
        "prove" => Mode::Explore,
        _ if strict => Mode::Strict,
        "query" => Mode::Explore,
        _ => Mode::Normal,
    };
    let report = match check(&source, mode) {
        Ok(report) => report,
        Err(diags) => return fail(&diags, path, &source, explain),
    };
    if command == "prove" {
        return prove(&report, text, path, &source, json);
    }
    show(&report.warnings, path, &source, explain);
    match command {
        "check" => print_report(&report),
        "emit" => print!("{}", prolog::emit(report.kernel.program())),
        _ => match query(&source, text, LIMIT) {
            Ok(program) => return run(&program),
            Err(diags) => return fail(&diags, "query", text, false),
        },
    }
    ExitCode::SUCCESS
}

fn show(diags: &[Diag], path: &str, source: &str, explain: bool) {
    for d in diags {
        eprintln!("{}", d.render(path, source));
        if let Some(detail) = d.detail.as_ref().filter(|_| explain) {
            eprintln!("{detail}\n");
        }
    }
}

fn fail(diags: &[Diag], path: &str, source: &str, explain: bool) -> ExitCode {
    show(diags, path, source, explain);
    ExitCode::FAILURE
}

/// The state of one law, for the person or the agent who writes its proof.
fn prove(report: &Report, name: &str, path: &str, source: &str, json: bool) -> ExitCode {
    let Some(law) = report.laws.iter().find(|l| l.name == name) else {
        eprintln!("error: there is no law `{name}` in {path}");
        return ExitCode::from(2);
    };
    let proved = matches!(law.status, Status::Proved(_));
    if json {
        let text = |s: &str| {
            let mut out = String::from('"');
            for c in s.chars() {
                match c {
                    '"' | '\\' => out.extend(['\\', c]),
                    '\n' => out += "\\n",
                    c if c < ' ' => out += &format!("\\u{:04x}", c as u32),
                    c => out.push(c),
                }
            }
            out + "\""
        };
        let option = |s: &Option<String>| s.as_ref().map_or("null".into(), |s| text(s));
        let problems: Vec<String> = law
            .problems
            .iter()
            .map(|d| {
                format!(
                    "{{\"line\": {}, \"column\": {}, \"message\": {}, \"help\": {}, \"state\": {}}}",
                    d.span.line,
                    d.span.col,
                    text(&d.message),
                    option(&d.help),
                    option(&d.detail)
                )
            })
            .collect();
        println!(
            "{{\"law\": {}, \"proved\": {proved}, \"problems\": [{}]}}",
            text(name),
            problems.join(", ")
        );
    } else {
        for d in &law.problems {
            println!("{}", d.render(path, source));
            if let Some(state) = &d.detail {
                println!("{state}\n");
            }
        }
        print_law(law);
    }
    if proved { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn print_law(law: &LawReport) {
    match &law.status {
        Status::Admitted => println!("ADMITTED  {} (no proof)", law.name),
        Status::Refuted => println!("FALSE     {}", law.name),
        Status::Unproved => println!("UNPROVED  {}", law.name),
        Status::Proved(on) if on.is_empty() => println!("proved    {}", law.name),
        Status::Proved(on) => {
            let on: Vec<_> = on.iter().map(String::as_str).collect();
            println!("proved    {} (if {} holds)", law.name, on.join(", "));
        }
    }
}

fn print_report(report: &Report) {
    report.laws.iter().for_each(print_law);
    match report.warnings.len() {
        0 => println!("ok"),
        n => println!("ok, with {n} warning{}", if n == 1 { "" } else { "s" }),
    }
}

/// Gives the program to SWI-Prolog on its standard input.
fn run(program: &str) -> ExitCode {
    let child = Command::new("swipl")
        .args([
            "-q",
            "-f",
            "none",
            "-g",
            "load_files(user:program, [stream(user_input)])",
            "-t",
            "halt",
        ])
        .stdin(Stdio::piped())
        .spawn();
    let mut child = match child {
        Ok(child) => child,
        Err(e) => {
            eprintln!("error: cannot start SWI-Prolog (swipl): {e}");
            return ExitCode::from(2);
        }
    };
    let written = child.stdin.take().expect("piped above").write_all(program.as_bytes());
    match (written, child.wait()) {
        (Ok(()), Ok(status)) if status.success() => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}
