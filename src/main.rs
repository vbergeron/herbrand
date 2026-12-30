use std::io::Write;
use std::process::{Command, ExitCode, Stdio};

use herbrand::diag::Diag;
use herbrand::verify::{Mode, Report, Status};
use herbrand::{check, prolog, query};

const USAGE: &str = "usage:
  herbrand check FILE          check the program and prove its laws
  herbrand emit FILE           print the Prolog program
  herbrand query FILE QUERY    answer a query with SWI-Prolog, for example
                               'total([{ qty: q, price: 10 }]) = 50'

  --strict                     refuse what is not proved, instead of a warning
  --explain                    show where each missing proof stops";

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
    let (strict, explain) = (flag("--strict"), flag("--explain"));
    let (command, path, text) = match args.as_slice() {
        [command @ ("check" | "emit"), path] => (*command, *path, ""),
        ["query", path, text] => ("query", *path, *text),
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
        _ if strict => Mode::Strict,
        "query" => Mode::Explore,
        _ => Mode::Normal,
    };
    let report = match check(&source, mode) {
        Ok(report) => report,
        Err(diags) => return fail(&diags, path, &source, explain),
    };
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

fn print_report(report: &Report) {
    for law in &report.laws {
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
