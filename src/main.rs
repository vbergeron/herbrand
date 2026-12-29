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

  --strict                     refuse what is not proved, instead of a warning";

/// Answers printed for one query.
const LIMIT: usize = 10;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut args: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut mode = Mode::Normal;
    if let Some(i) = args.iter().position(|a| *a == "--strict") {
        args.remove(i);
        mode = Mode::Strict;
    }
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
    // A false statement stops here; an unproved one gives a warning.
    let report = match check(&source, mode) {
        Ok(report) => report,
        Err(diags) => return fail(&diags, path, &source),
    };
    report.warnings.iter().for_each(|d| eprintln!("{}", d.render(path, &source)));
    match command {
        "check" => print_report(&report),
        "emit" => print!("{}", prolog::emit(report.kernel.program())),
        _ => match query(&source, text, LIMIT) {
            Ok(program) => return run(&program),
            Err(diags) => return fail(&diags, "query", text),
        },
    }
    ExitCode::SUCCESS
}

fn fail(diags: &[Diag], path: &str, source: &str) -> ExitCode {
    diags.iter().for_each(|d| eprintln!("{}", d.render(path, source)));
    ExitCode::FAILURE
}

fn print_report(report: &Report) {
    for law in &report.laws {
        match &law.status {
            Status::Admitted => println!("ADMITTED  {} (no proof)", law.name),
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
