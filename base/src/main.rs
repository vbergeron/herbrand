use std::io::Write;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};

use herbrand::diag::Diag;
use herbrand::source::environment;
use herbrand::verify::{LawReport, Mode, Report, Status};
use herbrand::{check, prolog, query};

use folder::Options;

mod clock;
mod folder;

const USAGE: &str = r#"usage:
  herbrand check FILE          check the program and its proofs
  herbrand prove FILE LAW      show what is left to prove in one law
  herbrand emit FILE           print the Prolog program
  herbrand query FILE QUERY    answer a query with SWI-Prolog, for example
                               'total([{ qty: q?, price: 10 }]) = 50'

  herbrand new FOLDER FILE     put a program in a folder, which keeps its versions and the data
  herbrand rules FOLDER FILE   replace the rules
  herbrand apply FOLDER FILE   apply a file of changes to the data, for example
                                 change "c42 arrives"
                                   + client(c42, Vip)
  herbrand query FOLDER QUERY  the same as with a program, on the data
  herbrand log FOLDER          show every change
  herbrand branch FOLDER NAME  start a branch, to try something
  herbrand merge FOLDER NAME   bring back what a branch has changed

  --strict                     refuse what is not proved, instead of a warning
  --json                       with `prove`, print the same content as JSON
  --branch NAME                in a folder, work on this branch instead of `main`
  --note TEXT                  with `new` and `rules`, say why
  --time TIME                  when it happens, instead of now: 2026-03-01T09:30, in UTC
  --rules-at TIME, --data-at TIME
                               with `query`, use the rules or the data of this time"#;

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
    let (strict, json) = (flag("--strict"), flag("--json"));
    let mut value = |name: &str| {
        let i = args.iter().position(|a| *a == name)?;
        // Without a value, the name stays and the command is not understood.
        (i + 1 < args.len()).then(|| args.drain(i..i + 2).nth(1))?
    };
    let options = Options {
        branch: value("--branch"),
        note: value("--note"),
        time: value("--time"),
        rules_at: value("--rules-at"),
        data_at: value("--data-at"),
    };
    let used = options.used();
    let allowed = |command: &str, folder: bool| match command {
        "new" => &["--note", "--time"][..],
        "rules" => &["--branch", "--note", "--time"],
        "apply" | "merge" => &["--branch", "--time"],
        "log" | "branch" => &["--branch"],
        "query" if folder => &["--branch", "--rules-at", "--data-at"],
        _ => &[],
    };
    if let [command, path, ..] = args.as_slice()
        && let Some(option) =
            used.iter().find(|o| !allowed(command, Path::new(path).is_dir()).contains(o))
    {
        eprintln!("error: {option} has no meaning here\n\n{USAGE}");
        return ExitCode::from(2);
    }
    let (command, path, text) = match args.as_slice() {
        ["log", path] => return folder::run("log", path, "", &options, strict),
        [command @ ("new" | "rules" | "apply" | "branch" | "merge"), path, text] => {
            return folder::run(command, path, text, &options, strict);
        }
        ["query", path, text] if Path::new(path).is_dir() => {
            return folder::run("query", path, text, &options, strict);
        }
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
    // To see what is left to prove, the other laws do not have to be proved.
    let mode = if strict && command != "prove" { Mode::Strict } else { Mode::Normal };
    let report = match check(&source, mode) {
        Ok(report) => report,
        Err(diags) => return fail(&diags, path, &source),
    };
    if command == "prove" {
        return prove(&report, text, path, &source, json);
    }
    // To run a program, where each proof stops does not matter.
    show(&report.warnings, path, &source, command == "check");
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

fn show(diags: &[Diag], path: &str, source: &str, details: bool) {
    for d in diags {
        eprintln!("{}", d.render(path, source));
        if let Some(detail) = d.detail.as_ref().filter(|_| details) {
            eprintln!("{detail}\n");
        }
    }
}

fn fail(diags: &[Diag], path: &str, source: &str) -> ExitCode {
    show(diags, path, source, true);
    ExitCode::FAILURE
}

/// The state of one law, for the person or the agent who writes its proof.
fn prove(report: &Report, name: &str, path: &str, source: &str, json: bool) -> ExitCode {
    let Some(law) = report.laws.iter().chain(&report.proofs).find(|l| l.name == name) else {
        eprintln!("error: there is no law `{name}` in {path}");
        if report.kernel.program().preds.contains_key(name) {
            eprintln!(
                "  help: for the written proof of a promise, `{name}: exists` or `{name}: unique`"
            );
        }
        return ExitCode::from(2);
    };
    let proved = matches!(law.status, Status::Proved(_));
    let states: Vec<&str> = law.problems.iter().filter_map(|d| d.detail.as_deref()).collect();
    // The laws before this one, which a proof can use.
    let proofs = &report.kernel.program().proofs;
    let promise = proofs.iter().find(|(_, p)| p.name() == name);
    let count = promise.map_or(report.laws.len(), |(before, _)| *before);
    let before: Vec<&str> = (report.laws[..count].iter().take_while(|l| l.name != name))
        .filter(|l| matches!(l.status, Status::Proved(_) | Status::Admitted))
        .map(|l| l.name.as_str())
        .collect();
    let environment = match proved {
        true => vec![],
        false => environment(source, &states.join("\n"), &|l| before.contains(&l)),
    };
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
            "{{\"law\": {}, \"proved\": {proved}, \"problems\": [{}], \"environment\": [{}]}}",
            text(name),
            problems.join(", "),
            environment.iter().map(|d| text(d)).collect::<Vec<_>>().join(", ")
        );
    } else {
        for d in &law.problems {
            println!("{}", d.render(path, source));
            if let Some(state) = &d.detail {
                println!("{state}\n");
            }
        }
        if !environment.is_empty() {
            println!("environment\n");
            environment.iter().for_each(|d| println!("{d}\n"));
        }
        print_law(law);
    }
    if proved { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn print_law(law: &LawReport) {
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

fn print_report(report: &Report) {
    report.proofs.iter().chain(&report.laws).for_each(print_law);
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
