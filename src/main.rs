use std::process::ExitCode;

use herbrand::ast::Decl;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, path] = args.as_slice() else {
        return usage();
    };
    if command != "check" {
        return usage();
    }
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    match herbrand::check(&source) {
        Ok(program) => {
            let count = |f: fn(&Decl) -> bool| program.decls.iter().filter(|d| f(d)).count();
            println!(
                "syntax and types are valid: {} rules, {} laws",
                count(|d| matches!(d, Decl::Rule { .. })),
                count(|d| matches!(d, Decl::Law { .. })),
            );
            println!("not checked yet: modes, negation, termination, cases, laws");
            ExitCode::SUCCESS
        }
        Err(diags) => {
            for d in &diags {
                eprintln!("{}", d.render(path, &source));
            }
            ExitCode::FAILURE
        }
    }
}

fn usage() -> ExitCode {
    eprintln!("usage: herbrand check FILE.herbrand");
    ExitCode::from(2)
}
