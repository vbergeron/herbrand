//! What the book prints is true: its programs are files in `book/examples`, and each
//! command shown, in `book/sessions`, is run again here.
//!
//! After a change of the messages: `UPDATE=1 cargo test -p herbrand-base --test book`, then
//! read the diff. The text around a session may no longer match it.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn files(dir: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../book").join(dir);
    let mut all: Vec<PathBuf> = dir.read_dir().unwrap().map(|e| e.unwrap().path()).collect();
    all.sort();
    all
}

fn stem(path: &Path) -> &str {
    path.file_stem().unwrap().to_str().unwrap()
}

/// Splits on spaces, except between single quotes.
fn arguments(command: &str) -> Vec<String> {
    let quoted = command.split('\'').enumerate();
    quoted
        .flat_map(|(i, part)| match i % 2 {
            0 => part.split_whitespace().map(String::from).collect(),
            _ => vec![part.to_string()],
        })
        .collect()
}

/// The warnings and errors come first, as in a terminal.
fn run(args: &[String], examples: &Path) -> String {
    let exe = env!("CARGO_BIN_EXE_herbrand");
    let out = Command::new(exe).args(args).current_dir(examples).output().unwrap();
    [out.stderr, out.stdout].map(|b| String::from_utf8(b).unwrap()).concat()
}

#[test]
fn the_sessions_are_real() {
    let swipl = Command::new("swipl").arg("--version").output().is_ok();
    let mut wrong = String::new();
    // The sessions write here. They are in the order of their names, and can continue each other.
    let place = std::env::temp_dir().join(format!("herbrand-book-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&place);
    std::fs::create_dir(&place).unwrap();
    for file in files("examples") {
        std::fs::copy(&file, place.join(file.file_name().unwrap())).unwrap();
    }
    for path in files("sessions") {
        let shown = std::fs::read_to_string(&path).unwrap();
        if shown.contains("$ herbrand query") && !swipl {
            eprintln!("skipped: {} needs swipl", path.display());
            continue;
        }
        let mut real = String::new();
        for line in shown.lines().filter(|l| l.starts_with("$ ")) {
            let args = line.strip_prefix("$ herbrand ").expect(line);
            real += &format!("{line}\n{}\n\n", run(&arguments(args), &place).trim_end());
        }
        let real = format!("{}\n", real.trim_end());
        if real != shown {
            if std::env::var_os("UPDATE").is_some() {
                std::fs::write(&path, real).unwrap();
            } else {
                wrong += &format!("{}\n--- shown\n{shown}--- real\n{real}\n", path.display());
            }
        }
    }
    std::fs::remove_dir_all(&place).unwrap();
    assert!(wrong.is_empty(), "{wrong}");
}

/// An example or a session that nothing uses would not be read by anyone, and a program
/// written in a chapter would not be checked.
#[test]
fn nothing_escapes_the_checks() {
    let read = |p: &PathBuf| std::fs::read_to_string(p).unwrap();
    let chapters: String = files("chapters").iter().map(read).collect();
    let sessions: String = files("sessions").iter().map(read).collect();
    let mut errors = BTreeSet::new();
    for path in files("examples") {
        if !sessions.contains(&format!(" {}", path.file_name().unwrap().to_str().unwrap())) {
            errors.insert(format!("no session runs {}", path.display()));
        }
    }
    for path in files("sessions") {
        if !chapters.contains(&format!("#session(\"{}\")", stem(&path))) {
            errors.insert(format!("no chapter shows {}", path.display()));
        }
    }
    for path in files("chapters") {
        let text = read(&path);
        for (i, line) in text.lines().enumerate() {
            let planned = i > 0 && text.lines().nth(i - 1) == Some("#planned[");
            if line.trim_start().starts_with("```herbrand") && !planned {
                let place = format!("{}:{}", path.display(), i + 1);
                errors.insert(format!("{place}: a program is shown with #code, or #planned"));
            }
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}
