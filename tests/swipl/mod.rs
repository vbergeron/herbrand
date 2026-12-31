//! Runs a program with SWI-Prolog.

use std::io::Write;
use std::process::{Command, Stdio};

pub fn available() -> bool {
    let found = Command::new("swipl").arg("--version").stdout(Stdio::null()).status().is_ok();
    // In CI, a missing SWI-Prolog must not look like a success.
    assert!(found || std::env::var_os("CI").is_none(), "swipl is not installed");
    if !found {
        eprintln!("SKIPPED: swipl is not installed");
    }
    found
}

pub fn run(program: &str) -> String {
    let mut child = Command::new("swipl")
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
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // In a thread: Prolog may block on its output before it has read everything.
    let mut stdin = child.stdin.take().unwrap();
    let text = program.to_string();
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    let errors = String::from_utf8(out.stderr).unwrap();
    assert!(errors.is_empty(), "{errors}\n{program}");
    String::from_utf8(out.stdout).unwrap()
}
