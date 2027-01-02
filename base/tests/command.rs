//! The command, as it is used.

use std::process::Command;

#[path = "../../tests/swipl/mod.rs"]
#[allow(dead_code)]
mod swipl;

/// A law without a proof does not change the answers: it is a warning, and an error in
/// strict mode.
#[test]
fn strict_mode_answers_only_when_every_law_is_proved() {
    if !swipl::available() {
        return;
    }
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../book/examples/unproved.herbrand");
    let ask = |options: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_herbrand"));
        let out =
            command.args(["query", file, "shipping(60) = s?"]).args(options).output().unwrap();
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (out.status.success(), text(out.stdout), text(out.stderr))
    };
    let (ok, answer, message) = ask(&[]);
    assert!(ok && answer == "s? = 0\n" && message.starts_with("warning: the law small"));
    let (ok, answer, message) = ask(&["--strict"]);
    assert!(!ok && answer.is_empty() && message.starts_with("error: the law small"));
}

const SHOP: &str = "symbol Person
type Segment = Vip | Standard
input client(id: Person, segment: Segment)
input points(id: Person, n: Nat)
given one_segment(c, s, t): client(c, s), client(c, t) -> s = t
given one_total(c, m, n): points(c, m), points(c, n) -> m = n
rule rebate(c: Person): Nat?
| vip: client(c, Vip) -> rebate(c) = 10
| other: client(c, Standard) -> rebate(c) = 0
action promote(c: Person)
| enough: client(c, Standard), points(c, n), n >= 100 -> - client(c, Standard), + client(c, Vip)
action promote_all(min: Nat)
| each: client(c, Standard), points(c, n), n >= min -> - client(c, Standard), + client(c, Vip)
action spend(c: Person, n: Nat)
| only: points(c, m) -> - points(c, m), + points(c, m - n)
";

const START: &str = r#"change "Two customers"
  + client(c42, Standard)
  + points(c42, 120)
  + client("c-50", Standard)
  + points("c-50", 30)
"#;

/// A directory with files, deleted at the end.
struct Place(std::path::PathBuf);

impl Place {
    /// Contains `shop.herbrand`, and the folder `shop` with two customers.
    fn new(test: &str) -> Place {
        let name = format!("herbrand-command-{test}-{}", std::process::id());
        let place = Place(std::env::temp_dir().join(name));
        let _ = std::fs::remove_dir_all(&place.0);
        std::fs::create_dir(&place.0).unwrap();
        place.write("shop.herbrand", SHOP);
        place.ok(&["new", "shop", "shop.herbrand", "--time", "2026-01-01"]);
        place.write("start", START);
        place.ok(&["apply", "shop", "start", "--time", "2026-01-10"]);
        place
    }

    fn write(&self, file: &str, text: &str) {
        std::fs::write(self.0.join(file), text).unwrap();
    }

    /// Did it succeed, and what it prints: the errors first.
    fn run(&self, args: &[&str]) -> (bool, String) {
        let mut command = Command::new(env!("CARGO_BIN_EXE_herbrand"));
        let out = command.args(args).current_dir(&self.0).output().unwrap();
        let text = [out.stderr, out.stdout].map(|b| String::from_utf8(b).unwrap()).concat();
        (out.status.success(), text)
    }

    fn ok(&self, args: &[&str]) -> String {
        let (ok, text) = self.run(args);
        assert!(ok, "{args:?}\n{text}");
        text
    }

    fn fails(&self, args: &[&str], message: &str) {
        let (ok, text) = self.run(args);
        assert!(!ok && text.contains(message), "{args:?}\nexpected: {message}\n{text}");
    }

    fn apply(&self, effects: &str) -> (bool, String) {
        self.write("change", &format!("change \"test\"\n{effects}"));
        self.run(&["apply", "shop", "change", "--time", "2026-02-01"])
    }
}

impl Drop for Place {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Each one is refused, and records nothing: the history at the end is the one of the start.
#[test]
fn a_change_that_makes_no_sense_is_refused() {
    let place = Place::new("refused");
    let before = place.ok(&["log", "shop"]);
    for (effects, message) in [
        ("+ client(c42, Standard)", "client(c42, Standard) is already there"),
        ("- client(c42, Vip)", "help: there is client(c42, Standard)"),
        ("+ client(c1, Vip)\n- client(c1, Vip)", "client(c1, Vip) is not there"),
        ("+ rebate(c42, 1)", "`rebate` is not an `input`"),
        ("+ promote(c42)", "`promote` is not an `input`"),
        ("client(c42, Vip)", "`client` is not an action"),
        ("rebate(c42)", "`rebate` is not an action"),
        ("promot(c42)", "`promot` is not declared"),
        ("+ clients(c42)", "`clients` is not declared"),
        ("+ client(c1)", "`client` takes 2 arguments, found 1"),
        ("+ client(c?, Vip)", "only plain values"),
        ("+ client(_, Vip)", "only plain values"),
        ("+ points(c1, 1 + 1)", "only plain values"),
        ("+ points(c1, rebate(c42))", "only plain values"),
        ("+ points(c1, -1)", "expected a value of type Nat, found -1"),
        ("spend(c42, -1)", "expected a value of type Nat, found -1"),
        ("+ client(c1, vip)", "expected a value of type Segment"),
        ("+ client(Vip, Vip)", "expected a value of type Person"),
        ("+ client(c1, Vip) - client(c42, Standard)", "expected the end of the line"),
        ("", "this change does nothing"),
        ("+ not client(c1, Vip)", "expected an `input`"),
        // Not enough points: `m - n` is not a `Nat`, so the case does not apply.
        ("spend(c42, 121)", "no case of the action applies to spend(c42, 121)"),
        ("promote(c1)", "no case of the action applies to promote(c1)"),
        // It reads the data as it was before the change.
        ("+ client(c1, Standard)\n+ points(c1, 500)\npromote(c1)", "no case of the action"),
        // 0 points are taken: the same row would be added and removed.
        ("spend(c42, 0)", "points(c42, 120) is already there"),
    ] {
        let (ok, text) = place.apply(effects);
        assert!(!ok && text.contains(message), "{effects}\nexpected: {message}\n{text}");
        assert_eq!(text.matches("error: ").count(), 1, "{effects}\n{text}");
    }
    // The second change is wrong, so the first one is not recorded either.
    let (ok, text) = place.apply("+ client(c1, Vip)\nchange \"wrong\"\n- client(c2, Vip)");
    assert!(!ok && text.contains("change \"wrong\": client(c2, Vip) is not there"), "{text}");
    for (file, message) in [
        ("", "expected `change`, found the end of the file"),
        ("+ client(c1, Vip)", "expected `change`, found `+`"),
        ("change promotion\n+ client(c1, Vip)", "expected the name of the change"),
        (SHOP, "expected `change`, found the keyword `symbol`"),
    ] {
        place.write("change", file);
        place.fails(&["apply", "shop", "change"], message);
    }
    place.fails(&["apply", "shop", "start", "--time", "2026-01-09"], "already there");
    place.write("change", "change \"old\"\n+ client(c1, Vip)");
    let late = "the time 2026-01-09T23:59:59 is before the last version, of 2026-01-10T23:59:59";
    place.fails(&["apply", "shop", "change", "--time", "2026-01-09"], late);
    place.fails(&["rules", "shop", "shop.herbrand", "--time", "2026-01-09"], late);
    assert_eq!(place.ok(&["log", "shop"]), before);
}

#[test]
fn actions_choose_rows_and_changes_follow_each_other() {
    let place = Place::new("actions");
    // The effects of two actions are put together. In one change, both read the state before.
    let (ok, text) = place.apply("promote(c42)\nspend(c42, 100)");
    assert!(ok && text == "test: +2 -2\n", "{text}");
    // In two changes, the second one sees the first.
    let (ok, text) =
        place.apply("+ client(c1, Standard)\n+ points(c1, 500)\nchange \"then\"\npromote(c1)");
    assert!(ok && text == "test: +2 -0\nthen: +1 -1\n", "{text}");
    let (ok, text) = place.apply("spend(c42, 5)\nchange \"then\"\nspend(c42, 5)");
    assert!(ok && text == "test: +1 -1\nthen: +1 -1\n", "{text}");
    // An action can find all its rows. The same effect given twice counts once.
    let (ok, text) = place.apply("promote_all(30)\npromote_all(0)\n- client(\"c-50\", Standard)");
    assert!(ok && text == "test: +1 -1\n", "{text}");
    let log = place.ok(&["log", "shop"]);
    let end = "change \"test\"\n  - client(\"c-50\", Standard)\n  + client(\"c-50\", Vip)\n";
    assert!(log.ends_with(end), "{log}");

    // Taking points twice from the same total breaks a `given`. This is recorded.
    let (ok, text) = place.apply("spend(c1, 100)\nspend(c1, 200)");
    let why = "in conflict: `one_total` is broken by the data: c = c1, m = 300, n = 400";
    assert!(!ok && text == format!("test: +2 -1\n{why}\n"), "{text}");
    // Then an action cannot run: its conditions would read wrong data.
    let (ok, text) = place.apply("spend(c42, 1)");
    assert!(!ok && text.contains("runs an action, which needs valid data"), "{text}");
    // Solving the conflict and going on, in the same file.
    let (ok, text) = place.apply("- points(c1, 300)\nchange \"on\"\nspend(c1, 400)");
    assert!(ok && text == "test: +0 -1\non: +1 -1\n", "{text}");

    // The history is itself a file of changes. Applied to a new folder, it gives the same.
    let log = place.ok(&["log", "shop"]);
    assert!(log.contains(&format!("# {why}")), "{log}");
    place.write("log", &log);
    place.ok(&["new", "again", "shop.herbrand"]);
    place.ok(&["apply", "again", "log"]);
    let changes = |log: String| {
        let kept: Vec<String> =
            log.lines().filter(|l| !l.starts_with('#')).map(String::from).collect();
        kept.join("\n")
    };
    assert_eq!(changes(place.ok(&["log", "again"])), changes(log));
}

/// Checking a `given` stops after some work. An action must not.
#[test]
fn an_action_reads_all_the_data() {
    let place = Place::new("many");
    let rows = |i| format!("+ client(d{i}, Standard)\n+ points(d{i}, {i})\n");
    let (ok, _) = place.apply(&(0..21_000).map(rows).collect::<String>());
    assert!(ok);
    let (ok, text) = place.apply("promote_all(1000)");
    assert!(ok && text == "test: +20000 -20000\n", "{text}");
}

#[test]
fn a_branch_tries_other_rules() {
    let place = Place::new("branch");
    place.ok(&["branch", "shop", "trial", "--branch", "main"]);
    place.fails(&["branch", "shop", "trial"], "the branch `trial` already exists");
    // Another rate, and a new input, which starts without rows.
    let trial = SHOP.replace("rebate(c) = 10", "rebate(c) = 15") + "input blocked(id: Person)\n";
    place.write("trial.herbrand", &trial);
    let on = ["--branch", "trial"];
    let rules = ["rules", "shop", "trial.herbrand", "--time", "2026-02-01", "--note", "more"];
    assert_eq!(place.ok(&[&rules[..], &on].concat()), "new rules on trial\n");
    place.write("change", "change \"blocks c42\"\n+ blocked(c42)\npromote(c42)");
    place.ok(&[&["apply", "shop", "change", "--time", "2026-02-02"][..], &on].concat());
    place.fails(&["apply", "shop", "change"], "`blocked` is not declared");
    let ask = |more: &[&str]| place.run(&[&["query", "shop", "rebate(c42) = r?"], more].concat()).1;
    let swipl = swipl::available();
    if swipl {
        assert_eq!(ask(&[]), "r? = 0\n");
        assert_eq!(ask(&on), "r? = 15\n");
        // In January, nobody had said who is blocked.
        let missing = "error: the data does not suit the rules: there is no data for `blocked`\n";
        assert_eq!(ask(&["--branch", "trial", "--data-at", "2026-01-31"]), missing);
        // The rules of January do not know `blocked`, and do not need it.
        assert_eq!(ask(&["--branch", "trial", "--rules-at", "2026-01-31"]), "r? = 10\n");
    }
    let (ok, text) = place.run(&["merge", "shop", "trial", "--time", "2026-02-01"]);
    assert!(!ok && text.contains("is before the last version"), "{text}");
    assert_eq!(
        place.ok(&["merge", "shop", "trial", "--time", "2026-02-03"]),
        "main: merged trial\n"
    );
    assert_eq!(place.ok(&["merge", "shop", "trial"]), "main: nothing new in trial\n");
    if swipl {
        assert_eq!(ask(&[]), "r? = 15\n");
        assert_eq!(ask(&["--data-at", "2026-01-31", "--rules-at", "2026-01-31"]), "r? = 0\n");
        let early = "error: the branch `main` had no version yet at 2025-12-31T23:59:59\n";
        assert_eq!(ask(&["--data-at", "2025-12-31"]), early);
    }
    let log = place.ok(&["log", "shop"]);
    assert!(log.contains("# 2026-02-03T23:59:59  rules  merge trial  (blocked, rebate)\n"));

    // The input still has a row: taking it away would lose it.
    let (ok, text) = place.run(&["rules", "shop", "shop.herbrand", "--time", "2026-02-04"]);
    let why = "`blocked` is not an `input` of the program";
    assert!(!ok && text.contains("the data does not suit them") && text.contains(why), "{text}");
    place.ok(&["rules", "shop", "trial.herbrand", "--time", "2026-02-05"]);
    place.write("change", "change \"empty\"\n- blocked(c42)");
    place.ok(&["apply", "shop", "change", "--time", "2026-02-06"]);
    place.ok(&["rules", "shop", "shop.herbrand", "--time", "2026-02-07"]);
}

#[test]
fn rules_in_conflict_say_so() {
    let place = Place::new("rules");
    let law = |limit| format!("{SHOP}law small(c): rebate(c) = r -> r <= {limit}\nproof auto\n");
    // A law lists its variables, so this is refused when it is checked, not when it is read.
    place.write("wrong.herbrand", &law(20));
    let rules = ["rules", "shop", "wrong.herbrand"];
    place.fails(&rules, "in conflict: law small: the variable `r` is not declared");
    place.fails(&["apply", "shop", "start"], "the rules are in conflict");
    place.write("wrong.herbrand", &law(5).replace("small(c)", "small(c, r)"));
    place.fails(&rules, "in conflict: the law small");
    place.write("change", "change \"on\"\n+ client(c1, Vip)");
    place.ok(&["apply", "shop", "change"]);
    if swipl::available() {
        let (ok, text) = place.run(&["query", "shop", "rebate(c1) = r?"]);
        assert!(ok && text.starts_with("warning: the rules are in conflict: the law small"));
        assert!(text.ends_with("\nr? = 10\n"), "{text}");
        place.fails(&["query", "shop", "rebate(c1) = r?", "--strict"], "error: the rules are in");
    }
    place.write("wrong.herbrand", "rule (");
    place.fails(&rules, "error: expected a name, found `(`\n --> wrong.herbrand:1:6");
    place.fails(&["new", "other", "wrong.herbrand"], "expected a name");
    assert!(!place.0.join("other").exists());
}

#[test]
fn an_option_without_meaning_is_refused() {
    let place = Place::new("options");
    for args in [
        &["query", "shop", "1 = 1", "--time", "2026-01-01"][..],
        &["check", "shop.herbrand", "--branch", "main"],
        &["query", "shop.herbrand", "1 = 1", "--data-at", "2026-01-01"],
        &["log", "shop", "--note", "why"],
        &["log", "shop", "--branch"],
        &["log", "shop", "--branch", "main", "--branch", "main"],
    ] {
        let (ok, text) = place.run(args);
        assert!(!ok && text.contains("usage:"), "{args:?}\n{text}");
    }
    place.fails(&["query", "shop", "1 = 1", "--data-at", "today"], "`today` is not a time");
    place.fails(&["log", "nothing"], "there is no folder nothing");
    place.fails(&["log", "shop", "--branch", "other"], "there is no branch `other`");
}

/// Rules without data. Their proofs rely a lot on arithmetic.
#[test]
fn the_larger_examples_are_proved() {
    for (name, laws) in [("exchange", 10), ("income_tax", 19)] {
        let file = format!("{}/../examples/{name}/rules.herbrand", env!("CARGO_MANIFEST_DIR"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_herbrand"));
        let out = command.args(["check", "--strict", &file]).output().unwrap();
        let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
        assert!(out.status.success(), "{name}\n{text}");
        assert_eq!(text.matches("proved ").count(), laws, "{name}\n{text}");
    }
}
