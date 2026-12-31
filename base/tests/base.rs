//! Rules and data in a folder, each with a time of its own.

use std::path::PathBuf;

use herbrand::data::Row;
use herbrand::eval::Random;
use herbrand::rules::Rules;
use herbrand_base::{Answer, At, Base, Error, Note};
use herbrand_history::{Changes, Id, Refused, Time, table};

const FIRST: &str = "symbol Person
type Segment = Vip | Standard
input client(id: Person, segment: Segment)
given one_segment(c, s, t): client(c, s), client(c, t) -> s = t
fact rate(s: Segment): Nat
| rate(Vip) = 10
| rate(Standard) = 0
rule rebate(c: Person): Nat?
| only: client(c, s) -> rebate(c) = rate(s)
law small(s): rate(s) <= 20
proof auto";

/// A folder that is deleted at the end.
struct Place(PathBuf);

impl Place {
    fn new(test: &str) -> Place {
        let path =
            std::env::temp_dir().join(format!("herbrand-base-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        Place(path)
    }

    fn files(&self, folder: &str) -> Vec<String> {
        let Ok(files) = std::fs::read_dir(self.0.join(folder)) else { return vec![] };
        let mut names: Vec<_> =
            files.map(|f| f.unwrap().file_name().into_string().unwrap()).collect();
        names.sort();
        names
    }
}

impl Drop for Place {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn swipl() -> bool {
    let found = std::process::Command::new("swipl").arg("--version").output().is_ok();
    // In CI, a missing SWI-Prolog must not look like a success.
    assert!(found || std::env::var_os("CI").is_none(), "swipl is not installed");
    if !found {
        eprintln!("SKIPPED: swipl is not installed");
    }
    found
}

fn client(rules: &Rules, id: &str, segment: &str) -> Row {
    let t = rules.schema().table("client").unwrap();
    t.row([("id", id.into()), ("segment", segment.into())]).unwrap()
}

/// Replaces the customers, with the last rules of `main`.
fn clients(base: &mut Base, rows: &[(&str, &str)], time: i64) -> Id {
    let version = base.rules.tip("main").unwrap();
    let rules = base.program(version).unwrap();
    let rows = rows.iter().map(|(id, s)| client(&rules, id, s));
    let note = Note { rules: version, text: "".into() };
    base.data.commit("main", [table("client".into(), rows)], note, Time(time)).unwrap()
}

fn conflict(base: &Base, id: Id) -> Option<&str> {
    base.data.version(id).unwrap().conflict.as_deref()
}

#[test]
fn the_rules_and_the_data_have_their_own_time() {
    let place = Place::new("times");
    let first = client(&Rules::new(FIRST).unwrap(), "c42", "Standard");
    let mut base = Base::create(&place.0, FIRST, [first], "first", Time(10)).unwrap();
    clients(&mut base, &[("c42", "Vip")], 20);

    // At 30, Vip customers get more. A draft, never merged, gives something to everyone.
    let second = FIRST.replace("rate(Vip) = 10", "rate(Vip) = 15");
    base.rules.branch("draft", base.rules.tip("main").unwrap()).unwrap();
    base.write_rules("main", &second, "more for Vip", Time(30)).unwrap();
    let draft = FIRST.replace("rate(Standard) = 0", "rate(Standard) = 5");
    base.write_rules("draft", &draft, "what if", Time(30)).unwrap();

    // At 40, the rules need a new input, and a new segment.
    let third = second.replace("Vip | Standard", "Vip | Standard | Staff")
        + "\ninput blocked(id: Person)\nfact extra(s: Segment): Nat | extra(Vip) = 1 | extra(Standard) = 0 | extra(Staff) = 2";
    let third = third.replace("| rate(Standard) = 0", "| rate(Standard) = 0\n| rate(Staff) = 20");
    let version = base.write_rules("main", &third, "staff", Time(40)).unwrap();
    let id = clients(&mut base, &[("c42", "Vip")], 45);
    assert_eq!(conflict(&base, id), Some("there is no data for `blocked`"));
    let note = Note { rules: version, text: "".into() };
    base.data.commit("main", [table("blocked".into(), [])], note, Time(50)).unwrap();
    let id = clients(&mut base, &[("c42", "Staff")], 60);
    assert_eq!(conflict(&base, id), None);

    // At 70, two segments for the same customer: the data is in conflict.
    let id = clients(&mut base, &[("c42", "Staff"), ("c42", "Vip")], 70);
    let two = "`one_segment` is broken by the data: c = c42, s = Vip, t = Staff";
    assert_eq!(conflict(&base, id), Some(two));

    // All this is read again from the disk.
    drop(base);
    let base = Base::open(&place.0).unwrap();
    let ask = |(branch, rules), data| {
        let query = "rebate(c42) = r?";
        let (rules, data) = (At::new(branch, Time(rules)), At::new("main", Time(data)));
        base.ask(query, rules, data, true, 10)
    };
    let swipl = swipl();
    let expect = |rules, data, want: &str| match ask(rules, data) {
        Err(Error::Prolog(_)) if !swipl => {}
        Ok(Answer { text, .. }) => {
            assert_eq!(text, format!("r? = {want}\n"), "{rules:?} on {data}")
        }
        Err(Error::Data(e)) => assert_eq!(e, want, "{rules:?} on {data}"),
        Err(e) => panic!("{e}"),
    };
    // Twice: the second time, everything is already compiled and checked.
    for _ in 0..2 {
        // What was answered at the time, and what the new rules would have answered.
        expect(("main", 10), 10, "0");
        expect(("main", 20), 20, "10");
        expect(("main", 30), 20, "15");
        expect(("draft", 30), 10, "5");
        // The old rules do not know `blocked`, and do not need it.
        expect(("main", 30), 50, "15");
        // A version in conflict with its own rules can suit others: what counts is the pair.
        expect(("main", 30), 45, "15");
        // These cannot be combined, and the answer says why.
        expect(("main", 40), 20, "there is no data for `blocked`");
        expect(("main", 30), 60, "`client` cannot contain client(c42, Staff)");
        expect(("main", 40), 70, two);
    }
    if swipl {
        // Three programs answered, and the customers were in two states that suited them.
        let files = place.files("prolog");
        assert_eq!(files.iter().filter(|f| f.starts_with("rules-")).count(), 3, "{files:?}");
        assert_eq!(files.iter().filter(|f| f.starts_with("table-")).count(), 2, "{files:?}");
        assert_eq!(files.len(), 5, "nothing else is left: {files:?}");
    }
    // The last valid version, only if it is asked for.
    let (now, valid) = (At::new("main", Time(99)), At { valid: true, ..At::new("main", Time(99)) });
    assert_eq!(base.ask("client(c42, s?)", now, now, true, 9), Err(Error::Data(two.into())));
    if swipl {
        assert_eq!(base.ask("client(c42, s?)", now, valid, true, 9).unwrap().text, "s? = Staff\n");
    }
    let old = At::new("main", Time(9));
    assert!(matches!(base.ask("1 = 1", old, now, true, 9), Err(Error::Nothing { .. })));
    assert!(matches!(base.ask("client(c42)", now, valid, true, 9), Err(Error::Source(_))));
}

/// Decided by the owner: such rules answer with a warning, but not in strict mode.
#[test]
fn rules_that_are_not_proved_answer_with_a_warning() {
    let place = Place::new("strict");
    let mut base = Base::create(&place.0, FIRST, [], "", Time(0)).unwrap();
    let wrong = FIRST.replace("rate(Vip) = 10", "rate(Vip) = 30");
    base.write_rules("main", &wrong, "", Time(1)).unwrap();
    let broken = FIRST.replace("= rate(s)", "= rates(s)");
    base.write_rules("main", &broken, "", Time(2)).unwrap();
    let ask = |rules, strict| {
        let data = At::new("main", Time(9));
        base.ask("rate(Vip) = r?", At::new("main", Time(rules)), data, strict, 10)
    };
    let Err(Error::Rules(message)) = ask(1, true) else { panic!() };
    assert!(message.contains("small"), "{message}");
    if swipl() {
        let answer = ask(1, false).unwrap();
        assert_eq!((answer.text.as_str(), answer.warning), ("r? = 30\n", Some(message)));
        assert_eq!(ask(0, false).unwrap().warning, None);
    }
    // These cannot answer anything.
    let Err(Error::Rules(message)) = ask(2, false) else { panic!() };
    assert!(message.contains("rates"), "{message}");
    assert!(matches!(base.write_rules("main", "rule (", "", Time(3)), Err(Error::Source(_))));
}

/// Rules merge like data, one declaration at a time. What the compiler and the proofs
/// refuse is a conflict, recorded with the messages.
#[test]
fn rules_merge_by_declaration() {
    let merge = |ours: &str, theirs: &str| {
        let place = Place::new("merge");
        let mut base = Base::create(&place.0, FIRST, [], "", Time(0)).unwrap();
        base.rules.branch("draft", base.rules.tip("main").unwrap()).unwrap();
        base.write_rules("main", ours, "ours", Time(1)).unwrap();
        base.write_rules("draft", theirs, "theirs", Time(1)).unwrap();
        let id = base.rules.merge("main", "draft", "".into(), Time(2)).unwrap().unwrap();
        match &base.rules.version(id).unwrap().conflict {
            None => Ok(herbrand::source::join(&base.rules.state(id).unwrap()[&()])),
            Some(message) => Err(message.clone()),
        }
    };
    let fifteen = FIRST.replace("rate(Vip) = 10", "rate(Vip) = 15");
    let twice = FIRST.to_string() + "\nrule twice(n: Int): Int\n| only: twice(n) = n * 2";
    let both = merge(&fifteen, &twice).unwrap();
    assert!(both.contains("rate(Vip) = 15") && both.contains("rule twice"));

    // The same declaration, changed in two ways.
    let twelve = FIRST.replace("rate(Vip) = 10", "rate(Vip) = 12");
    let conflict = merge(&fifteen, &twelve).unwrap_err();
    assert!(conflict.contains("`rate` is already declared"), "{conflict}");

    // Different declarations, that do not contradict each other as texts: the proof does.
    let limit = FIRST.to_string() + "\nlaw ten(s): rate(s) <= 10\nproof auto";
    let conflict = merge(&fifteen, &limit).unwrap_err();
    assert!(conflict.contains("ten"), "{conflict}");
}

/// It is not the same as an empty one, even for a check that only looks at what changed.
#[test]
fn a_table_that_is_removed_is_missing() {
    let place = Place::new("removed");
    let mut base = Base::create(&place.0, FIRST, [], "", Time(0)).unwrap();
    let note = || Note { rules: base.rules.tip("main").unwrap(), text: "".into() };
    let (first, second) = (note(), note());
    let id = base.data.remove("main", &"client".into(), first, Time(1)).unwrap();
    assert_eq!(conflict(&base, id), Some("there is no data for `client`"));
    let id = base.data.commit("main", [table("client".into(), [])], second, Time(2)).unwrap();
    assert_eq!(conflict(&base, id), None);
}

/// A pruning keeps the rules that the data was checked with, however old they are.
#[test]
fn a_pruning_keeps_the_rules_that_the_data_needs() {
    let place = Place::new("prune");
    let mut base = Base::create(&place.0, FIRST, [], "", Time(0)).unwrap();
    let first = base.rules.tip("main").unwrap();
    let last = clients(&mut base, &[("c42", "Vip")], 1);
    for time in 2..10 {
        let rate = format!("rate(Vip) = {time}");
        base.write_rules("main", &FIRST.replace("rate(Vip) = 10", &rate), "", Time(time)).unwrap();
    }
    let now = At::new("main", Time(20));
    let ask = |base: &Base| base.ask("rebate(c42) = r?", now, now, true, 10).map(|a| a.text);
    let before = ask(&base);
    let plan = base.prune_dry_run(Time(15)).unwrap();
    let (rules, data, swept) = base.prune(Time(15)).unwrap();
    assert_eq!((&rules, &data), (&plan.0, &plan.1));
    assert_eq!((rules.versions.len(), data.versions.len()), (7, 1));
    assert!(swept.objects >= 8);
    assert!(place.files("prolog").is_empty() && place.files("checked").is_empty());
    drop(base);
    let mut base = Base::open(&place.0).unwrap();
    assert!(base.program(first).is_ok() && base.data.version(last).is_some());
    assert_eq!(ask(&base), before);
    // Once the data follows, the first rules go too.
    clients(&mut base, &[("c42", "Vip")], 30);
    assert!(base.prune(Time(40)).unwrap().0.versions.contains(&first));
}

/// Each version is checked from the one before. The result is what a complete check says,
/// and the answers from the compiled files are those of the complete program.
#[test]
fn random_changes_are_checked_and_answered_as_a_whole() {
    let place = Place::new("random");
    let source = FIRST.to_string()
        + "\ninput friend(a: Person, b: Person)\ngiven known(a, b): friend(a, b) -> rebate(b) >= 0\nrule print(c: Person)\n| only: friend(c, d), not friend(d, c) -> print(c)";
    // The name of an input, and that of a rule, are also predicates of the system.
    let source = source.replace("friend", "write");
    let other = source.replace("rate(Vip) = 10", "rate(Vip) = 7");
    let mut base = Base::create(&place.0, &source, [], "", Time(0)).unwrap();
    let old = base.rules.tip("main").unwrap();
    let new = base.write_rules("main", &other, "", Time(0)).unwrap();
    let names = ["a", "é\"\\\n'", "Vip", "nil"];
    let mut random = Random(11);
    let (mut good, mut bad, mut asked) = (0, 0, 0);
    let mut last = base.data.tip("main").unwrap();
    let swipl = swipl();
    for time in 1..240 {
        let version = if random.below(5) == 0 { old } else { new };
        let rules = base.program(version).unwrap();
        let mut name = || names[random.below(names.len())];
        let (a, b) = (name(), name());
        let row = match random.below(3) {
            0 => client(&rules, a, if random.below(2) == 0 { "Vip" } else { "Standard" }),
            _ => {
                let t = rules.schema().table("write").unwrap();
                t.row([("a", a.into()), ("b", b.into())]).unwrap()
            }
        };
        let tip = base.data.tip("main").unwrap();
        let input = row.input().to_string();
        let there = base.data.table(tip, &input).unwrap().contains(&row);
        let mut change = Changes::default();
        if there { &mut change.removed } else { &mut change.added }.insert(row);
        let note = Note { rules: version, text: "".into() };
        let id = base.data.change("main", [(input, change)], note, Time(time)).unwrap();
        let full = rules.world(&base.data.state(id).unwrap());
        assert_eq!(conflict(&base, id).is_some(), full.is_err());
        let Ok(full) = full else {
            bad += 1;
            // Most of the time it is solved at once, or the conflicts would never end.
            if random.below(4) > 0 {
                let note = Note { rules: version, text: "".into() };
                let state = base.data.state(last).unwrap();
                base.data.commit("main", state, note, Time(time)).unwrap();
            }
            continue;
        };
        good += 1;
        last = id;
        if swipl && good % 13 == 1 {
            asked += 1;
            let now = At::new("main", Time(time));
            let at = At::new("main", Time(0));
            // The rules of `at` are the last ones that were written.
            for query in ["rebate(c?) = r?, not print(c?)", "write(a?, b?), a? != b?"] {
                let answer = base.ask(query, at, now, true, 100).unwrap();
                assert_eq!(answer.rules, new);
                let world =
                    base.program(new).unwrap().world_after(&full, &base.data.state(id).unwrap());
                let text = world.unwrap().query(query, 100).unwrap();
                assert_eq!(answer.text, run(&text), "{query}");
            }
        }
    }
    eprintln!("{good} good, {bad} bad, {asked} asked");
    assert!(good > 80 && bad > 40 && (!swipl || asked > 6));
}

fn run(program: &str) -> String {
    use std::io::Write;
    let mut child = std::process::Command::new("swipl")
        .args(["-q", "-f", "none", "-g"])
        .args(["load_files(user:program, [stream(user_input)])", "-t", "halt"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(program.as_bytes()).unwrap();
    String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap()
}

#[test]
fn two_programs_do_not_write_over_each_other() {
    let place = Place::new("two");
    let mut one = Base::create(&place.0, FIRST, [], "", Time(0)).unwrap();
    let again = Base::create(&place.0, FIRST, [], "", Time(0)).err();
    assert_eq!(again, Some(Error::Refused(Refused::HistoryExists("rules".into()))));
    let mut two = Base::open(&place.0).unwrap();
    clients(&mut one, &[("a", "Vip")], 1);
    let note = Note { rules: two.rules.tip("main").unwrap(), text: "".into() };
    two.program(note.rules).unwrap();
    assert_eq!(two.data.commit("main", [], note, Time(1)), Err(Refused::Moved));
    assert!(Base::open(place.0.join("nothing")).is_err());
}
