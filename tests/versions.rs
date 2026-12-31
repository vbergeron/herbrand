//! Two histories, one for the rules and one for the data, and a time for each.

use std::collections::BTreeMap;
use std::rc::Rc;

use herbrand::check;
use herbrand::data::Row;
use herbrand::diag::Diag;
use herbrand::rules::{Invalid, Rules, World};
use herbrand::source::{Declaration, join, split};
use herbrand::verify::Mode;
use herbrand_history::{Digest, History, State, Table, Time, table};

mod swipl;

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

/// A program is one table of declarations.
fn program(source: &str) -> [((), Table<Declaration>); 1] {
    [table((), split(source).unwrap())]
}

fn text(state: &State<(), Declaration>) -> String {
    join(&*state[&()])
}

/// A version of the rules that is not proved is in conflict.
fn proved(state: &State<(), Declaration>, _: &&str) -> Result<(), Vec<Diag>> {
    check(&text(state), Mode::Strict).map(|_| ())
}

/// Each version of the data says which rules accepted it. Here, an unknown input is a conflict.
struct Note {
    rules: Rc<Rules>,
}

fn accepted(state: &State<String, Row>, note: &Note) -> Result<(), Vec<Invalid>> {
    note.rules.world(state.iter().map(|(name, rows)| (name, rows.iter()))).map(|_| ())
}

/// To combine two times: the rules only see the inputs that they declare.
fn world<'a>(rules: &'a Rules, state: &State<String, Row>) -> Result<World<'a>, Vec<Invalid>> {
    let known = state.iter().filter(|(name, _)| rules.schema().table(name).is_some());
    rules.world(known.map(|(name, rows)| (name, rows.iter())))
}

fn clients(rules: &Rules, rows: &[(&str, &str)]) -> (String, Table<Row>) {
    let t = rules.schema().table("client").unwrap();
    let row =
        |(id, s): &(&str, &str)| t.row([("id", (*id).into()), ("segment", (*s).into())]).unwrap();
    table("client".into(), rows.iter().map(row))
}

#[test]
fn the_rules_and_the_data_have_their_own_time() {
    let mut rules = History::start(proved, "main", program(FIRST), "first", Time(10));
    let at = |rules: &History<_, _, _, _>, branch, time| {
        let id = rules.as_of(branch, Time(time)).unwrap().unwrap();
        Rc::new(Rules::new(&text(&rules.state(id).unwrap())).unwrap())
    };

    let r = at(&rules, "main", 10);
    let start = [clients(&r, &[("c42", "Standard")])];
    let mut data = History::start(accepted, "main", start, Note { rules: r }, Time(10));
    let r = at(&rules, "main", 20);
    data.commit("main", [clients(&r, &[("c42", "Vip")])], Note { rules: r.clone() }, Time(20))
        .unwrap();
    data.branch("typo", data.tip("main").unwrap()).unwrap();
    let wrong = [table("clients".to_string(), [])];
    let id = data.commit("typo", wrong, Note { rules: r.clone() }, Time(20)).unwrap();
    let conflict = data.version(id).unwrap().conflict.clone();
    assert_eq!(conflict, Some(vec![Invalid::NotAnInput("clients".into())]));
    let id = data.remove("typo", &"clients".to_string(), Note { rules: r }, Time(20)).unwrap();
    assert_eq!(data.version(id).unwrap().conflict, None);

    // At 30, Vip customers get more. A draft, never merged, gives something to everyone.
    let second = FIRST.replace("rate(Vip) = 10", "rate(Vip) = 15");
    rules.branch("draft", rules.tip("main").unwrap()).unwrap();
    rules.commit("main", program(&second), "more for Vip", Time(30)).unwrap();
    let draft = FIRST.replace("rate(Standard) = 0", "rate(Standard) = 5");
    rules.commit("draft", program(&draft), "what if", Time(30)).unwrap();

    // At 40, the rules need a new input, and a new segment.
    let third = second.replace("Vip | Standard", "Vip | Standard | Staff")
        + "\ninput blocked(id: Person)\nfact extra(s: Segment): Nat | extra(Vip) = 1 | extra(Standard) = 0 | extra(Staff) = 2";
    let third = third.replace("| rate(Standard) = 0", "| rate(Standard) = 0\n| rate(Staff) = 20");
    rules.commit("main", program(&third), "staff", Time(40)).unwrap();
    let r = at(&rules, "main", 50);
    let id = data
        .commit("main", [clients(&r, &[("c42", "Vip")])], Note { rules: r.clone() }, Time(45))
        .unwrap();
    let conflict = data.version(id).unwrap().conflict.clone();
    assert_eq!(conflict, Some(vec![Invalid::Missing("blocked".into())]));
    let tables = [clients(&r, &[("c42", "Vip")]), table("blocked".into(), [])];
    data.commit("main", tables, Note { rules: r.clone() }, Time(50)).unwrap();
    data.commit("main", [clients(&r, &[("c42", "Staff")])], Note { rules: r }, Time(60)).unwrap();

    // One question, any rules, any data.
    let ask = |(branch, rules_at), data_at| -> Result<String, String> {
        let r = at(&rules, branch, rules_at);
        let id = data.as_of("main", Time(data_at)).unwrap().unwrap();
        let state = data.state(id).unwrap();
        let world = world(&r, &state).map_err(|p| p[0].to_string())?;
        let query = world.query("rebate(c42) = r?", 10).unwrap();
        Ok(if swipl::available() { swipl::run(&query) } else { "skipped".into() })
    };
    let expect = |rules, data, want: &str| match ask(rules, data) {
        Ok(got) if got == "skipped" => {}
        Ok(got) => assert_eq!(got, format!("r? = {want}\n"), "{rules:?} on {data}"),
        Err(e) => assert_eq!(e, want, "{rules:?} on {data}"),
    };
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
}

/// Rules merge like data, one declaration at a time. What the compiler and the proofs
/// refuse is a conflict, recorded with the messages.
#[test]
fn rules_merge_by_declaration() {
    let merge = |ours: &str, theirs: &str| {
        let mut h = History::start(proved, "main", program(FIRST), "", Time(0));
        h.branch("draft", h.tip("main").unwrap()).unwrap();
        h.commit("main", program(ours), "", Time(1)).unwrap();
        h.commit("draft", program(theirs), "", Time(1)).unwrap();
        let id = h.merge("main", "draft", "", Time(2)).unwrap().unwrap();
        match &h.version(id).unwrap().conflict {
            None => Ok(text(&h.state(id).unwrap())),
            Some(diags) => Err(diags[0].message.clone()),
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

/// The name of a verdict: what the `given` means, and the rows that it can see.
fn verdict(rules: &Rules, given: &str, tables: &BTreeMap<String, Digest>) -> Digest {
    let scope = rules.scope(given).unwrap();
    let bytes = scope.bytes();
    let rows = scope.inputs().flat_map(|name| [name.as_bytes(), tables[name].as_ref()]);
    Digest::of([&bytes[..]].into_iter().chain(rows))
}

/// A verdict can be remembered under its digest: it is the same for all that has the same
/// content, and another one as soon as the rule or the rows differ.
#[test]
fn a_verdict_is_named_by_its_content() {
    let first = Rc::new(Rules::new(FIRST).unwrap());
    let other = Rules::new(&FIRST.replace("rate(Vip) = 10", "rate(Vip) = 15")).unwrap();
    let stricter = Rules::new(&FIRST.replace("client(c, t) -> s = t", "client(c, t) -> s = Vip"));
    let note = || Note { rules: first.clone() };
    let vip = || [clients(&first, &[("c42", "Vip")])];
    let mut a = History::start(accepted, "main", vip(), note(), Time(0));
    let start = [clients(&first, &[("c42", "Standard")])];
    let mut b = History::start(accepted, "main", start, note(), Time(5));
    let name = |h: &History<_, _, _, _>, rules: &Rules| {
        let tables = h.digests(h.tip("main").unwrap(), Row::bytes).unwrap();
        verdict(rules, "one_segment", &tables)
    };
    assert_ne!(name(&a, &first), name(&b, &first), "other rows");
    b.commit("main", vip(), note(), Time(6)).unwrap();
    assert_eq!(name(&a, &first), name(&b, &first), "the same rows, in another history");
    assert_eq!(name(&a, &first), name(&a, &other), "`one_segment` does not use `rate`");
    assert_ne!(name(&a, &first), name(&a, &stricter.unwrap()), "another `given`");
    a.commit("main", [clients(&first, &[])], note(), Time(9)).unwrap();
    assert_ne!(name(&a, &first), name(&b, &first), "no rows");
}
