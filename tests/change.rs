//! Checking only what a change touches gives the same verdict as checking everything.

use std::collections::{BTreeMap, BTreeSet};

use herbrand::data::{Raw, Row};
use herbrand::eval::Random;
use herbrand::rules::{Invalid, Rules, World};

/// Each `given` can be broken in a different way: by a row that is added, or removed,
/// directly, through a rule, through a rule that calls itself, or through a result.
const PROGRAM: &str = "symbol P
type S = Vip | Std
input client(id: P, s: S)
input order(by: P, n: Nat)
input blocked(id: P)
input team(members: [P])
rule registered(p: P)
| only: client(p, _) -> registered(p)
rule active(p: P)
| only: registered(p), not blocked(p) -> active(p)
rule all_active(l: [P])
| none: all_active([])
| some: active(p), all_active(r) -> all_active([p, ..r])
rule limit(p: P): Nat?
| vip: client(p, Vip) -> limit(p) = 3
| std: client(p, Std), not client(p, Vip) -> limit(p) = 2
given one_segment(p, s, t): client(p, s), client(p, t) -> s = t
given known(p, n): order(p, n) -> registered(p)
given apart(p, n): order(p, n), n > 1, not client(p, Vip) -> active(p)
given together(l): team(l) -> all_active(l)
given enough(p, n): order(p, n), registered(p) -> n <= limit(p)
given first(p, r): team([p, ..r]) -> order(p, 1)";

type Tables = BTreeMap<&'static str, BTreeSet<Row>>;

fn row(rules: &Rules, random: &mut Random) -> (&'static str, Row) {
    let mut name = || Raw::from(["a", "b", "c", "d"][random.below(4)]);
    let (p, q) = (name(), name());
    let n = random.below(4) as i64;
    let table = |name: &str| rules.schema().table(name).unwrap();
    match random.below(8) {
        0..=2 => {
            let s = if n == 0 { "Vip" } else { "Std" };
            ("client", table("client").row([("id", p), ("s", s.into())]).unwrap())
        }
        3..=5 => ("order", table("order").row([("by", p), ("n", n.into())]).unwrap()),
        6 => ("blocked", table("blocked").row([("id", p)]).unwrap()),
        _ => {
            let members = Raw::List([p, q].into_iter().take(n as usize).collect());
            ("team", table("team").row([("members", members)]).unwrap())
        }
    }
}

fn names(r: &Result<World, Vec<Invalid>>) -> Vec<String> {
    let name = |p: &Invalid| match p {
        Invalid::Broken { given, .. } => given.clone(),
        other => panic!("{other}"),
    };
    r.as_ref().err().into_iter().flatten().map(name).collect()
}

#[test]
fn a_change_has_the_same_verdict_as_a_full_check() {
    let rules = Rules::new(PROGRAM).unwrap();
    let mut random = Random(2024);
    let mut broken: BTreeMap<String, usize> = BTreeMap::new();
    let mut accepted = 0;
    for _ in 0..40 {
        let mut tables: Tables =
            ["client", "order", "blocked", "team"].map(|t| (t, BTreeSet::new())).into();
        let mut world = rules.world(tables.iter().map(|(n, r)| (*n, r))).unwrap();
        for _ in 0..150 {
            let mut changes: BTreeMap<&str, [BTreeSet<Row>; 2]> = BTreeMap::new();
            let mut next = tables.clone();
            for _ in 0..1 + random.below(3) {
                let (name, row) = row(&rules, &mut random);
                let [added, removed] = changes.entry(name).or_default();
                if removed.contains(&row) || added.contains(&row) {
                    continue;
                }
                let table = next.get_mut(name).unwrap();
                if table.remove(&row) {
                    removed.insert(row);
                } else {
                    table.insert(row.clone());
                    added.insert(row);
                }
            }
            let fast = world.change(changes.iter().map(|(n, [a, r])| (*n, a, r)));
            let full = rules.world(next.iter().map(|(n, r)| (*n, r)));
            assert_eq!(names(&fast), names(&full), "{changes:?} on {tables:?}");
            names(&fast).into_iter().for_each(|n| *broken.entry(n).or_default() += 1);
            let Ok(fast) = fast else { continue };
            // The same question gives the same program: the rows are the same, in order.
            let query = "client(p?, _), not blocked(p?)";
            assert_eq!(fast.query(query, 10).unwrap(), full.unwrap().query(query, 10).unwrap());
            (world, tables) = (fast, next);
            accepted += 1;
        }
    }
    eprintln!("{accepted} changes accepted, broken: {broken:?}");
    assert!(accepted > 500 && broken.len() == 6 && broken.values().all(|n| *n > 50));
}

#[test]
fn a_wrong_change_is_refused() {
    let rules = Rules::new(PROGRAM).unwrap();
    let none: [&Row; 0] = [];
    let world = rules.world(["client", "order", "blocked", "team"].map(|t| (t, none))).unwrap();
    let blocked = rules.schema().table("blocked").unwrap().row([("id", "a".into())]).unwrap();
    let refused =
        |name| world.change([(name, vec![&blocked], vec![])]).err().unwrap()[0].to_string();
    assert_eq!(refused("client"), "`client` cannot contain blocked(a)");
    assert_eq!(refused("clients"), "`clients` is not an `input` of the program");
}

/// Some rules of the program, and other ways to write them. The first is the original.
const EDITS: [&[&str]; 8] = [
    &["not blocked(p) -> active(p)", "blocked(p) -> active(p)"],
    &["client(p, _) -> registered(p)", "client(p, Std) -> registered(p)"],
    &["client(p, Vip) -> limit(p) = 3", "client(p, Vip) -> limit(p) = 1"],
    &["n > 1, not client", "n > 2, not client"],
    &["given known(p, n): order(p, n) -> registered(p)\n", ""],
    &["given one_segment", "given renamed"],
    &["-> order(p, 1)", "-> order(p, 1)\nrule unused(p: P)\n| only: blocked(p) -> unused(p)"],
    &["symbol P\ntype S = Vip | Std\n", "type S = Std | Vip\n\n\nsymbol P\n"],
];

/// The rules change, and sometimes the rows too.
#[test]
fn other_rules_have_the_same_verdict_as_a_full_check() {
    let mut random = Random(77);
    let programs: Vec<Rules> = (0..30)
        .map(|_| {
            let mut text = PROGRAM.to_string();
            for edit in EDITS {
                assert!(text.contains(edit[0]), "{}", edit[0]);
                if random.below(4) == 0 {
                    text = text.replace(edit[0], edit[1]);
                }
            }
            Rules::new(&text).unwrap()
        })
        .collect();
    let (mut accepted, mut refused) = (0, 0);
    for _ in 0..40 {
        let mut tables: Tables =
            ["client", "order", "blocked", "team"].map(|t| (t, BTreeSet::new())).into();
        let mut world = programs[0].world(tables.iter().map(|(n, r)| (*n, r))).unwrap();
        for _ in 0..150 {
            let rules = &programs[random.below(programs.len())];
            let mut next = tables.clone();
            for _ in 0..random.below(3) {
                let (name, row) = row(rules, &mut random);
                let table = next.get_mut(name).unwrap();
                if !table.remove(&row) {
                    table.insert(row);
                }
            }
            let rows = || next.iter().map(|(n, r)| (*n, r));
            let (fast, full) = (rules.world_after(&world, rows()), rules.world(rows()));
            assert_eq!(names(&fast), names(&full), "{next:?} after {tables:?}");
            match fast {
                Ok(fast) => (world, tables, accepted) = (fast, next, accepted + 1),
                Err(_) => refused += 1,
            }
        }
    }
    eprintln!("{accepted} accepted, {refused} refused");
    assert!(accepted > 1_000 && refused > 1_000);
}

/// Which `given` have to be checked again after an edit of the rules.
#[test]
fn a_scope_contains_what_can_change_the_answer() {
    let old = Rules::new(PROGRAM).unwrap();
    let all = ["one_segment", "known", "apart", "together", "enough", "first"];
    let differ = |edit: &[&str]| -> Vec<&str> {
        let new = Rules::new(&PROGRAM.replace(edit[0], edit[1])).unwrap();
        let same = |g: &str| {
            let (a, b) = (old.scope(g), new.scope(g));
            let bytes = a.as_ref().map(|s| s.bytes()) == b.as_ref().map(|s| s.bytes());
            assert_eq!(a == b, bytes);
            bytes
        };
        all.into_iter().filter(|g| !same(g)).collect()
    };
    assert_eq!(differ(EDITS[0]), ["apart", "together"]);
    assert_eq!(differ(EDITS[1]), ["known", "apart", "together", "enough"]);
    assert_eq!(differ(EDITS[2]), ["enough"]);
    assert_eq!(differ(EDITS[3]), ["apart"]);
    assert_eq!(differ(EDITS[4]), ["known"], "it is gone");
    assert_eq!(differ(EDITS[6]), [""; 0], "an unused rule");
    // The order of the choices is part of the type: too careful, but simple.
    assert!(!differ(EDITS[7]).contains(&"first"), "only the places changed");
    let inputs = |g| old.scope(g).unwrap().inputs().map(String::from).collect::<Vec<_>>();
    assert_eq!(inputs("one_segment"), ["client"]);
    assert_eq!(inputs("together"), ["blocked", "client", "team"]);
    assert!(old.scope("nothing").is_none());
}
