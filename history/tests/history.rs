use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::sync::{Arc, Mutex};

use herbrand_history::store::{Folder, Memory, Store, Swept};
use herbrand_history::{
    Changes, Contents, Digest, History, Id, Pruned, Refused, State, Step, Time, sweep, table,
};

type Row = (&'static str, u8);

/// What the versions of a test must satisfy.
#[derive(Clone, Copy)]
struct Test(fn(&Step<Test>) -> io::Result<Option<String>>);

/// Texts live as long as the program, to keep the tests short.
fn text(bytes: &[u8]) -> Option<&'static str> {
    static ALL: Mutex<BTreeSet<&'static str>> = Mutex::new(BTreeSet::new());
    let text = std::str::from_utf8(bytes).ok()?;
    let mut all = ALL.lock().unwrap();
    if !all.contains(text) {
        all.insert(text.to_string().leak());
    }
    all.get(text).copied()
}

impl Contents for Test {
    type Name = &'static str;
    type Row = Row;
    type Note = &'static str;
    type Conflict = String;

    fn check(&self, step: &Step<Test>) -> io::Result<Option<String>> {
        self.0(step)
    }
    fn write_name(&self, name: &&'static str) -> Vec<u8> {
        name.as_bytes().into()
    }
    fn read_name(&self, bytes: &[u8]) -> Option<&'static str> {
        text(bytes)
    }
    fn write_row(&self, row: &Row) -> Vec<u8> {
        [row.0.as_bytes(), &[row.1]].concat()
    }
    fn read_row(&self, _: &&'static str, bytes: &[u8]) -> Option<Row> {
        let (value, key) = bytes.split_last()?;
        Some((text(key)?, *value))
    }
    fn write_note(&self, note: &&'static str) -> Vec<u8> {
        note.as_bytes().into()
    }
    fn read_note(&self, bytes: &[u8]) -> Option<&'static str> {
        text(bytes)
    }
    fn write_conflict(&self, conflict: &String) -> Vec<u8> {
        conflict.as_bytes().into()
    }
    fn read_conflict(&self, bytes: &[u8]) -> Option<String> {
        String::from_utf8(bytes.into()).ok()
    }
}

/// One value for each key: what a unique key says in a database.
const UNIQUE: Test = Test(|step| Ok(twice(&step.state()?)));
const ANY: Test = Test(|_| Ok(None));

fn twice(s: &State<&'static str, Row>) -> Option<String> {
    let twice = |rows: &BTreeSet<Row>| {
        let mut pairs = rows.iter().zip(rows.iter().skip(1));
        let ((k, a), (_, b)) = pairs.find(|((k, _), (l, _))| k == l)?;
        Some(format!("{k} is both {a} and {b}"))
    };
    s.values().find_map(twice)
}

type Tables<'a> = &'a [(&'static str, BTreeSet<Row>)];

fn start(
    contents: Test,
    branch: &str,
    tables: Tables,
    note: &'static str,
    time: Time,
) -> History<Test> {
    History::start(contents, Memory::default(), "h", branch, tables.to_vec(), note, time).unwrap()
}

/// The same history, read again from a copy of what was written.
fn copy(h: &History<Test>) -> History<Test> {
    History::open(*h.contents(), h.store().clone(), "h").unwrap().unwrap()
}

fn rows(h: &History<Test>, id: Id, name: &str) -> Vec<Row> {
    h.state(id).unwrap()[name].iter().copied().collect()
}

#[test]
fn a_commit_keeps_the_other_tables() {
    let tables = [table("client", [("ann", 1)]), table("order", [("o1", 5)])];
    let mut h = start(UNIQUE, "main", &tables, "start", Time(0));
    let id = h.commit("main", [table("client", [("bob", 2)])], "bob", Time(1)).unwrap();
    assert_eq!(rows(&h, id, "client"), [("bob", 2)]);
    assert_eq!(rows(&h, id, "order"), [("o1", 5)]);
    let first = h.version(id).unwrap().parents[0];
    let changes =
        Changes { added: BTreeSet::from([("bob", 2)]), removed: BTreeSet::from([("ann", 1)]) };
    assert_eq!(h.diff(first, id).unwrap(), BTreeMap::from([("client", changes)]));
}

#[test]
fn an_empty_table_is_not_an_absent_one() {
    let mut h = start(UNIQUE, "main", &[], "start", Time(0));
    let id = h.commit("main", [table("client", [])], "empty", Time(1)).unwrap();
    let first = h.version(id).unwrap().parents[0];
    assert!(!h.state(first).unwrap().contains_key("client"));
    let changes = Changes { added: BTreeSet::new(), removed: BTreeSet::new() };
    assert_eq!(h.diff(first, id).unwrap(), BTreeMap::from([("client", changes)]));
}

#[test]
fn a_merge_takes_both_changes() {
    let tables = [table("client", [("ann", 1), ("bob", 1), ("cat", 1)])];
    let mut h = start(UNIQUE, "main", &tables, "start", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    h.commit("main", [table("client", [("ann", 2), ("bob", 1), ("cat", 1)])], "", Time(1)).unwrap();
    h.commit("draft", [table("client", [("ann", 1), ("bob", 1), ("dan", 1)])], "", Time(2))
        .unwrap();
    let id = h.merge("main", "draft", "merge", Time(3)).unwrap().unwrap();
    assert_eq!(rows(&h, id, "client"), [("ann", 2), ("bob", 1), ("dan", 1)]);
    assert_eq!(h.merge("main", "draft", "again", Time(4)), Ok(None));
}

#[test]
fn a_conflict_is_recorded_then_solved() {
    let tables = [table("client", [("ann", 1)])];
    let mut h = start(UNIQUE, "main", &tables, "start", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    let ours = h.commit("main", [table("client", [("ann", 2)])], "", Time(1)).unwrap();
    h.commit("draft", [table("client", [("ann", 3)])], "", Time(1)).unwrap();
    let merge = h.merge("main", "draft", "", Time(2)).unwrap().unwrap();
    let conflict = |h: &History<Test>, id| h.version(id).unwrap().conflict.clone();
    assert_eq!(conflict(&h, merge), Some("ann is both 2 and 3".to_string()));
    assert_eq!(rows(&h, merge, "client"), [("ann", 2), ("ann", 3)]);
    // Work goes on, and the conflict stays until someone chooses.
    let other = h.commit("main", [table("order", [("o1", 5)])], "", Time(3)).unwrap();
    assert!(conflict(&h, other).is_some());
    assert_eq!(h.as_of("main", Time(3)), Ok(Some(other)));
    assert_eq!(h.valid_as_of("main", Time(3)), Ok(Some(ours)));
    let solved = h.commit("main", [table("client", [("ann", 3)])], "", Time(4)).unwrap();
    assert_eq!(conflict(&h, solved), None);
    assert_eq!(h.valid_as_of("main", Time(4)), Ok(Some(solved)));
    assert_eq!(h.valid_as_of("main", Time(3)), Ok(Some(ours)), "the past does not change");
    // The choice is not asked again.
    assert_eq!(h.merge("main", "draft", "", Time(5)), Ok(None));
}

/// A table given by mistake can be taken away, and a merge does not bring it back.
#[test]
fn a_table_can_be_removed() {
    let tables = [table("t", [("a", 1)]), table("typo", [("a", 1)])];
    let mut h = start(UNIQUE, "main", &tables, "", Time(0));
    for name in ["same", "changed"] {
        h.branch(name, h.tip("main").unwrap()).unwrap();
        h.commit(name, [table("t", [("b", 1)])], "", Time(1)).unwrap();
    }
    h.commit("changed", [table("typo", [("a", 1), ("b", 1)])], "", Time(1)).unwrap();
    h.remove("main", &"typo", "", Time(1)).unwrap();
    h.commit("main", [], "", Time(1)).unwrap();
    let id = h.merge("main", "same", "", Time(2)).unwrap().unwrap();
    assert!(!h.state(id).unwrap().contains_key("typo"));
    let id = h.merge("main", "changed", "", Time(3)).unwrap().unwrap();
    assert_eq!(rows(&h, id, "typo"), [("b", 1)]);
}

/// A side that is in conflict can be merged, and the other side can be what solves it.
#[test]
fn a_conflict_can_be_merged() {
    let mut h = start(UNIQUE, "main", &[table("t", [("a", 1), ("a", 2)])], "", Time(0));
    assert_eq!(h.valid_as_of("main", Time(0)), Ok(None), "there was never a valid version");
    h.branch("fix", h.tip("main").unwrap()).unwrap();
    h.commit("fix", [table("t", [("a", 2)])], "", Time(1)).unwrap();
    h.commit("main", [table("t", [("a", 1), ("a", 2), ("b", 1)])], "", Time(1)).unwrap();
    let id = h.merge("main", "fix", "", Time(2)).unwrap().unwrap();
    assert_eq!(rows(&h, id, "t"), [("a", 2), ("b", 1)]);
    assert_eq!(h.version(id).unwrap().conflict, None);
}

/// The draft was written at 10 and merged at 30: main did not have it at 20.
#[test]
fn as_of_tells_what_the_branch_contained() {
    let mut h = start(UNIQUE, "main", &[table("t", [])], "start", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    h.commit("draft", [table("t", [("x", 1)])], "x", Time(10)).unwrap();
    h.merge("main", "draft", "merge", Time(30)).unwrap();
    let note = |branch, time| {
        let id = h.as_of(branch, Time(time)).unwrap();
        id.map(|id| h.version(id).unwrap().note)
    };
    assert_eq!(note("main", -1), None);
    assert_eq!(note("main", 0), Some("start"));
    assert_eq!(note("main", 20), Some("start"));
    assert_eq!(note("main", 30), Some("merge"));
    assert_eq!(note("main", 99), Some("merge"));
    assert_eq!(note("draft", 20), Some("x"));
    assert_eq!(h.as_of("nope", Time(0)), Err(Refused::UnknownBranch("nope".into())));
}

#[test]
fn two_versions_can_have_the_same_time() {
    let mut h = start(UNIQUE, "main", &[], "a", Time(5));
    let last = h.commit("main", [], "b", Time(5)).unwrap();
    assert_eq!(h.as_of("main", Time(5)), Ok(Some(last)));
}

#[test]
fn time_never_goes_back() {
    let mut h = start(UNIQUE, "main", &[], "", Time(5));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    h.commit("draft", [], "", Time(9)).unwrap();
    let back = |last, given| Refused::TimeGoesBack { last: Time(last), given: Time(given) };
    assert_eq!(h.commit("main", [], "", Time(4)).unwrap_err(), back(5, 4));
    // The other parent counts too.
    assert_eq!(h.merge("main", "draft", "", Time(8)).unwrap_err(), back(9, 8));
}

#[test]
fn a_branch_is_never_replaced() {
    let mut h = start(UNIQUE, "main", &[], "", Time(0));
    let tip = h.tip("main").unwrap();
    assert_eq!(h.branch("main", tip), Err(Refused::BranchExists("main".into())));
}

/// `a` and `b` are merged into each other from older versions. Each then has the row of
/// the other, and one that it alone removed: both removals count.
#[test]
fn crossed_merges_are_possible() {
    let mut h = start(UNIQUE, "a", &[table("t", [("x", 1), ("y", 1)])], "", Time(0));
    h.branch("b", h.tip("a").unwrap()).unwrap();
    h.commit("a", [table("t", [("a", 1), ("x", 1), ("y", 1)])], "", Time(1)).unwrap();
    h.commit("b", [table("t", [("b", 1), ("x", 1), ("y", 1)])], "", Time(1)).unwrap();
    h.branch("old", h.tip("a").unwrap()).unwrap();
    h.merge("a", "b", "", Time(2)).unwrap();
    h.merge("b", "old", "", Time(2)).unwrap();
    // Without the merge of the two ancestors as a base, `a` would come back.
    h.commit("a", [table("t", [("b", 1), ("y", 1)])], "", Time(3)).unwrap();
    h.commit("b", [table("t", [("a", 1), ("b", 1), ("x", 1)])], "", Time(3)).unwrap();
    let id = h.merge("a", "b", "", Time(4)).unwrap().unwrap();
    assert_eq!(rows(&h, id, "t"), [("b", 1)]);
}

// --- Random histories ---

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) % n
    }
}

/// Each branch is followed by hand: the list of its versions, with their times.
#[test]
fn random_histories_keep_their_promises() {
    let (mut conflicts, mut merges, mut lost) = (0, 0, 0);
    for seed in 1..=300 {
        let mut random = Random(seed * 7919);
        // Some histories start with a conflict, and may never have had a valid version.
        let rows = if seed % 3 == 0 { vec![("k", 1), ("k", 2)] } else { vec![] };
        let mut h = start(UNIQUE, "b0", &[table("t", rows)], "", Time(0));
        let mut lived: Vec<Vec<(i64, Id)>> = vec![vec![(0, h.tip("b0").unwrap())]];
        let mut now = 0;
        let mut written = BTreeMap::new();
        for _ in 0..40 {
            now += random.below(3) as i64;
            let b = random.below(lived.len() as u64) as usize;
            let name = format!("b{b}");
            let tip = h.tip(&name).unwrap();
            written.insert(tip, h.state(tip).unwrap());
            match random.below(8) {
                0 if lived.len() < 4 => {
                    h.branch(&format!("b{}", lived.len()), tip).unwrap();
                    lived.push(lived[b].clone());
                }
                1..=3 => {
                    let from = h.tip(&format!("b{}", random.below(lived.len() as u64))).unwrap();
                    let other = h.branches().find(|(_, id)| *id == from).unwrap().0.to_string();
                    if let Some(id) = h.merge(&name, &other, "", Time(now)).unwrap() {
                        merges += 1;
                        lived[b].push((now, id));
                        assert_eq!(h.version(id).unwrap().parents, [tip, from]);
                        assert_eq!(h.merge(&name, &other, "", Time(now)), Ok(None));
                    }
                }
                _ => {
                    let mut t = h.state(tip).unwrap()["t"].clone();
                    let key = ["k", "l", "m", "n", "o"][random.below(5) as usize];
                    let row = (key, random.below(3) as u8);
                    if !t.remove(&row) {
                        t.insert(row);
                    }
                    let id = h.commit(&name, [table("t", t)], "", Time(now)).unwrap();
                    lived[b].push((now, id));
                }
            }
        }
        h = copy(&h);
        for (id, state) in &written {
            assert_eq!(h.state(*id).unwrap(), *state, "seed {seed}: reading again changed {id:?}");
        }
        for limit in [now / 3, now / 2, now, now + 5] {
            lost += pruning_keeps_its_promises(&h, Time(limit), now);
        }
        for (b, versions) in lived.iter().enumerate() {
            let name = format!("b{b}");
            for t in -1..=now + 1 {
                let want = versions.iter().rev().find(|(time, _)| *time <= t).map(|(_, id)| *id);
                assert_eq!(h.as_of(&name, Time(t)), Ok(want), "seed {seed}, {name} at {t}");
                let valid = versions
                    .iter()
                    .rev()
                    .find(|(time, id)| *time <= t && twice(&h.state(*id).unwrap()).is_none());
                assert_eq!(h.valid_as_of(&name, Time(t)), Ok(valid.map(|(_, id)| *id)));
            }
            let log: Vec<Id> = h.log(&name).unwrap().collect();
            for (new, old) in log.iter().zip(log.iter().skip(1)) {
                assert!(h.version(*old).unwrap().time <= h.version(*new).unwrap().time);
                let conflict = twice(&h.state(*new).unwrap());
                assert_eq!(h.version(*new).unwrap().conflict, conflict);
                conflicts += usize::from(conflict.is_some());
                // A difference leads from one version to the other.
                let mut rows = h.state(*old).unwrap()["t"].clone();
                if let Some(d) = h.diff(*old, *new).unwrap().remove("t") {
                    assert!(d.removed.is_subset(&rows) && d.added.is_disjoint(&rows));
                    rows = &(&rows - &d.removed) | &d.added;
                }
                assert_eq!(rows, h.state(*new).unwrap()["t"]);
            }
        }
    }
    eprintln!("{merges} merges, {conflicts} conflicts, {lost} branches pruned");
    assert!(lost > 100);
    assert!(merges > 300 && conflicts > 300);
}

/// Merging a into b, or b into a, gives the same rows.
#[test]
fn a_merge_has_no_favourite_side() {
    for seed in 1..=200 {
        let mut random = Random(seed * 104_729);
        let mut some =
            || (0..6).filter(|_| random.below(2) == 0).map(|x| x as u8).collect::<Vec<u8>>();
        let (base, a, b) = (some(), some(), some());
        let result = |ours: &[u8], theirs: &[u8]| {
            let t = |rows: &[u8]| [table("t", rows.iter().map(|x| ("k", *x)))];
            let mut h = start(ANY, "x", &t(&base), "", Time(0));
            h.branch("y", h.tip("x").unwrap()).unwrap();
            h.commit("x", t(ours), "ours", Time(0)).unwrap();
            h.commit("y", t(theirs), "theirs", Time(0)).unwrap();
            let id = h.merge("x", "y", "", Time(0)).unwrap().unwrap();
            h.state(id).unwrap()["t"].iter().map(|(_, x)| *x).collect::<Vec<_>>()
        };
        let got = result(&a, &b);
        assert_eq!(got, result(&b, &a));
        for x in 0..6 {
            let [base, a, b] = [&base, &a, &b].map(|s| s.contains(&x));
            // The side that changed something decides.
            let want = if a == base { b } else { a };
            assert_eq!(got.contains(&x), want, "{x}");
        }
    }
}

/// Compares a history with the same one after a pruning. Returns the number of branches
/// that were deleted.
fn pruning_keeps_its_promises(h: &History<Test>, limit: Time, now: i64) -> usize {
    let mut p = copy(h);
    let plan = h.prune_dry_run("b0", limit, &[]).unwrap();
    assert_eq!(p.prune("b0", limit, &[]), Ok(plan.clone()));
    // Nothing recent is lost, and what is announced is what happens.
    for id in &plan.versions {
        assert!(h.version(*id).unwrap().time < limit);
        assert!(p.version(*id).is_none() && p.state(*id).is_err());
    }
    let left: Vec<String> = p.branches().map(|(name, _)| name.to_string()).collect();
    for (name, tip) in h.branches() {
        assert_eq!(left.iter().any(|n| n == name), !plan.versions.contains(&tip));
        assert_eq!(plan.branches.contains_key(name), plan.versions.contains(&tip));
    }
    assert!(left.contains(&"b0".to_string()));
    let again = p.prune_dry_run("b0", limit, &[]).unwrap();
    assert!(again.versions.is_empty() && again.branches.is_empty());
    // Pruning in two steps loses the same versions.
    let mut two = copy(h);
    let mut versions = two.prune("b0", Time(limit.0 / 2), &[]).unwrap().versions;
    versions.extend(two.prune("b0", limit, &[]).unwrap().versions);
    assert_eq!(versions, plan.versions);

    for again in [false, true] {
        if again {
            // Deleting the objects loses nothing else, and the rest can still be read.
            let swept = sweep(p.store()).unwrap();
            assert!(swept.objects >= plan.versions.len());
            assert_eq!(sweep(p.store()).unwrap(), Swept::default());
            p = copy(&p);
        }
        for name in &left {
            for t in -1..=now + 6 {
                match p.as_of(name, Time(t)) {
                    Err(refused) => {
                        assert!(t < limit.0 && matches!(refused, Refused::Forgotten { .. }));
                    }
                    Ok(id) => {
                        assert_eq!(Ok(id), h.as_of(name, Time(t)), "{name} at {t}");
                        assert_eq!(p.valid_as_of(name, Time(t)), h.valid_as_of(name, Time(t)));
                        if let Some(id) = id {
                            assert_eq!(p.state(id), h.state(id));
                        }
                    }
                }
            }
            // The same merges, with the same result.
            for other in &left {
                let (mut a, mut b) = (copy(h), copy(&p));
                let time = Time(now + 9);
                let (x, y) = (a.merge(name, other, "", time), b.merge(name, other, "", time));
                assert_eq!(x, y);
                let state = |h: &History<Test>| h.state(h.tip(name).unwrap()).unwrap();
                assert_eq!(state(&a), state(&b));
            }
        }
    }
    plan.branches.len()
}

/// main:   1 --- 2 --- 3 --- 50        `old` stops at 4, `live` goes on at 60.
#[test]
fn pruning_deletes_the_branches_that_stopped_before_the_limit() {
    let mut h = start(UNIQUE, "main", &[table("t", [])], "", Time(1));
    let first = h.tip("main").unwrap();
    let second = h.commit("main", [table("t", [("a", 1)])], "", Time(2)).unwrap();
    h.branch("old", second).unwrap();
    h.branch("live", second).unwrap();
    let third = h.commit("main", [table("t", [("a", 2)])], "", Time(3)).unwrap();
    let old = h.commit("old", [table("t", [("b", 1)])], "", Time(4)).unwrap();
    let mid = h.commit("live", [table("t", [("a", 1), ("c", 1)])], "", Time(5)).unwrap();
    h.commit("main", [table("t", [("a", 3)])], "", Time(50)).unwrap();
    h.commit("live", [table("t", [("a", 1), ("c", 2)])], "", Time(60)).unwrap();

    let plan = h.prune_dry_run("main", Time(40), &[]).unwrap();
    let expected = Pruned {
        versions: BTreeSet::from([first, old]),
        branches: BTreeMap::from([("old".to_string(), old)]),
        // `third` and `mid` were current at 40, and `second` is where main and live part.
        older_kept: BTreeSet::from([second, third, mid]),
    };
    assert_eq!(plan, expected);
    assert!(h.version(old).is_some(), "a dry run changes nothing");
    assert_eq!(h.prune("main", Time(40), &[]), Ok(expected));

    assert_eq!(h.tip("old"), Err(Refused::UnknownBranch("old".into())));
    assert_eq!(h.as_of("main", Time(40)), Ok(Some(third)));
    assert_eq!(h.as_of("main", Time(39)), Err(Refused::Forgotten { before: Time(40) }));
    assert_eq!(h.branch("back", old), Err(Refused::UnknownVersion(old)));
    let id = h.merge("main", "live", "", Time(70)).unwrap().unwrap();
    assert_eq!(rows(&h, id, "t"), [("a", 3), ("c", 2)]);
}

/// Nobody touched `main` since the limit: its last version is still the current one.
#[test]
fn pruning_never_deletes_the_main_branch() {
    let mut h = start(UNIQUE, "main", &[], "", Time(1));
    let last = h.commit("main", [], "", Time(2)).unwrap();
    h.prune("main", Time(1000), &[]).unwrap();
    assert_eq!(h.as_of("main", Time(2)), Ok(Some(last)));
    assert_eq!(h.as_of("main", Time(1)), Err(Refused::Forgotten { before: Time(2) }));
    assert!(h.version(last).unwrap().parents.is_empty());
    assert!(h.commit("main", [], "", Time(3)).is_ok());
    assert_eq!(h.prune("nope", Time(0), &[]), Err(Refused::UnknownBranch("nope".into())));
}

/// `main` was always in conflict. The valid version that was merged into it comes from
/// `side`, and must not be taken for one of `main` once the versions between are gone.
#[test]
fn pruning_does_not_invent_a_valid_version() {
    let both = |k| [(k, 1), (k, 2)];
    let mut h = start(UNIQUE, "main", &[table("t", both("a"))], "", Time(0));
    h.branch("side", h.tip("main").unwrap()).unwrap();
    h.commit("side", [table("t", [])], "", Time(1)).unwrap();
    h.commit("main", [table("t", [both("a"), both("b")].concat())], "", Time(2)).unwrap();
    h.merge("main", "side", "", Time(3)).unwrap();
    h.commit("main", [], "", Time(50)).unwrap();
    h.commit("side", [], "", Time(60)).unwrap();
    assert_eq!(h.valid_as_of("main", Time(50)), Ok(None));
    assert!(!h.prune("main", Time(40), &[]).unwrap().versions.is_empty());
    assert_eq!(h.valid_as_of("main", Time(50)), Ok(None));
}

#[test]
fn a_change_gives_only_the_rows_that_differ() {
    let tables = [table("t", [("a", 1), ("b", 1)])];
    let mut h = start(UNIQUE, "main", &tables, "", Time(0));
    let first = h.tip("main").unwrap();
    let changes = |added: &[Row], removed: &[Row]| Changes {
        added: added.iter().copied().collect(),
        removed: removed.iter().copied().collect(),
    };
    let real = changes(&[("a", 2)], &[("a", 1)]);
    let id = h.change("main", [("t", real.clone())], "", Time(1)).unwrap();
    assert_eq!(rows(&h, id, "t"), [("a", 2), ("b", 1)]);
    assert_eq!(h.diff(first, id), Ok(BTreeMap::from([("t", real.clone())])));
    // The source did not see the last version.
    assert_eq!(h.change("main", [("t", real)], "", Time(2)), Err(Refused::NotFromHere));
    let again = changes(&[("b", 1)], &[]);
    assert_eq!(h.change("main", [("t", again)], "", Time(2)), Err(Refused::NotFromHere));
    assert_eq!(h.tip("main"), Ok(id), "a refused change records nothing");
    let id = h.change("main", [("new", changes(&[], &[]))], "", Time(2)).unwrap();
    assert_eq!(rows(&h, id, "new"), []);
}

/// The invariant is told what changed since the first parent, also by a merge.
#[test]
fn an_invariant_is_told_what_changed() {
    // The messages are what it was told.
    let spy = Test(|step| {
        let changes = &step.changes()?["t"];
        let Some((_, before)) = step.before else {
            return Ok(Some(format!("first: +{:?}", changes.added)));
        };
        assert!(before.conflict.is_some() && before.tables != *step.tables);
        let (from, to) = (before.note, step.note);
        Ok(Some(format!("{from} -> {to}: +{:?} -{:?}", changes.added, changes.removed)))
    });
    let mut h = start(spy, "main", &[table("t", [("a", 1)])], "v0", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    let main = h.commit("main", [table("t", [("a", 1), ("b", 1)])], "v1", Time(1)).unwrap();
    h.commit("draft", [table("t", [])], "v2", Time(1)).unwrap();
    let merge = h.merge("main", "draft", "v3", Time(2)).unwrap().unwrap();
    let told = |id| h.version(id).unwrap().conflict.clone().unwrap();
    assert_eq!(told(h.version(main).unwrap().parents[0]), r#"first: +{("a", 1)}"#);
    assert_eq!(told(main), r#"v0 -> v1: +{("b", 1)} -{}"#);
    assert_eq!(told(merge), r#"v1 -> v3: +{} -{("a", 1)}"#);
}

#[test]
fn a_digest_names_the_content() {
    let mut h = start(UNIQUE, "main", &[table("t", [("a", 1)])], "", Time(0));
    let first = h.tip("main").unwrap();
    h.branch("draft", first).unwrap();
    let main = h.commit("main", [table("t", [("a", 1), ("b", 1)])], "x", Time(1)).unwrap();
    let added = Changes { added: BTreeSet::from([("b", 1)]), removed: BTreeSet::new() };
    let draft = h.change("draft", [("t", added)], "y", Time(2)).unwrap();
    let tables = |id| &h.version(id).unwrap().tables;
    assert_eq!(tables(main), tables(draft));
    assert_ne!(tables(main), tables(first));
    assert_ne!(main, draft, "the note and the time are in the name of a version");
    assert_eq!(main.to_string().parse(), Ok(main));
    for wrong in ["", "1", &main.to_string()[1..], &format!("0{main}"), &format!("+{main}")] {
        assert!(wrong.parse::<Id>().is_err(), "{wrong}");
    }
    assert_ne!(Digest::of(["ab", "c"]), Digest::of(["a", "bc"]));
    assert_ne!(Digest::of([""; 0]), Digest::of([""]));
}

/// These values come from another program:
/// `printf '\0\0\0\0\0\0\0\3abc' | sha256sum`. They must never change.
#[test]
fn a_digest_is_sha_256() {
    let nothing = "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    assert_eq!(Digest::of([""; 0]).to_string(), nothing);
    assert_eq!(
        Digest::of(["abc"]).to_string(),
        "sha256:c3494ca1a2cf8eeb8a11ded316fb55b83c3bbbedb6313cd50415251e5d09e12f"
    );
}

/// Two histories, in a folder that is closed and opened again.
#[test]
fn a_history_is_kept_on_the_disk() {
    let path = std::env::temp_dir().join(format!("herbrand-history-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    let open = |store: &Arc<Folder>, name| History::open(UNIQUE, store.clone(), name);
    let t = |value| [table("t", (0..200).map(|i| (["a", "b"][i % 2], value + i as u8 / 2)))];
    {
        let store = Arc::new(Folder::open(&path).unwrap());
        assert!(open(&store, "one").unwrap().is_none());
        for name in ["one", "two"] {
            let start = || History::start(UNIQUE, store.clone(), name, "main", t(0), "", Time(0));
            start().unwrap();
            assert_eq!(start().err(), Some(Refused::HistoryExists(name.into())));
        }
    }
    let store = Arc::new(Folder::open(&path).unwrap());
    let mut one = open(&store, "one").unwrap().unwrap();
    let mut late = open(&store, "one").unwrap().unwrap();
    let first = one.tip("main").unwrap();
    let id = one.commit("main", t(1), "x", Time(1)).unwrap();
    // The other one did not see it: it can still answer, but it cannot write.
    assert_eq!(late.commit("main", t(2), "y", Time(1)), Err(Refused::Moved));
    assert_eq!((late.tip("main"), late.version(id).is_none()), (Ok(first), true));

    let again = open(&store, "one").unwrap().unwrap();
    assert_eq!(again.log("main").unwrap().collect::<Vec<_>>(), [id, first]);
    assert_eq!(again.state(id), one.state(id));
    assert_eq!(again.version(id).unwrap().note, "x");
    assert_eq!(again.version(id).unwrap().conflict, Some("a is both 1 and 2".into()));

    // The refused commit left some objects, and the pruned version others.
    one.prune("main", Time(1), &[]).unwrap();
    let pruned = one.prune("main", Time(5), &[]).unwrap();
    assert_eq!(pruned.versions.into_iter().collect::<Vec<_>>(), [first]);
    let other = Folder::open(&path).unwrap();
    assert!(sweep(&store).unwrap_err().to_string().contains("another program"));
    drop(other);
    let swept = sweep(&store).unwrap();
    assert!(swept.objects >= 4 && swept.bytes > 500, "{swept:?}");
    assert_eq!(sweep(&store).unwrap(), Swept::default());
    // `two` still uses the rows of the version that is gone.
    let two = open(&store, "two").unwrap().unwrap();
    assert_eq!(two.state(two.tip("main").unwrap()).unwrap(), BTreeMap::from(t(0)));
    let mut one = open(&store, "one").unwrap().unwrap();
    assert_eq!(one.state(id).unwrap(), BTreeMap::from(t(1)));
    // What was swept can be written again.
    one.commit("main", t(2), "", Time(9)).unwrap();
    let one = open(&store, "one").unwrap().unwrap();
    assert_eq!(one.state(one.tip("main").unwrap()).unwrap(), BTreeMap::from(t(2)));
    std::fs::remove_dir_all(&path).unwrap();
}

/// Another history relies on a version of a branch that goes away.
#[test]
fn pruning_keeps_what_is_needed() {
    let mut h = start(UNIQUE, "main", &[table("t", [])], "", Time(0));
    h.branch("old", h.tip("main").unwrap()).unwrap();
    let needed = h.commit("old", [table("t", [("a", 1)])], "", Time(1)).unwrap();
    let tip = h.commit("old", [table("t", [("a", 2)])], "", Time(2)).unwrap();
    h.commit("main", [], "", Time(9)).unwrap();
    let pruned = h.prune("main", Time(5), &[needed]).unwrap();
    assert!(pruned.versions.contains(&tip) && pruned.branches.contains_key("old"));
    sweep(h.store()).unwrap();
    let mut h = copy(&h);
    assert_eq!(rows(&h, needed, "t"), [("a", 1)]);
    h.branch("back", needed).unwrap();
    // Until nobody needs it.
    let mut h = copy(&h);
    h.commit("main", [], "", Time(20)).unwrap();
    assert!(h.prune("main", Time(15), &[]).unwrap().versions.contains(&needed));
    assert!(copy(&h).version(needed).is_none());
}

/// The bytes of a version and of a history. If this fails, old folders cannot be read.
#[test]
fn the_format_does_not_change() {
    let mut h = start(UNIQUE, "main", &[table("t", [("a", 1), ("a", 2)])], "note", Time(-2));
    h.commit("main", [], "", Time(3)).unwrap();
    h.prune("main", Time(3), &[]).unwrap();
    h.commit("main", [], "", Time(700)).unwrap();
    h.prune("main", Time(700), &[]).unwrap();
    assert_eq!(
        h.store().roots().unwrap()["h"].to_string(),
        "sha256:d9cfd1d789a82fe7133aa1eb32c8a1d119a68728a0ce418b0dec4559d1e3fdd3"
    );
}

/// The same rows, note, time and parent: this is the same version, wherever it is recorded.
#[test]
fn two_branches_can_record_the_same_version() {
    let mut h = start(UNIQUE, "main", &[table("t", [])], "", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    let a = h.commit("main", [table("t", [("a", 1)])], "", Time(1)).unwrap();
    let b = h.commit("draft", [table("t", [("a", 1)])], "", Time(1)).unwrap();
    assert_eq!(a, b);
    assert_eq!(h.merge("main", "draft", "", Time(2)), Ok(None));
}
