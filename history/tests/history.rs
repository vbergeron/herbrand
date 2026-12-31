use std::collections::{BTreeMap, BTreeSet};

use herbrand_history::{
    Changes, Digest, History, Id, Invariant, Pruned, Refused, State, Time, table,
};

type Row = (&'static str, u8);

/// One value for each key: what a unique key says in a database.
fn unique(s: &State<&'static str, Row>, _: &&'static str) -> Result<(), String> {
    for rows in s.values() {
        for ((k, a), (l, b)) in rows.iter().zip(rows.iter().skip(1)) {
            if k == l {
                return Err(format!("{k} is both {a} and {b}"));
            }
        }
    }
    Ok(())
}

fn rows<I: Invariant<&'static str, Row, &'static str>>(
    h: &History<&'static str, Row, &'static str, I>,
    id: Id,
    name: &str,
) -> Vec<Row> {
    h.state(id).unwrap()[name].iter().copied().collect()
}

#[test]
fn a_commit_keeps_the_other_tables() {
    let start = [table("client", [("ann", 1)]), table("order", [("o1", 5)])];
    let mut h = History::start(unique, "main", start, "start", Time(0));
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
    let mut h = History::start(unique, "main", [], "start", Time(0));
    let id = h.commit("main", [table("client", [])], "empty", Time(1)).unwrap();
    let first = h.version(id).unwrap().parents[0];
    assert!(!h.state(first).unwrap().contains_key("client"));
    let changes = Changes { added: BTreeSet::new(), removed: BTreeSet::new() };
    assert_eq!(h.diff(first, id).unwrap(), BTreeMap::from([("client", changes)]));
}

#[test]
fn a_merge_takes_both_changes() {
    let start = [table("client", [("ann", 1), ("bob", 1), ("cat", 1)])];
    let mut h = History::start(unique, "main", start, "start", Time(0));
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
    let start = [table("client", [("ann", 1)])];
    let mut h = History::start(unique, "main", start, "start", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    let ours = h.commit("main", [table("client", [("ann", 2)])], "", Time(1)).unwrap();
    h.commit("draft", [table("client", [("ann", 3)])], "", Time(1)).unwrap();
    let merge = h.merge("main", "draft", "", Time(2)).unwrap().unwrap();
    let conflict = |h: &History<_, _, _, _>, id| h.version(id).unwrap().conflict.clone();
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
    let start = [table("t", [("a", 1)]), table("typo", [("a", 1)])];
    let mut h = History::start(unique, "main", start, "", Time(0));
    for name in ["same", "changed"] {
        h.branch(name, h.tip("main").unwrap()).unwrap();
        h.commit(name, [table("t", [("b", 1)])], "", Time(1)).unwrap();
    }
    h.commit("changed", [table("typo", [("a", 1), ("b", 1)])], "", Time(1)).unwrap();
    h.remove("main", &"typo", "", Time(1)).unwrap();
    h.commit("main", [], "", Time(1)).unwrap();
    h.compress();
    let id = h.merge("main", "same", "", Time(2)).unwrap().unwrap();
    assert!(!h.state(id).unwrap().contains_key("typo"));
    let id = h.merge("main", "changed", "", Time(3)).unwrap().unwrap();
    assert_eq!(rows(&h, id, "typo"), [("b", 1)]);
}

/// A side that is in conflict can be merged, and the other side can be what solves it.
#[test]
fn a_conflict_can_be_merged() {
    let mut h = History::start(unique, "main", [table("t", [("a", 1), ("a", 2)])], "", Time(0));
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
    let mut h = History::start(unique, "main", [table("t", [])], "start", Time(0));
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
    let mut h = History::start(unique, "main", [], "a", Time(5));
    let last = h.commit("main", [], "b", Time(5)).unwrap();
    assert_eq!(h.as_of("main", Time(5)), Ok(Some(last)));
}

#[test]
fn time_never_goes_back() {
    let mut h = History::start(unique, "main", [], "", Time(5));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    h.commit("draft", [], "", Time(9)).unwrap();
    let back = |last, given| Refused::TimeGoesBack { last: Time(last), given: Time(given) };
    assert_eq!(h.commit("main", [], "", Time(4)).unwrap_err(), back(5, 4));
    // The other parent counts too.
    assert_eq!(h.merge("main", "draft", "", Time(8)).unwrap_err(), back(9, 8));
}

#[test]
fn a_branch_is_never_replaced() {
    let mut h = History::start(unique, "main", [], "", Time(0));
    let tip = h.tip("main").unwrap();
    assert_eq!(h.branch("main", tip), Err(Refused::BranchExists("main".into())));
}

/// `a` and `b` are merged into each other from older versions. Each then has the row of
/// the other, and one that it alone removed: both removals count.
#[test]
fn crossed_merges_are_possible() {
    let mut h = History::start(unique, "a", [table("t", [("x", 1), ("y", 1)])], "", Time(0));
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
        let start = if seed % 3 == 0 { vec![("k", 1), ("k", 2)] } else { vec![] };
        let mut h = History::start(unique, "b0", [table("t", start)], "", Time(0));
        let mut lived: Vec<Vec<(i64, Id)>> = vec![vec![(0, h.tip("b0").unwrap())]];
        let mut now = 0;
        let mut written = BTreeMap::new();
        for _ in 0..40 {
            now += random.below(3) as i64;
            let b = random.below(lived.len() as u64) as usize;
            let name = format!("b{b}");
            let tip = h.tip(&name).unwrap();
            written.insert(tip, h.state(tip).unwrap());
            if random.below(10) == 0 {
                h.compress();
            }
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
                    let mut t = (*h.state(tip).unwrap()["t"]).clone();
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
        h.compress();
        for (id, state) in &written {
            assert_eq!(h.state(*id).unwrap(), *state, "seed {seed}: compressing changed {id:?}");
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
                    .find(|(time, id)| *time <= t && unique(&h.state(*id).unwrap(), &"").is_ok());
                assert_eq!(h.valid_as_of(&name, Time(t)), Ok(valid.map(|(_, id)| *id)));
            }
            let log: Vec<Id> = h.log(&name).unwrap().collect();
            for (new, old) in log.iter().zip(log.iter().skip(1)) {
                assert!(h.version(*old).unwrap().time <= h.version(*new).unwrap().time);
                let conflict = unique(&h.state(*new).unwrap(), &"").err();
                assert_eq!(h.version(*new).unwrap().conflict, conflict);
                conflicts += usize::from(conflict.is_some());
                // A difference leads from one version to the other.
                let mut rows = (*h.state(*old).unwrap()["t"]).clone();
                if let Some(d) = h.diff(*old, *new).unwrap().remove("t") {
                    assert!(d.removed.is_subset(&rows) && d.added.is_disjoint(&rows));
                    rows = &(&rows - &d.removed) | &d.added;
                }
                assert_eq!(rows, *h.state(*new).unwrap()["t"]);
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
    let any = |_: &State<&str, u64>, _: &&str| Ok::<(), String>(());
    for seed in 1..=200 {
        let mut random = Random(seed * 104_729);
        let mut some = || (0..6).filter(|_| random.below(2) == 0).collect::<Vec<u64>>();
        let (base, a, b) = (some(), some(), some());
        let result = |ours: &[u64], theirs: &[u64]| {
            let t = |rows: &[u64]| [table("t", rows.to_vec())];
            let mut h = History::start(any, "x", t(&base), "", Time(0));
            h.branch("y", h.tip("x").unwrap()).unwrap();
            h.commit("x", t(ours), "", Time(0)).unwrap();
            h.commit("y", t(theirs), "", Time(0)).unwrap();
            let id = h.merge("x", "y", "", Time(0)).unwrap().unwrap();
            h.state(id).unwrap()["t"].iter().copied().collect::<Vec<_>>()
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

/// One row changes each time, in a table of 1,000: 300 versions, on two branches.
#[test]
fn compressing_saves_memory_and_loses_nothing() {
    let any = |_: &State<&str, u32>, _: &&str| Ok::<(), String>(());
    let mut rows: BTreeSet<u32> = (0..1000).collect();
    let start = [table("t", rows.clone()), table("fixed", 0..500)];
    let mut h = History::start(any, "main", start, "", Time(0));
    let mut written = vec![(h.tip("main").unwrap(), rows.clone())];
    for i in 1..300 {
        if i == 100 {
            h.branch("draft", h.tip("main").unwrap()).unwrap();
        }
        rows.remove(&i);
        rows.insert(1000 + i);
        let id = h.commit("main", [table("t", rows.clone())], "", Time(i.into())).unwrap();
        written.push((id, rows.clone()));
        if i == 150 {
            h.compress();
        }
    }
    let same = |h: &History<_, _, _, _>| {
        for (id, rows) in &written {
            assert_eq!(*h.state(*id).unwrap()["t"], *rows);
            assert_eq!(h.state(*id).unwrap()["fixed"].len(), 500);
        }
    };
    same(&h);
    h.compress();
    same(&h);
    // Whole: the first one, 9 regular steps and 2 tips. Otherwise 2 rows for each version.
    let kept = h.rows_kept();
    eprintln!("{kept} rows kept");
    assert!(kept < 500 + 12 * 1000 + 2 * 300, "{kept} rows, instead of 300,500");
    h.compress();
    assert_eq!(h.rows_kept(), kept, "nothing is left to compress");
}

/// Every row changes: keeping the changes would take twice as much.
#[test]
fn a_table_that_changes_completely_stays_whole() {
    let any = |_: &State<&str, u32>, _: &&str| Ok::<(), String>(());
    let mut h = History::start(any, "main", [table("t", 0..10)], "", Time(0));
    for i in 1..10 {
        h.commit("main", [table("t", i * 10..i * 10 + 10)], "", Time(0)).unwrap();
    }
    h.compress();
    assert_eq!(h.rows_kept(), 100);
}

/// Compares a history with the same one after a pruning. Returns the number of branches
/// that were deleted.
fn pruning_keeps_its_promises<I>(
    h: &History<&'static str, Row, &'static str, I>,
    limit: Time,
    now: i64,
) -> usize
where
    I: Invariant<&'static str, Row, &'static str, Error = String> + Clone,
{
    let mut p = h.clone();
    let plan = h.prune_dry_run("b0", limit).unwrap();
    assert_eq!(p.prune("b0", limit), Ok(plan.clone()));
    // Nothing recent is lost, and what is announced is what happens.
    for id in &plan.versions {
        assert!(h.version(*id).unwrap().time < limit);
        assert!(p.version(*id).is_none() && p.state(*id).is_none());
    }
    let left: Vec<String> = p.branches().map(|(name, _)| name.to_string()).collect();
    for (name, tip) in h.branches() {
        assert_eq!(left.iter().any(|n| n == name), !plan.versions.contains(&tip));
        assert_eq!(plan.branches.contains_key(name), plan.versions.contains(&tip));
    }
    assert!(left.contains(&"b0".to_string()));
    let again = p.prune_dry_run("b0", limit).unwrap();
    assert!(again.versions.is_empty() && again.branches.is_empty());
    // Pruning in two steps loses the same versions.
    let mut two = h.clone();
    let mut versions = two.prune("b0", Time(limit.0 / 2)).unwrap().versions;
    versions.extend(two.prune("b0", limit).unwrap().versions);
    assert_eq!(versions, plan.versions);

    for compressed in [false, true] {
        if compressed {
            p.compress();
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
                let (mut a, mut b) = (h.clone(), p.clone());
                let time = Time(now + 9);
                let (x, y) = (a.merge(name, other, "", time), b.merge(name, other, "", time));
                assert_eq!(x, y);
                let state = |h: &History<_, _, _, _>| h.state(h.tip(name).unwrap()).unwrap();
                assert_eq!(state(&a), state(&b));
            }
        }
    }
    plan.branches.len()
}

/// main:   1 --- 2 --- 3 --- 50        `old` stops at 4, `live` goes on at 60.
#[test]
fn pruning_deletes_the_branches_that_stopped_before_the_limit() {
    let mut h = History::start(unique, "main", [table("t", [])], "", Time(1));
    let first = h.tip("main").unwrap();
    let second = h.commit("main", [table("t", [("a", 1)])], "", Time(2)).unwrap();
    h.branch("old", second).unwrap();
    h.branch("live", second).unwrap();
    let third = h.commit("main", [table("t", [("a", 2)])], "", Time(3)).unwrap();
    let old = h.commit("old", [table("t", [("b", 1)])], "", Time(4)).unwrap();
    let mid = h.commit("live", [table("t", [("a", 1), ("c", 1)])], "", Time(5)).unwrap();
    h.commit("main", [table("t", [("a", 3)])], "", Time(50)).unwrap();
    h.commit("live", [table("t", [("a", 1), ("c", 2)])], "", Time(60)).unwrap();

    let plan = h.prune_dry_run("main", Time(40)).unwrap();
    let expected = Pruned {
        versions: BTreeSet::from([first, old]),
        branches: BTreeMap::from([("old".to_string(), old)]),
        // `third` and `mid` were current at 40, and `second` is where main and live part.
        older_kept: BTreeSet::from([second, third, mid]),
    };
    assert_eq!(plan, expected);
    assert!(h.version(old).is_some(), "a dry run changes nothing");
    assert_eq!(h.prune("main", Time(40)), Ok(expected));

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
    let mut h = History::start(unique, "main", [], "", Time(1));
    let last = h.commit("main", [], "", Time(2)).unwrap();
    h.prune("main", Time(1000)).unwrap();
    assert_eq!(h.as_of("main", Time(2)), Ok(Some(last)));
    assert_eq!(h.as_of("main", Time(1)), Err(Refused::Forgotten { before: Time(2) }));
    assert!(h.version(last).unwrap().parents.is_empty());
    assert!(h.commit("main", [], "", Time(3)).is_ok());
    assert_eq!(h.prune("nope", Time(0)), Err(Refused::UnknownBranch("nope".into())));
}

/// `main` was always in conflict. The valid version that was merged into it comes from
/// `side`, and must not be taken for one of `main` once the versions between are gone.
#[test]
fn pruning_does_not_invent_a_valid_version() {
    let both = |k| [(k, 1), (k, 2)];
    let mut h = History::start(unique, "main", [table("t", both("a"))], "", Time(0));
    h.branch("side", h.tip("main").unwrap()).unwrap();
    h.commit("side", [table("t", [])], "", Time(1)).unwrap();
    h.commit("main", [table("t", [both("a"), both("b")].concat())], "", Time(2)).unwrap();
    h.merge("main", "side", "", Time(3)).unwrap();
    h.commit("main", [], "", Time(50)).unwrap();
    h.commit("side", [], "", Time(60)).unwrap();
    assert_eq!(h.valid_as_of("main", Time(50)), Ok(None));
    assert!(!h.prune("main", Time(40)).unwrap().versions.is_empty());
    assert_eq!(h.valid_as_of("main", Time(50)), Ok(None));
}

#[test]
fn a_change_gives_only_the_rows_that_differ() {
    let start = [table("t", [("a", 1), ("b", 1)])];
    let mut h = History::start(unique, "main", start, "", Time(0));
    let first = h.tip("main").unwrap();
    let changes = |added: &[Row], removed: &[Row]| Changes {
        added: added.iter().copied().collect(),
        removed: removed.iter().copied().collect(),
    };
    let real = changes(&[("a", 2)], &[("a", 1)]);
    let id = h.change("main", [("t", real.clone())], "", Time(1)).unwrap();
    assert_eq!(rows(&h, id, "t"), [("a", 2), ("b", 1)]);
    assert_eq!(h.diff(first, id), Some(BTreeMap::from([("t", real.clone())])));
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
    struct Spy;
    impl Invariant<&'static str, Row, &'static str> for Spy {
        type Error = String;
        fn check(&self, _: &State<&'static str, Row>, _: &&'static str) -> Result<(), String> {
            unreachable!("`check_step` replaces it")
        }
        // The messages are what it was told.
        fn check_step(
            &self,
            step: &herbrand_history::Step<'_, &'static str, Row, &'static str, String>,
        ) -> Result<(), String> {
            let Some(before) = &step.before else { return Err("first".into()) };
            assert!(before.conflict.is_some() && before.id < step.id);
            let t = &before.changes["t"];
            Err(format!("{} -> {}: +{:?} -{:?}", before.note, step.note, t.added, t.removed))
        }
    }
    let mut h = History::start(Spy, "main", [table("t", [("a", 1)])], "v0", Time(0));
    h.branch("draft", h.tip("main").unwrap()).unwrap();
    let main = h.commit("main", [table("t", [("a", 1), ("b", 1)])], "v1", Time(1)).unwrap();
    h.commit("draft", [table("t", [])], "v2", Time(1)).unwrap();
    let merge = h.merge("main", "draft", "v3", Time(2)).unwrap().unwrap();
    let told = |id| h.version(id).unwrap().conflict.clone().unwrap();
    assert_eq!(told(main), r#"v0 -> v1: +{("b", 1)} -{}"#);
    assert_eq!(told(merge), r#"v1 -> v3: +{} -{("a", 1)}"#);
}

#[test]
fn a_digest_names_the_content() {
    let bytes = |r: &Row| format!("{r:?}");
    let mut h = History::start(unique, "main", [table("t", [("a", 1)])], "", Time(0));
    let first = h.tip("main").unwrap();
    h.branch("draft", first).unwrap();
    let main = h.commit("main", [table("t", [("a", 1), ("b", 1)])], "x", Time(1)).unwrap();
    let draft = h.commit("draft", [table("t", [("b", 1), ("a", 1)])], "y", Time(2)).unwrap();
    assert_eq!(h.digests(main, bytes), h.digests(draft, bytes));
    assert_ne!(h.digests(main, bytes), h.digests(first, bytes));
    let before = h.digests(main, bytes);
    h.compress();
    assert_eq!(h.digests(main, bytes), before);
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
