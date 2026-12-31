//! The history of `history/` knows nothing about Herbrand, and Herbrand nothing about it.
//! Here is all that it takes to use both: the rows are those of a `Schema`, and the
//! invariant is that the program accepts them.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use herbrand::data::Row;
use herbrand::rules::{Invalid, Rules, World};
use herbrand_history::{Changes, History, Id, Invariant, State, Step, Time, table};

mod swipl;

type Note = &'static str;

const PROGRAM: &str = "symbol Person
type Segment = Vip | Partner | Standard
input client(id: Person, segment: Segment)
input visit(id: Person)
given one_segment(c, s, t): client(c, s), client(c, t) -> s = t
rule rebate(c: Person): Nat?
| vip: client(c, Vip) -> rebate(c) = 10
| other: client(c, s), s != Vip -> rebate(c) = 0";

fn world<'a>(rules: &'a Rules, state: &State<String, Row>) -> Result<World<'a>, Vec<Invalid>> {
    rules.world(state.iter().map(|(name, rows)| (name, rows.iter())))
}

#[test]
fn a_program_and_a_history_fit_together() {
    let rules = Rules::new(PROGRAM).unwrap();
    let clients = |rows: &[(&str, &str)]| {
        let t = rules.schema().table("client").unwrap();
        let row = |(id, s): &(&str, &str)| {
            t.row([("id", (*id).into()), ("segment", (*s).into())]).unwrap()
        };
        table("client".to_string(), rows.iter().map(row))
    };
    let accepted = |s: &State<String, Row>, _: &&str| world(&rules, s).map(|_| ());

    let h = History::start(accepted, "main", [clients(&[])], "crm", Time(0));
    let first = h.version(h.tip("main").unwrap()).unwrap();
    assert_eq!(first.conflict, Some(vec![Invalid::Missing("visit".into())]));

    let start = [clients(&[("c42", "Standard")]), table("visit".to_string(), [])];
    let mut h = History::start(accepted, "main", start, "crm, web", Time(10));
    h.branch("promo", h.tip("main").unwrap()).unwrap();
    h.commit("main", [clients(&[("c42", "Vip")])], "crm", Time(20)).unwrap();
    h.commit("promo", [clients(&[("c42", "Partner")])], "by hand", Time(20)).unwrap();

    // The program says that a customer has one segment: this is what a conflict is.
    let merge = h.merge("main", "promo", "", Time(30)).unwrap().unwrap();
    assert_eq!(
        h.version(merge).unwrap().conflict.as_ref().unwrap()[0].to_string(),
        "`one_segment` is broken by the data: c = c42, s = Partner, t = Vip"
    );
    // Nobody can ask it a question, but the last valid version is still there.
    assert!(world(&rules, &h.state(merge).unwrap()).is_err());
    assert_eq!(h.valid_as_of("main", Time(30)), h.as_of("main", Time(25)));
    h.commit("main", [clients(&[("c42", "Partner")])], "solved", Time(40)).unwrap();
    assert_eq!(h.valid_as_of("main", Time(40)), h.as_of("main", Time(40)));

    if !swipl::available() {
        return;
    }
    // The same question, at two moments and on two branches.
    let ask = |branch, time| {
        let id = h.as_of(branch, Time(time)).unwrap().unwrap();
        let state = h.state(id).unwrap();
        swipl::run(
            &world(&rules, &state).unwrap().query("client(c?, s?), rebate(c?) = r?", 10).unwrap(),
        )
    };
    assert_eq!(ask("main", 15), "c? = c42, s? = Standard, r? = 0\n");
    assert_eq!(ask("main", 25), "c? = c42, s? = Vip, r? = 10\n");
    assert_eq!(ask("main", 40), "c? = c42, s? = Partner, r? = 0\n");
    assert_eq!(ask("promo", 25), "c? = c42, s? = Partner, r? = 0\n");
}

/// Accepts data as fast as it can: a version only checks what changed since the one before,
/// and keeps the result for the questions.
struct Keeper<'a> {
    rules: &'a Rules,
    worlds: RefCell<BTreeMap<Id, Rc<World<'a>>>>,
    full_checks: Cell<usize>,
}

impl Invariant<String, Row, Note> for Keeper<'_> {
    type Error = Vec<Invalid>;

    fn check(&self, state: &State<String, Row>, _: &Note) -> Result<(), Vec<Invalid>> {
        world(self.rules, state).map(|_| ())
    }

    fn check_step(
        &self,
        step: &Step<'_, String, Row, Note, Vec<Invalid>>,
    ) -> Result<(), Vec<Invalid>> {
        let before = step.before.as_ref();
        let known = before.and_then(|b| Some((b, self.worlds.borrow().get(&b.id)?.clone())));
        let world = match known {
            Some((b, world)) => {
                world.change(b.changes.iter().map(|(n, c)| (n, &c.added, &c.removed)))?
            }
            // The first version, or one that follows a conflict.
            None => {
                self.full_checks.set(self.full_checks.get() + 1);
                world(self.rules, step.state)?
            }
        };
        self.worlds.borrow_mut().insert(step.id, Rc::new(world));
        Ok(())
    }
}

#[test]
fn a_version_only_checks_what_changed() {
    let rules = Rules::new(PROGRAM).unwrap();
    let row = |id: &str, segment: &str| {
        let t = rules.schema().table("client").unwrap();
        t.row([("id", id.into()), ("segment", segment.into())]).unwrap()
    };
    let add = |row: Row| {
        [("client".to_string(), Changes { added: [row].into(), removed: BTreeSet::new() })]
    };
    let keeper = Keeper { rules: &rules, worlds: RefCell::default(), full_checks: Cell::new(0) };
    let start = [table("client".to_string(), []), table("visit".to_string(), [])];
    let mut h = History::start(keeper, "main", start, "", Time(0));
    for i in 0..20 {
        h.change("main", add(row(&format!("c{i}"), "Vip")), "", Time(i)).unwrap();
    }
    assert_eq!(h.invariant().full_checks.get(), 1);

    let id = h.change("main", add(row("c7", "Partner")), "", Time(20)).unwrap();
    let conflict = h.version(id).unwrap().conflict.as_ref().unwrap();
    let message = "`one_segment` is broken by the data: c = c7, s = Partner, t = Vip";
    assert_eq!(conflict[0].to_string(), message);
    let keeper = h.invariant();
    // What is kept is the same as what a full check gives.
    for id in h.log("main").unwrap() {
        let full = world(&rules, &h.state(id).unwrap());
        assert_eq!(full.is_ok(), keeper.worlds.borrow().contains_key(&id));
        if let Ok(full) = full {
            let kept = &keeper.worlds.borrow()[&id];
            assert_eq!(kept.query("client(c?, s?)", 10), full.query("client(c?, s?)", 10));
        }
    }
}
