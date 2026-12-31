//! The history of `history/` knows nothing about Herbrand, and Herbrand nothing about it.
//! Here is all that it takes to use both: the rows are those of a `Schema`, and the
//! invariant is that the program accepts them.

use herbrand::data::Row;
use herbrand::rules::{Invalid, Rules, World};
use herbrand_history::{History, State, Time, table};

mod swipl;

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
        r#"`one_segment` is broken by the data: c = "c42", s = Partner, t = Vip"#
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
            &world(&rules, &state).unwrap().query("client(c, s), rebate(c) = r", 10).unwrap(),
        )
    };
    assert_eq!(ask("main", 15), "c = \"c42\", s = Standard, r = 0\n");
    assert_eq!(ask("main", 25), "c = \"c42\", s = Vip, r = 10\n");
    assert_eq!(ask("main", 40), "c = \"c42\", s = Partner, r = 0\n");
    assert_eq!(ask("promo", 25), "c = \"c42\", s = Partner, r = 0\n");
}
