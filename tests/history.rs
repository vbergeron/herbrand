//! The history of `history/` knows nothing about Herbrand, and Herbrand nothing about it.
//! Here is all that it takes to use both: the rows are those of a `Schema`, and the
//! invariant is each `given`.

use herbrand::analyse;
use herbrand::core::Program;
use herbrand::data::{Row, Schema, Value};
use herbrand::eval::{Evaluator, World};
use herbrand_history::{History, Refused, State, Time, table};

const PROGRAM: &str = "symbol Person
type Segment = Vip | Partner | Standard
input client(id: Person, segment: Segment)
input visit(id: Person)
given one_segment(c, s, t): client(c, s), client(c, t) -> s = t
rule rebate(c: Person): Nat?
| vip: client(c, Vip) -> rebate(c) = 10
| other: client(c, s), s != Vip -> rebate(c) = 0";

/// Where the rows of a version come from.
type Note = &'static str;

fn world(state: &State<String, Row>) -> World {
    state.iter().map(|(name, rows)| (name.clone(), rows.iter().map(Row::terms).collect())).collect()
}

/// Every input is there, and every `given` holds.
fn accepted(program: &Program, state: &State<String, Row>) -> Result<(), String> {
    if let Some(t) = Schema::new(program).tables().find(|t| !state.contains_key(t.name())) {
        return Err(format!("no data for `{}`", t.name()));
    }
    match Evaluator::new(program).is_world(&world(state)) {
        Ok(true) => Ok(()),
        _ => Err("a `given` is broken".into()),
    }
}

#[test]
fn a_program_and_a_history_fit_together() {
    let program = analyse(PROGRAM).unwrap();
    let schema = Schema::new(&program);
    let clients = |rows: &[(&str, &str)]| {
        let t = schema.table("client").unwrap();
        let row = |(id, s): &(&str, &str)| {
            t.row([("id", (*id).into()), ("segment", (*s).into())]).unwrap()
        };
        table("client".to_string(), rows.iter().map(row))
    };
    let invariant = |s: &State<String, Row>| accepted(&program, s);

    let missing = History::start(invariant, "main", [clients(&[])], "crm", Time(0)).err();
    assert_eq!(missing, Some(Refused::Broken("no data for `visit`".into())));

    let start = [clients(&[("c42", "Standard")]), table("visit".to_string(), [])];
    let mut h: History<_, _, Note, _> =
        History::start(invariant, "main", start, "crm, web", Time(10)).unwrap();
    h.branch("promo", h.tip("main").unwrap()).unwrap();
    h.commit("main", [clients(&[("c42", "Vip")])], "crm", Time(20)).unwrap();
    h.commit("promo", [clients(&[("c42", "Partner")])], "by hand", Time(20)).unwrap();

    // The program says that a customer has one segment: this is what a conflict is.
    let conflict = h.merge("main", "promo", "", Time(30)).unwrap_err();
    assert_eq!(conflict, Refused::Broken("a `given` is broken".into()));

    // The same question, at two moments.
    let rebate = |time| {
        let id = h.as_of("main", Time(time)).unwrap().unwrap();
        let c42 = Value::Symbol("c42".into()).term();
        let answers = Evaluator::new(&program)
            .call(&world(&h.state(id).unwrap()), "rebate", &[Some(c42.clone())])
            .unwrap();
        answers.into_iter().map(|t| t.last().unwrap().clone()).collect::<Vec<_>>()
    };
    assert_eq!(rebate(15), [Value::Int(0).term()]);
    assert_eq!(rebate(25), [Value::Int(10).term()]);
}
