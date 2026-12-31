//! Values from outside: what is accepted, what is refused, and that they mean the same
//! thing to the rest of the program.

use std::collections::BTreeSet;

use herbrand::analyse;
use herbrand::core::{Program, Term};
use herbrand::data::{Raw, Row, Schema, Value};
use herbrand::eval::{Evaluator, World};

const PROGRAM: &str = "symbol Person
type Segment = Vip | Standard
type Line = { qty: Nat, price: Int }
type Tree = { size: Nat, children: [Tree] }
input client(id: Person, segment: Segment)
input order(by: Person, lines: [Line])
input shelf(tree: Tree)
rule total(ls: [Line]): Int
| empty: total([]) = 0
| next: total([l, ..rest]) = l.qty * l.price + total(rest)
rule spent(p: Person, n: Int)
| only: order(p, ls), not client(p, Vip) -> spent(p, total(ls))";

fn program() -> Program {
    analyse(PROGRAM).unwrap()
}

fn line(qty: i64, price: i64) -> Raw {
    Raw::record([("qty", qty.into()), ("price", price.into())])
}

fn problems(input: &str, columns: Vec<(&str, Raw)>) -> Vec<String> {
    let program = program();
    let table = Schema::new(&program).table(input).unwrap();
    table.row(columns).unwrap_err().iter().map(|p| p.to_string()).collect()
}

fn client(program: &Program, id: &str, segment: &str) -> Row {
    let table = Schema::new(program).table("client").unwrap();
    table.row([("id", id.into()), ("segment", segment.into())]).unwrap()
}

#[test]
fn a_schema_lists_every_input_and_nothing_else() {
    let program = program();
    let shown: Vec<String> = Schema::new(&program)
        .tables()
        .map(|t| {
            let columns: Vec<_> = t.columns().map(|(n, ty)| format!("{n}: {ty}")).collect();
            format!("{}({})", t.name(), columns.join(", "))
        })
        .collect();
    assert_eq!(
        shown,
        [
            "client(id: Person, segment: Segment)",
            "order(by: Person, lines: [Line])",
            "shelf(tree: Tree)"
        ]
    );
    assert!(Schema::new(&program).table("total").is_none(), "a rule is not filled from outside");
}

#[test]
fn a_row_does_not_depend_on_the_order_of_the_source() {
    let program = program();
    let order = Schema::new(&program).table("order").unwrap();
    let a = order.row([("by", "c42".into()), ("lines", vec![line(2, 10)].into())]).unwrap();
    let swapped = Raw::record([("price", 10.into()), ("qty", 2.into())]);
    let b = order.row([("lines", vec![swapped].into()), ("by", "c42".into())]).unwrap();
    assert_eq!(a, b);
    assert_eq!(BTreeSet::from([a.clone(), b]).len(), 1);
    assert_eq!(a.to_string(), r#"order("c42", [{ qty: 2, price: 10 }])"#);
}

#[test]
fn every_problem_is_reported_with_its_place() {
    let bad = Raw::record([("qty", (-1).into()), ("price", "10".into()), ("vat", 5.into())]);
    let lines = Raw::List(vec![line(1, 1), bad, Raw::Int(3)]);
    assert_eq!(
        problems("order", vec![("lines", lines), ("extra", 1.into())]),
        [
            "by: missing",
            "lines[1].qty: expected an integer from 0, found -1",
            "lines[1].price: expected an integer, found \"10\"",
            "lines[1].vat: not declared in the program",
            "lines[2]: expected a record Line, found 3",
            "extra: not declared in the program",
        ]
    );
    assert_eq!(
        problems("client", vec![("id", 42.into()), ("segment", "vip".into())]),
        [
            "id: expected a Person, written as a text, found 42",
            "segment: expected Vip or Standard, found \"vip\"",
        ]
    );
    assert_eq!(
        problems("client", vec![("id", "a".into()), ("segment", "Vip".into()), ("id", "b".into())]),
        ["id: given twice"]
    );
}

#[test]
fn a_type_can_contain_itself() {
    let program = program();
    let shelf = Schema::new(&program).table("shelf").unwrap();
    let tree = |size: i64, children: Vec<Raw>| {
        Raw::record([("size", size.into()), ("children", children.into())])
    };
    let row = shelf.row([("tree", tree(1, vec![tree(2, vec![])]))]).unwrap();
    assert_eq!(row.to_string(), "shelf({ size: 1, children: [{ size: 2, children: [] }] })");
    assert_eq!(
        problems("shelf", vec![("tree", tree(1, vec![tree(2, vec![]), tree(-3, vec![])]))]),
        ["tree.children[1].size: expected an integer from 0, found -3"]
    );
}

/// A customer may be called `Vip`, `nil` or `c"4`.
#[test]
fn a_symbol_is_never_a_constructor() {
    let program = program();
    for name in ["Vip", "nil", "cons", "", "c\"4", "a\nb", "é"] {
        let row = client(&program, name, "Vip");
        assert_eq!(row.values(), [Value::Symbol(name.into()), Value::Choice("Vip".into())]);
        let terms = row.terms();
        assert_ne!(terms[0], terms[1], "{name}");
        assert_ne!(terms[0], Term::Con(name.into(), vec![]), "{name}");
    }
}

#[test]
fn the_rules_run_on_these_values() {
    let program = program();
    let order = Schema::new(&program).table("order").unwrap();
    let bought = |by: &str, lines: Vec<Raw>| {
        order.row([("by", by.into()), ("lines", lines.into())]).unwrap()
    };
    let rows = [
        client(&program, "c42", "Vip"),
        client(&program, "Vip", "Standard"),
        bought("c42", vec![line(1, 7)]),
        bought("Vip", vec![line(2, 10), line(1, -3)]),
    ];
    let mut world: World =
        Schema::new(&program).tables().map(|t| (t.name().into(), vec![])).collect();
    for row in &rows {
        world.get_mut(row.input()).unwrap().push(row.terms());
    }
    let spent = Evaluator::new(&program).call(&world, "spent", &[None, None]).unwrap();
    let expected = vec![Value::Symbol("Vip".into()).term(), Term::Int(17)];
    assert_eq!(spent, [expected]);
}
