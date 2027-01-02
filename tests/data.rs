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
    assert_eq!(a.to_string(), "order(c42, [{ qty: 2, price: 10 }])");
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
        assert_eq!(row.values(), [Value::Symbol(name.into()), Value::Choice("Vip".into(), None)]);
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
    let of = |name: &str| rows.iter().filter(|r| r.input() == name).map(Row::terms).collect();
    let world: World =
        Schema::new(&program).tables().map(|t| (t.name().into(), of(t.name()))).collect();
    let spent = Evaluator::new(&program).call(&world, "spent", &[None, None]).unwrap();
    let expected = vec![Value::Symbol("Vip".into()).term(), Term::Int(17)];
    assert_eq!(spent, [expected]);
}

/// Two different rows never have the same bytes, and the bytes of a row never change.
#[test]
fn the_bytes_of_a_row_name_it() {
    let source = "symbol P\ntype S = Vip | Std\ntype L = { a: Int, b: P }
input t(p: P, q: P, s: S, l: [L])\ninput u(p: P, q: P, s: S, l: [L])";
    let program = analyse(source).unwrap();
    let names = ["", "a", "b", "ab", "Vip", "s", "é", "a\0"];
    let mut found = std::collections::BTreeMap::new();
    let mut count = 0;
    for table in Schema::new(&program).tables() {
        for (p, q) in names.iter().flat_map(|p| names.iter().map(move |q| (*p, *q))) {
            for s in ["Vip", "Std"] {
                for lines in [&[][..], &[(1, "a")], &[(-1, "a")], &[(1, "a"), (1, "")]] {
                    let line = |(a, b): &(i64, &str)| {
                        Raw::Record(vec![("a".into(), (*a).into()), ("b".into(), (*b).into())])
                    };
                    let l = Raw::List(lines.iter().map(line).collect());
                    let row = table
                        .row([("p", p.into()), ("q", q.into()), ("s", s.into()), ("l", l)])
                        .unwrap();
                    if let Some(other) =
                        found.insert((table.name().to_string(), row.bytes()), row.clone())
                    {
                        panic!("{other} and {row}");
                    }
                    assert_eq!(Row::read(table.name(), &row.bytes()), Some(row));
                    count += 1;
                }
            }
        }
    }
    assert_eq!(count, 2 * 64 * 2 * 4);
    let row = client(&analyse(PROGRAM).unwrap(), "c42", "Vip");
    assert_eq!(row.bytes(), b"s\x03c42c\x03Vip");
}

/// Written again here, from the description of the format.
fn encode(v: &Value) -> Vec<u8> {
    let number = |mut n: u128| {
        let mut out = vec![];
        loop {
            out.push((n % 128) as u8 + if n >= 128 { 128 } else { 0 });
            n /= 128;
            if n == 0 {
                return out;
            }
        }
    };
    let text = |s: &str| [number(s.len() as u128), s.into()].concat();
    match v {
        Value::Int(n) if *n >= 0 => [vec![b'i'], number(*n as u128 * 2)].concat(),
        Value::Int(n) => [vec![b'i'], number((-(n + 1)) as u128 * 2 + 1)].concat(),
        Value::Symbol(s) => [vec![b's'], text(s)].concat(),
        Value::Choice(s, None) => [vec![b'c'], text(s)].concat(),
        Value::Choice(s, Some(v)) => [vec![b'v'], text(s), encode(v)].concat(),
        Value::Record(name, fields) => {
            let fields = fields.iter().flat_map(|(n, v)| [text(n), encode(v)].concat()).collect();
            [vec![b'r'], text(name), number(1), fields].concat()
        }
        Value::List(items) => {
            let count = number(items.len() as u128);
            [vec![b'l'], count, items.iter().flat_map(encode).collect()].concat()
        }
    }
}

/// Bytes that are read are those that would be written: a row has only one form.
#[test]
fn only_the_bytes_of_a_row_can_be_read() {
    let numbers = [0, -1, 1, 63, 64, -64, -65, i128::MAX, i128::MIN].map(Value::Int);
    let field = |n: &str, v| (n.to_string(), v);
    let record = Value::Record("L".into(), vec![field("a", numbers[4].clone())]);
    let row =
        |values: &[Value]| Row::read("t", &values.iter().flat_map(encode).collect::<Vec<_>>());
    let all =
        [&numbers[..], &[record, Value::List(numbers.to_vec()), Value::List(vec![])]].concat();
    assert_eq!(row(&all).unwrap().values(), all);

    let mut random = herbrand::eval::Random(5);
    let good = row(&all).unwrap().bytes();
    let (mut read, mut refused) = (0, 0);
    for _ in 0..200_000 {
        let mut bytes = good.clone();
        for _ in 0..1 + random.below(3) {
            let at = random.below(bytes.len());
            match random.below(3) {
                0 => bytes[at] = random.below(256) as u8,
                1 => bytes.truncate(at + 1),
                _ => bytes.insert(at, random.below(256) as u8),
            }
        }
        match Row::read("t", &bytes) {
            Some(row) => {
                assert_eq!(row.bytes(), bytes);
                read += 1;
            }
            None => refused += 1,
        }
    }
    assert!(read > 1_000 && refused > 1_000, "{read} {refused}");
    let refused: [&[u8]; 6] =
        [b"i\x80\0", b"i\xff", b"s\x01", b"s\x01\xff", b"x", b"l\xff\xff\xff\xff\x0f"];
    refused.iter().for_each(|b| assert_eq!(Row::read("t", b), None, "{b:?}"));
    assert_eq!(Row::read("t", &b"l\x01".repeat(1_000_000)), None, "too deep");
}

#[test]
fn the_conditions_of_a_record_are_checked() {
    let source = "type Sale = { price: Nat, rebate: Nat, valid: rebate <= price }
input sold(day: Int, sales: [Sale])";
    let program = analyse(source).unwrap();
    let sold = Schema::new(&program).table("sold").unwrap();
    let row = |price: i64, rebate: i64| {
        let sale = Raw::record([("price", price.into()), ("rebate", rebate.into())]);
        sold.row([("day", 1.into()), ("sales", vec![sale].into())])
    };
    assert!(row(5, 5).is_ok());
    let problems: Vec<String> = row(1, 5).unwrap_err().iter().map(|p| p.to_string()).collect();
    assert_eq!(problems, ["sales[0]: the condition `valid` is false: rebate <= price"]);
    let more =
        analyse(&format!("{source}\nfact f(n: Int): Sale | f(0) = {{ price: 1, rebate: 5 }}"));
    assert!(more.unwrap_err()[0].message.contains("this breaks the condition `Sale.valid`"));
}

#[test]
fn a_constructor_can_have_a_value() {
    let source = "type Percent = { n: Nat, valid: n <= 100 }
type Promo = Rate(Percent) | Amount(Nat) | None
input offer(day: Int, promo: Promo)";
    let program = analyse(source).unwrap();
    let offer = Schema::new(&program).table("offer").unwrap();
    let row = |promo: Raw| offer.row([("day", 1.into()), ("promo", promo)]);
    let rate = |n: i64| Raw::record([("Rate", Raw::record([("n", n.into())]))]);
    let amount = |n: i64| Raw::record([("Amount", n.into())]);
    let rows = [row(rate(10)), row(amount(5)), row("None".into())].map(Result::unwrap);
    let shown = rows.iter().map(|r| r.to_string()).collect::<Vec<_>>();
    assert_eq!(shown, ["offer(1, Rate({ n: 10 }))", "offer(1, Amount(5))", "offer(1, None)"]);
    for r in &rows {
        assert_eq!(Row::read(r.input(), &r.bytes()).as_ref(), Some(r));
    }
    let wrong = |promo: Raw| row(promo).unwrap_err()[0].to_string();
    assert_eq!(wrong(rate(101)), "promo.Rate: the condition `valid` is false: n <= 100");
    assert_eq!(wrong(amount(-1)), "promo.Amount: expected an integer from 0, found -1");
    let expected = "promo: expected { Rate: Percent } or { Amount: Nat } or None, found";
    assert_eq!(wrong("Rate".into()), format!("{expected} \"Rate\""));
    assert_eq!(wrong(Raw::record([("None", 1.into())])), format!("{expected} a record"));
}
