//! Questions about data.

use std::collections::BTreeSet;

use herbrand::core::{Kind, Term};
use herbrand::data::{Raw, Row};
use herbrand::eval::{Evaluator, Gen, Random};
use herbrand::rules::{Invalid, Rules, World};

mod swipl;

const PROGRAM: &str = "symbol Person
type Segment = Vip | Standard
type Line = { qty: Nat, price: Int }
input client(id: Person, segment: Segment)
input order(by: Person, lines: [Line])
given one_segment(c, s, t): client(c, s), client(c, t) -> s = t
given sold(c, ls): order(c, ls) -> total(ls) >= 0
rule total(ls: [Line]): Int
| empty: total([]) = 0
| next: total([l, ..rest]) = l.qty * l.price + total(rest)
rule spent(p: Person, n: Int)
| only: order(p, ls), not client(p, Vip) -> spent(p, total(ls))";

fn client(rules: &Rules, id: &str, segment: &str) -> Row {
    let table = rules.schema().table("client").unwrap();
    table.row([("id", id.into()), ("segment", segment.into())]).unwrap()
}

fn order(rules: &Rules, by: &str, lines: &[(i64, i64)]) -> Row {
    let line = |(q, p): &(i64, i64)| Raw::record([("qty", (*q).into()), ("price", (*p).into())]);
    let lines: Vec<Raw> = lines.iter().map(line).collect();
    rules
        .schema()
        .table("order")
        .unwrap()
        .row([("by", by.into()), ("lines", lines.into())])
        .unwrap()
}

fn world<'a>(rules: &'a Rules, clients: &[Row], orders: &[Row]) -> Result<World<'a>, Vec<Invalid>> {
    rules.world([("client", clients), ("order", orders)])
}

#[test]
fn questions_are_answered_from_the_data() {
    if !swipl::available() {
        return;
    }
    let rules = Rules::new(PROGRAM).unwrap();
    let clients = [client(&rules, "c42", "Vip"), client(&rules, "Vip", "Standard")];
    let orders = [
        order(&rules, "c42", &[(1, 7)]),
        order(&rules, "Vip", &[(2, 10), (1, -3)]),
        order(&rules, "new", &[]),
    ];
    let world = world(&rules, &clients, &orders).unwrap();
    for (query, answer) in [
        ("client(c?, Vip)", "c? = c42\n"),
        ("client(c42, s?)", "s? = Vip\n"),
        ("client(\"c42\", s?)", "s? = Vip\n"),
        ("client(c42, Standard)", "no\n"),
        ("client(nobody, s?)", "no\n"),
        ("client(c?, s?), c? != c42", "c? = \"Vip\", s? = Standard\n"),
        ("client(\"Vip\", Standard)", "yes\n"),
        // The same name can be a symbol and a variable.
        ("client(c42, c42?)", "c42? = Vip\n"),
        ("spent(p?, n?)", "p? = \"Vip\", n? = 17\np? = new, n? = 0\n"),
        ("order(c42, ls?)", "ls? = [{ qty: 1, price: 7 }]\n"),
        (
            "order(p?, ls?), total(ls?) > 10, not client(p?, Vip)",
            "p? = \"Vip\", ls? = [{ qty: 2, price: 10 }, { qty: 1, price: -3 }]\n",
        ),
        ("total([]) = t?", "t? = 0\n"),
    ] {
        assert_eq!(swipl::run(&world.query(query, 10).unwrap()), answer, "{query}");
    }
}

/// The names come from outside: they can contain anything, and an answer can be used in
/// the next question.
#[test]
fn a_symbol_can_be_any_text() {
    if !swipl::available() {
        return;
    }
    let rules = Rules::new(PROGRAM).unwrap();
    let names = [
        "",
        " ",
        "'",
        "\"",
        "\\",
        "\\n",
        "a\nb",
        "\t\r\0",
        "é",
        "日本",
        "🙂",
        "e\u{301}",
        "\u{200b}",
        "-- no",
        "nil",
        "not",
        "c42",
        "c_4",
        "c-4",
        "4c",
        "_c",
        "cÉ",
        "[]",
        "vip",
        "Vip",
        "'), halt, ('",
        "%",
        "/*",
        "\u{7f}",
        "a.\nb :- c.",
    ];
    let clients = names.map(|n| client(&rules, n, "Vip"));
    let world = world(&rules, &clients, &[]).unwrap();
    let all = swipl::run(&world.query("client(c?, Vip)", 100).unwrap());
    let shown: BTreeSet<&str> = all.lines().map(|l| l.strip_prefix("c? = ").unwrap()).collect();
    assert_eq!(shown.len(), names.len(), "{all}");
    // All at once: each answer, used as a question, gives one yes.
    let again: Vec<String> = shown.iter().map(|s| format!("client({s}, Vip)")).collect();
    assert_eq!(swipl::run(&world.query(&again.join(", "), 10).unwrap()), "yes\n");
    for name in names {
        // Without quotes when it reads as a name.
        let bare = ["nil", "vip", "c42", "c_4"].contains(&name);
        let want = if bare { name.to_string() } else { format!("{name:?}") };
        assert!(shown.contains(want.as_str()), "{want}");
    }
}

/// Without this, ten customers with the same segment would hide the others.
#[test]
fn an_answer_is_given_once() {
    if !swipl::available() {
        return;
    }
    let rules = Rules::new(PROGRAM).unwrap();
    let mut clients: Vec<Row> =
        (0..50).map(|i| client(&rules, &format!("a{i}"), "Standard")).collect();
    clients.push(client(&rules, "z", "Vip"));
    let world = world(&rules, &clients, &[]).unwrap();
    assert_eq!(swipl::run(&world.query("client(_, s?)", 10).unwrap()), "s? = Standard\ns? = Vip\n");
}

#[test]
fn wrong_data_is_refused() {
    let rules = Rules::new(PROGRAM).unwrap();
    let refused = |r: Result<World, Vec<Invalid>>| -> Vec<String> {
        r.err().unwrap().iter().map(|p| p.to_string()).collect()
    };
    let (vip, standard) = (client(&rules, "a", "Vip"), client(&rules, "a", "Standard"));
    let nothing: [(&str, &[Row]); 1] = [("clients", &[])];
    assert_eq!(
        refused(rules.world(nothing)),
        [
            "`clients` is not an `input` of the program",
            "there is no data for `client`",
            "there is no data for `order`",
        ]
    );
    assert_eq!(
        refused(world(&rules, &[vip.clone(), standard], &[order(&rules, "b", &[(1, -5)])])),
        [
            r#"`one_segment` is broken by the data: c = a, s = Standard, t = Vip"#,
            r#"`sold` is broken by the data: c = b, ls = [{ qty: 1, price: -5 }]"#,
        ]
    );
    let big =
        order(&rules, "b", &[(i64::MAX, i64::MAX), (i64::MAX, i64::MAX), (i64::MAX, i64::MAX)]);
    assert_eq!(
        refused(world(&rules, &[], &[big])),
        ["`sold` cannot be checked: a number is too large"]
    );
    assert_eq!(
        refused(world(&rules, &[], std::slice::from_ref(&vip))),
        [r#"`order` cannot contain client(a, Vip)"#]
    );
    // The program changed: `Vip` is now a name, or does not exist.
    for segment in ["symbol Segment", "type Segment = Gold | Standard"] {
        let source =
            format!("symbol Person\n{segment}\ninput client(id: Person, segment: Segment)");
        let other = Rules::new(&source).unwrap();
        assert_eq!(
            refused(other.world([("client", [&vip])])),
            [r#"`client` cannot contain client(a, Vip)"#]
        );
    }
}

#[test]
fn a_question_must_make_sense() {
    let rules = Rules::new(PROGRAM).unwrap();
    let world = world(&rules, &[], &[]).unwrap();
    let error = |query: &str| {
        let d = world.query(query, 10).unwrap_err().remove(0);
        (d.message, d.help.unwrap_or_default())
    };
    let (message, help) = error("client(c?, \"Vip\")");
    assert!(message.ends_with("of type Segment, found the symbol `Vip`"), "{message}");
    assert_eq!(help, "write `Vip` without quotes");
    // A forgotten `?`.
    for (query, message, name) in [
        ("client(c?, s)", "expected a value of type Segment, found the symbol `s`", "s"),
        ("total(ls) = 1", "expected a value of type [Line], found the symbol `ls`", "ls"),
        ("total([]) = t", "expected a value of type Int, found the symbol `t`", "t"),
        ("x = y", "the type of the symbol `x` cannot be determined", "x"),
        ("l.qty = 3", "the symbol `l` has no field", "l"),
    ] {
        let (found, help) = error(query);
        assert!(found.ends_with(message), "{query}: {found}");
        assert_eq!(help, format!("write `{name}?` for a variable"));
    }
    assert!(error("client(c42?, Vip), client(\"c42, Vip)").0.contains("no closing"));
    assert!(error("client(\"\\q\", s?)").0.contains("must be followed by"));
    for code in ["\\u", "\\u{", "\\u{}", "\\u{+41}", "\\u{d800}", "\\u{110000}", "\\u{41"] {
        assert!(error(&format!("client(\"{code}\", s?)")).0.contains("character code"), "{code}");
    }
    // Without data, `no` would be misleading, even through a rule.
    for query in ["client(c?, Vip)", "not client(a, Vip)", "spent(p?, n?)"] {
        let d = rules.query(query, 10).unwrap_err().remove(0);
        assert!(d.message.starts_with("this question needs the rows of"), "{query}: {}", d.message);
    }
    assert!(rules.query("total([]) = t?", 10).is_ok());
}

/// Random data: the same verdict, and the same answers, as the reference evaluator.
#[test]
fn prolog_and_the_evaluator_agree_on_random_data() {
    let rules = Rules::new(PROGRAM).unwrap();
    let core = rules.core();
    let evaluator = Evaluator::new(core);
    let inputs: BTreeSet<String> =
        core.preds.iter().filter(|(_, p)| p.kind == Kind::Input).map(|(n, _)| n.clone()).collect();
    let numbers = [-3, -1, 0, 1, 2, 7];
    let mut random = Random(4242);
    let (mut accepted, mut refused) = (0, 0);
    let run = swipl::available();
    for _ in 0..400 {
        let mut generate = Gen { program: core, numbers: &numbers, random: &mut random, size: 2 };
        let terms = generate.world(&inputs, 3);
        let name = |t: &Term| match t {
            Term::Con(c, _) => c.trim_matches('"').to_string(),
            _ => unreachable!(),
        };
        let clients: Vec<Row> =
            terms["client"].iter().map(|t| client(&rules, &name(&t[0]), &name(&t[1]))).collect();
        let orders: Vec<Row> =
            (terms["order"].iter()).map(|t| order(&rules, &name(&t[0]), &lines(&t[1]))).collect();
        let data = [("client", &clients), ("order", &orders)]
            .map(|(n, rows)| (n.to_string(), rows.iter().map(Row::terms).collect()))
            .into();
        let world = world(&rules, &clients, &orders);
        assert_eq!(world.is_ok(), evaluator.is_world(&data).unwrap());
        let Ok(world) = world else {
            refused += 1;
            continue;
        };
        accepted += 1;
        if !run || accepted > 15 {
            continue;
        }
        let show = |t: &Term| core.show(t, &|_| unreachable!());
        let mut want: Vec<String> = evaluator
            .call(&data, "spent", &[None, None])
            .unwrap()
            .iter()
            .map(|t| format!("p? = {}, n? = {}", show(&t[0]), show(&t[1])))
            .collect();
        want.sort();
        if want.is_empty() {
            want.push("no".into());
        }
        let got = swipl::run(&world.query("spent(p?, n?)", 100).unwrap());
        let mut got: Vec<&str> = got.lines().collect();
        got.sort();
        assert_eq!(got, want);
    }
    assert!(accepted > 30 && refused > 30, "{accepted} accepted, {refused} refused");
}

fn lines(t: &Term) -> Vec<(i64, i64)> {
    let Term::Con(_, args) = t else { unreachable!() };
    let [Term::Con(_, line), rest] = args.as_slice() else { return vec![] };
    let [Term::Int(q), Term::Int(p)] = line.as_slice() else { unreachable!() };
    [vec![((*q) as i64, (*p) as i64)], lines(rest)].concat()
}

/// A law without a proof does not change the answers: it is a warning, and an error in
/// strict mode.
#[test]
fn strict_mode_answers_only_when_every_law_is_proved() {
    if !swipl::available() {
        return;
    }
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/book/examples/unproved.herbrand");
    let ask = |options: &[&str]| {
        let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_herbrand"));
        let out =
            command.args(["query", file, "shipping(60) = s?"]).args(options).output().unwrap();
        let text = |bytes| String::from_utf8(bytes).unwrap();
        (out.status.success(), text(out.stdout), text(out.stderr))
    };
    let (ok, answer, message) = ask(&[]);
    assert!(ok && answer == "s? = 0\n" && message.starts_with("warning: the law small"));
    let (ok, answer, message) = ask(&["--strict"]);
    assert!(!ok && answer.is_empty() && message.starts_with("error: the law small"));
}
