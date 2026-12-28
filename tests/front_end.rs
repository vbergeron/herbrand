//! Every rejected example stays here as a test.

use herbrand::ast::Program;
use herbrand::diag::Diag;
use herbrand::{parser, types};

fn check(source: &str) -> Result<Program, Vec<Diag>> {
    let program = parser::parse(source)?;
    types::check(&program)?;
    Ok(program)
}

const PRELUDE: &str = "symbol Person
type Segment = Vip | Standard
type Line = { qty: Int, price: Int }
input client(id: Person, segment: Segment)
rule shipping(t: Int): Int
| free: t >= 50 -> shipping(t) = 0
| paid: t < 50 -> shipping(t) = 5
rule total(ls: [Line]): Int
| empty: total([]) = 0
| next: total([l, ..rest]) = l.qty * l.price + total(rest)
";

fn accepts(code: &str) {
    if let Err(diags) = check(&format!("{PRELUDE}{code}")) {
        panic!("{code}\nwas rejected: {diags:#?}");
    }
}

/// `code` gives exactly one error, on the given line of `code`.
fn rejects(code: &str, line: usize, message: &str) {
    let diags = check(&format!("{PRELUDE}{code}")).expect_err(code);
    assert_eq!(diags.len(), 1, "{code}\n{diags:#?}");
    assert!(diags[0].message.contains(message), "{code}\n{diags:#?}");
    assert_eq!(diags[0].span.line, PRELUDE.lines().count() + line, "{code}\n{diags:#?}");
}

#[test]
fn the_m1_example_is_accepted() {
    check(include_str!("../examples/pricing.herbrand")).unwrap();
}

#[test]
fn accepted_programs() {
    accepts("");
    accepts("fact vat(s: Segment): Int\n| vat(Vip) = -5\n| vat(Standard) = 20");
    accepts("fact basket(ls: [Line])\n| basket([{ price: 1, qty: 2 }])");
    accepts("rule known(c: Person)\n| any: client(c, _) -> known(c)");
    accepts("law l(q): total([{ qty: q, price: 10 }]) = 10 * q");
    accepts("law l(t): shipping(t) >= 0 by split(t < 50)");
    accepts("law l(a, x): a = x, total([a]) = 3 -> x.qty != 0");
    accepts("law l(a, q): a = { qty: q, price: 1 } -> a.qty = q");
    accepts("admit law l(t): shipping(t) <= 5");
    accepts("type Tree = { size: Int, children: [Tree] }");
}

#[test]
fn operators_bind_as_usual() {
    let a = check("law l(x, y): x + y * 2 - 1 = 0").unwrap();
    let b = check("law l(x, y): ((x + (y * 2)) - 1) = 0").unwrap();
    let show = |p| {
        // Positions differ, the shape must not.
        let s = format!("{p:?}");
        let mut out = String::new();
        let mut rest = s.as_str();
        while let Some(i) = rest.find("Span {") {
            out.push_str(&rest[..i]);
            rest = &rest[i + rest[i..].find('}').unwrap() + 1..];
        }
        out + rest
    };
    assert_eq!(show(a), show(b));
}

#[test]
fn syntax_errors() {
    rejects("type Order", 1, "has no definition");
    rejects("symbol Order = A | B", 1, "cannot have a definition");
    rejects("type Money = Money(Int)", 1, "cannot take arguments");
    rejects("law l(t): t = Money(1)", 1, "cannot take arguments");
    rejects("input price(c: Person): Int", 1, "cannot promise a result");
    rejects("rule f(x: Int): Int\n| f(x) = x", 2, "`:` after the case name");
    rejects("law l(t): 0 < t < 5", 1, "cannot be chained");
    rejects("law l(t): not t = 5", 1, "cannot be applied to a comparison");
    rejects("law l(t): t = 1, t = 2", 1, "expected `->`");
    rejects("law l(t): t = 1 -> t = 1, t = 2", 1, "expected the end of the clause");
    rejects("law l(t): t = 1 by magic", 1, "expected `auto`");
    rejects("admit law l(t): t = 1 by auto", 1, "has no proof");
    rejects("given g(t): t = 1 by auto", 1, "has no proof");
    rejects("law l(t): t = -t", 1, "an integer after `-`");
    rejects("law l(t): [..t] = t", 1, "no element before");
    rejects("law l(t): t = 99999999999999999999", 1, "not a valid integer");
    rejects("law l(t): t = _x", 1, "not a valid name");
    rejects("law l(t): t % 2 = 0", 1, "unexpected character");
    rejects("hello", 1, "expected a declaration");
    rejects("rule Shipping(t: Int)", 1, "expected a name");
    rejects("law l(t): t =", 1, "the end of the file");
}

#[test]
fn deep_expressions_are_rejected_without_crashing() {
    let deep = 100_000;
    rejects(&format!("law l(t): t = {}1", "(".repeat(deep)), 1, "too deeply nested");
    rejects(&format!("law l(t): t = 1{}", " + 1".repeat(deep)), 1, "too deeply nested");
    rejects(&format!("law l(t): t{} = 1", ".a".repeat(deep)), 1, "too deeply nested");
    rejects(&format!("input i(t: {}Int)", "[".repeat(deep)), 1, "too deeply nested");
}

#[test]
fn name_errors() {
    rejects("symbol Person", 1, "already declared");
    rejects("type Other = Vip", 1, "already declared");
    rejects("symbol Int", 1, "built-in");
    rejects("input shipping(t: Int)", 1, "already declared");
    rejects("input i(a: Int, a: Int)", 1, "already declared");
    rejects("rule f(x: Int)\n| a: f(1)\n| a: f(2)", 3, "already declared");
    rejects("law l(t): shipping(t) = 5\nlaw l(t): shipping(t) = 5", 2, "already declared");
    rejects("input i(a: Order)", 1, "type `Order` is not declared");
    rejects("type Loop = { next: Loop }", 1, "can be built");
    rejects("law l(t): t = Gold", 1, "`Gold` is not declared");
    rejects("law l(t): price(t) = 3", 1, "`price` is not declared");
    rejects("law l(t): shipping(t) = u", 1, "`u` is not declared");
    rejects("law l(t, u): shipping(t) = 5", 1, "never used");
    rejects("law l(t): shipping(t) = 5 by induction(u)", 1, "`u` is not declared");
    rejects("rule f(x: Int)\n| a: client(c, Vip), x = 1 -> f(x)", 2, "used only once");
}

#[test]
fn type_errors() {
    rejects(
        "law l(c): client(c, 3) -> shipping(1) = 5",
        1,
        "expected a value of type Segment, found Int",
    );
    rejects(
        "law l(c): client(c, Vip) -> shipping(c) = 5",
        1,
        "expected a value of type Int, found Person",
    );
    rejects("law l(t): shipping(t) = Vip", 1, "cannot equal");
    rejects("law l(t): Vip < t -> t = 1", 1, "expected a value of type Int, found Segment");
    rejects("law l(t): shipping(t, t) = 1", 1, "takes 1 argument, found 2");
    rejects("law l(a): a = [a]", 1, "cannot equal");
    rejects("law l(a): a = [1, Vip]", 1, "expected a value of type Int, found Segment");
    rejects("law l(a): a = a", 1, "type of `a` cannot be determined");
    rejects("law l(a): a.qty = 1", 1, "cannot tell which record");
    rejects("law l(a): total([a]) = a.size", 1, "no field `size`");
    rejects("law l(a): total([{ qty: a }]) = 1", 1, "`price` of Line is missing");
    rejects("law l(a): a = { size: 1 }", 1, "do not identify");
    rejects("law l(c): client(c, { qty: 1, price: 1 }) -> 1 = 1", 1, "found a record");
}

#[test]
fn relations_and_results_are_not_interchangeable() {
    rejects("law l(t): shipping(t)", 1, "it is not a condition");
    rejects("law l(c): client(c, Vip) = 3", 1, "it has no result");
    rejects("rule f(x: Int): Int\n| a: f(x)", 2, "does not define `f`");
    rejects("rule f(x: Int)\n| a: f(x) = x", 2, "does not define `f`");
    rejects("rule f(x: Int)\n| a: shipping(x) = x", 2, "does not define `f`");
    rejects("rule f(x: Int)\n| a: x = 1 -> not f(x)", 2, "does not define `f`");
}

#[test]
fn ambiguous_wildcards() {
    rejects(
        "rule f(c: Person)\n| a: client(c, Vip), not client(c, _) -> f(c)",
        2,
        "ambiguous under `not`",
    );
    rejects("law l(c): client(c, Vip) -> client(c, _)", 1, "ambiguous in the conclusion");
    rejects("rule f(x: Int): Int\n| a: f(1) = _", 2, "the result cannot be `_`");
}

#[test]
fn facts_hold_plain_values() {
    rejects("fact f(x: Int): Int\n| f(1) = 1 + 1", 2, "only plain values");
    rejects("fact f(x: Int): Int\n| f(x) = 1", 2, "only plain values");
    rejects("fact f(x: Int): Int\n| x > 1 -> f(1) = 1", 2, "expected `|`");
}

#[test]
fn independent_errors_are_all_reported() {
    let diags = check("type A\nrule f(x: Int)\n| a f(x)\nlaw l(t): t =\nsymbol b").unwrap_err();
    let lines: Vec<_> = diags.iter().map(|d| d.span.line).collect();
    assert_eq!(lines, [1, 3, 5, 5]);
}

#[test]
fn messages_show_the_place_and_the_source() {
    let source = "rule f(x: Int): Int\n| big: x > Vip -> f(x) = 1\ntype S = Vip";
    let text = check(source).unwrap_err()[0].render("a.herbrand", source);
    assert_eq!(
        text,
        "error: rule f, case big: expected a value of type Int, found S
 --> a.herbrand:2:12
  |
2 | | big: x > Vip -> f(x) = 1
  |            ^^^
"
    );
}
