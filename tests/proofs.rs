//! True laws are proved, false laws are not. The second half matters as much as
//! the first.

use herbrand::diag::Diag;
use herbrand::verify::{Mode, Report, Status};

/// In these tests, a warning is a failure like any other.
fn check(source: &str) -> Result<Report, Vec<Diag>> {
    let report = herbrand::check(source, Mode::Normal)?;
    if report.warnings.is_empty() { Ok(report) } else { Err(report.warnings) }
}

/// The rules of `archive/kin/tests/faux.pl`, in Herbrand.
const COLOURS: &str = "
type Colour = Red | Blue
input a(x: Colour)
input b(x: Colour, y: Colour)
rule p(x: Colour, n: Int)
| one: a(x) -> p(x, 1)
| two: b(x, _) -> p(x, 2)
rule q(x: Colour)
| red: q(Red)
rule r(t: Int, n: Int)
| zero: t >= 50 -> r(t, 0)
| five: t <= 50 -> r(t, 5)
rule s(x: Colour, n: Int)
| only: not q(x) -> s(x, 1)
rule len(ls: [Colour]): Int
| empty: len([]) = 0
| next: len([_, ..l]) = len(l) + 1
";

/// The rules of `archive/kin/remise.pl`, in Herbrand.
const PRICING: &str = "
symbol Person
symbol OrderId
type Segment = Vip | Standard
type Line = { qty: Int, price: Int }
type Invoice = { total: Int, discount: Int, shipping: Int }
input client(id: Person, segment: Segment)
input order(id: OrderId, who: Person, lines: [Line])
rule discount(c: Person): Int?
| vip: client(c, Vip) -> discount(c) = 10
| std: client(c, Standard), not client(c, Vip) -> discount(c) = 0
rule total(ls: [Line]): Int
| empty: total([]) = 0
| next: total([l, ..rest]) = l.qty * l.price + total(rest)
rule shipping(t: Int): Int
| free: t >= 50 -> shipping(t) = 0
| paid: t < 50 -> shipping(t) = 5
rule invoice(o: OrderId, i: Invoice)
| only: order(o, c, ls), total(ls) = t, discount(c) = d, shipping(t) = s
  -> invoice(o, { total: t, discount: d, shipping: s })
";

fn proves(program: &str, law: &str) -> Report {
    match check(&format!("{program}{law}")) {
        Ok(report) => report,
        Err(diags) => panic!("{law}\nwas not proved: {:?}", diags[0].message),
    }
}

/// The law stays unproved. `why` is a part of the message.
fn refuses(program: &str, law: &str, why: &str) {
    match check(&format!("{program}{law}")) {
        Ok(_) => panic!("{law}\nwas proved"),
        Err(diags) => {
            assert_eq!(diags.len(), 1, "{law}\n{diags:#?}");
            assert!(diags[0].message.contains(why), "{law}\n{}", diags[0].message);
        }
    }
}

#[test]
fn the_m1_example_is_proved() {
    let report = check(include_str!("../examples/pricing.herbrand")).unwrap();
    assert_eq!(report.laws.len(), 3);
    assert!(report.laws.iter().all(|l| l.status == Status::Proved(Default::default())));
}

#[test]
fn laws_of_the_prototype() {
    for law in [
        "law discount_unique(c, x, y): discount(c) = x, discount(c) = y -> x = y",
        "law total_unique(l, x, y): total(l) = x, total(l) = y -> x = y",
        "law shipping_total(t): shipping(t) = shipping(t)",
        "law discount_total(c): client(c, Standard) -> discount(c) = discount(c)",
        "law discount_total_split(c): client(c, Standard) -> discount(c) = discount(c) by split(client(c, Vip))",
        "law not_vip(c): discount(c) = 0 -> not client(c, Vip)",
        "law concat_nil(a, l): total(a) = total(a), a ++ [] = l -> l = a by induction(a)",
        "law concat_nil_direct(a): total(a) = total(a) -> a ++ [] = a",
        "law concat_assoc(a, b, c): total(a) = total(a) -> (a ++ b) ++ c = a ++ (b ++ c)",
        "law same_total(o, l, m, c): order(o, c, l), order(o, c, m), l = m -> total(l) = total(m)",
        "law shipping_bounds(t, f): shipping(t) = f -> f >= 0",
        "law shipping_upper(t, f): shipping(t) = f -> f <= 5",
        "law still_total(l): total([{ qty: 2, price: 10 }, ..l]) = 20 + total(l)",
        "law total_positive(q, t): total([{ qty: q, price: 10 }]) = t, q >= 1 -> t >= 10",
        "law total_concat(a, b): total(a ++ b) = total(a) + total(b) by induction(a)",
        "law total_concat_auto(a, b): total(a ++ b) = total(a) + total(b)",
        "law invoice_vip(o, c, l, i): order(o, c, l), client(c, Vip), i = { total: total(l), discount: 10, shipping: shipping(total(l)) } -> invoice(o, i)",
    ] {
        proves(PRICING, law);
    }
}

#[test]
fn associativity_of_concatenation() {
    proves(PRICING, "law assoc(a, b, c): total((a ++ b) ++ c) = total(a ++ (b ++ c))");
    proves(
        PRICING,
        "law sum(a, b): total(a ++ b) = total(a) + total(b)\nlaw swap(a, b): total(a ++ b) = total(b ++ a)",
    );
}

#[test]
fn true_laws() {
    for law in [
        "law ok1(x): a(x) -> p(x, 1)",
        "law ok2(x, n): q(x), s(x, n) -> 1 = 2",
        "law ok3(x): a(x) -> not s(Red, 1)",
        "law ok4(t, m): r(t, m), t > 50 -> m = 0",
        "law ok5(l): len(l) >= 0 by induction(l)",
        "law ok5(l): len(l) >= 0\nlaw ok6(l): len(l) != -1",
        "law ok7(x): x != Red -> x = Blue",
        "law ok8(x): not q(x) -> s(x, 1)",
        "law sum(k, l): len(k ++ l) = len(k) + len(l)\nlaw ok9(k, l): len(k ++ l) = len(l ++ k)",
        "law ok10(x, y): a(x), not a(y) -> x != y",
        "law ok11(n, m): n != m, n <= m -> n + 1 <= m",
        "law ok5(l): len(l) >= 0\nlaw ok12(l): len(l) = 0 -> l = []",
    ] {
        proves(COLOURS, law);
    }
}

#[test]
fn false_laws_stay_unproved() {
    for law in [
        "law f1(x, m, n): p(x, m), p(x, n) -> m = n",
        "law f2(x): not q(x)",
        "law f3(t, m, n): r(t, m), r(t, n) -> m = n",
        "law f4(x, y): a(x) -> a(y)",
        "law f5(x, y): a(x), b(x, y) -> a(y)",
        "law f6(x, n): s(x, n)",
        "law f7(k, l, n): len(l) = n, len(k) = n -> l = k by induction(l)",
        "law f8(x): q(x) -> 1 = 2",
        "law f9(t, m): r(t, m) -> m = 0 by split(t >= 50)",
        "law f10(x, y): b(x, y) -> x = y",
        "law f12(x, n): p(x, n) -> p(x, 1)",
        "law f13(k, l, n): len(l) = n, len(k) = n -> 1 = 2 by induction(l)",
        "law f14(x): a(x) -> p(x, 2)",
        "law f15(t, m): r(t, m), t > 50 -> m = 5",
        "law f16(l): len(l) > 0 by induction(l)",
        "law f17(l): len(l) = len(l ++ l)",
        "law f18(x): x = Red",
        "law f19(n): n * n > n",
        "law f20(x): not a(x) -> 1 = 2",
        "law f21(k, l): len(k) >= 0 -> k ++ l = l ++ k by induction(k)",
    ] {
        refuses(COLOURS, law, "is false");
    }
    for law in [
        "law g1(c): client(c, Vip) -> discount(c) = 0",
        "law g2(c): discount(c) = 10",
        // The result must exist.
        "law g3(c): discount(c) = discount(c)",
        "law g4(c, d): discount(c) = discount(d)",
        "law g5(t): shipping(t) <= 4",
        "law g6(l): total(l) >= 0",
        "law g7(a, b): total(a ++ b) = total(a)",
        "law g8(c): not client(c, Vip) -> discount(c) = 0",
        // `!=` needs both results, so it is not the opposite of `=`.
        "law g9(c): discount(c) != 3",
    ] {
        refuses(PRICING, law, "is false");
    }
}

#[test]
fn true_but_out_of_reach_is_not_called_false() {
    refuses(COLOURS, "law square(n): n * n >= 0", "is not proved");
    refuses(COLOURS, "law parity(n): 2 * n != 1", "is not proved");
}

#[test]
fn hypotheses_are_used_and_needed() {
    let law = "law l(c, s, t): client(c, s), client(c, t) -> s = t";
    refuses(PRICING, law, "is false");
    let given = "given g(c, s, t): client(c, s), client(c, t) -> s = t\n";
    let report = proves(PRICING, &format!("{given}{law}"));
    assert_eq!(report.laws[0].status, Status::Proved(Default::default()));
}

#[test]
fn contradictory_hypotheses_are_refused() {
    let program = "fact f(x: Int)\n| f(1)\ngiven g(x): f(x) -> x = 2\nlaw l(x): x = 3";
    refuses("", program, "no small data satisfies");
    // Data can be required.
    let program = "type C = Red | Blue\ninput i(x: C)\nfact f(x: C)\n| f(Red)
given g(x): f(x) -> i(x)\nlaw l(x): f(x) -> i(x)";
    proves("", program);
}

#[test]
fn admitted_laws_are_contagious() {
    let report = proves(
        PRICING,
        "admit law square(n): n * n >= 0
law one(n): n * n >= 0 -> n * n > -1
law two(n): n * n > -5, shipping(n) = 5 -> n * n + 5 >= shipping(n) by split(n >= 50)
law three(n): shipping(n) >= 0",
    );
    let status = |i: usize| &report.laws[i].status;
    assert_eq!(*status(0), Status::Admitted);
    let on_square = Status::Proved(["square".to_string()].into());
    assert_eq!(*status(2), on_square);
    assert_eq!(*status(3), Status::Proved(Default::default()));

    let report = proves(
        PRICING,
        "admit law few(c, d): discount(c) = d -> d >= 0
law uses(c, d): discount(c) = d, d < 0 -> 1 = 2
law again(c): client(c, Vip) -> discount(c) >= 10",
    );
    assert!(matches!(report.laws[2].status, Status::Proved(_)));
}

#[test]
fn a_false_admitted_law_is_an_error() {
    refuses(PRICING, "admit law l(t): shipping(t) = 5", "the admitted law l is false: t = 5");
}

#[test]
fn a_law_can_use_an_earlier_one() {
    // Not provable directly: `mystery` says nothing about its values.
    let program = "input mystery(x: Int)
admit law small(x): mystery(x) -> x <= 3
law smaller(x): mystery(x) -> x <= 4";
    let e = check(program).err().expect("the admitted law is refuted by the data");
    assert!(e[0].message.contains("the admitted law small is false"));
    let program = "input mystery(x: Int)
given small(x): mystery(x) -> x <= 3
law smaller(x): mystery(x) -> x <= 4";
    proves("", program);
}

// --- Promises of the rules ---

fn first_error(program: &str) -> String {
    check(program).err().expect(program)[0].message.clone()
}

#[test]
fn missing_and_overlapping_cases() {
    let shipping = |free: &str, paid: &str| {
        format!(
            "rule shipping(t: Int): Int
| free: t {free} 50 -> shipping(t) = 0
| paid: t {paid} 50 -> shipping(t) = 5"
        )
    };
    check(&shipping(">=", "<")).unwrap();
    assert_eq!(
        first_error(&shipping(">", "<")),
        "`shipping` promises a result (: Int), but no case covers t = 50"
    );
    let e = first_error(&shipping(">=", "<="));
    assert!(e.starts_with("`shipping` gives two results, "), "{e}");
    assert!(e.ends_with(" for t = 50"), "{e}");
    check("rule f(x: Int): Int?\n| a: x > 3 -> f(x) = 1").unwrap();
}

#[test]
fn facts_keep_their_promise() {
    let kinds = "type Kind = Food | Book | Other\nfact vat(k: Kind): Int\n| vat(Food) = 5\n| vat(Book) = 5\n";
    check(&format!("{kinds}| vat(Other) = 20\nlaw l(k): vat(k) >= 5")).unwrap();
    assert!(first_error(kinds).ends_with("no case covers k = Other"));
    assert!(first_error(&format!("{kinds}| vat(Food) = 6")).contains("two results"));
}

#[test]
fn functions_on_lists_and_records() {
    check(
        "type Tree = { size: Int, children: [Tree] }
rule heads(ts: [Tree]): [Int]
| none: heads([]) = []
| some: heads([t, ..ts]) = [t.size, ..heads(ts)]
rule last(ls: [Int]): Int?
| one: last([x]) = x
| more: last([_, y, ..r]) = last([y, ..r])
rule zip(a: [Int], b: [Int]): [Int]
| left: zip([], _) = []
| right: zip([_, .._], []) = []
| both: zip([x, ..a], [y, ..b]) = [x * y, ..zip(a, b)]
law heads_concat(a, b): heads(a ++ b) = heads(a) ++ heads(b)
law not_empty(x, l): last(l) = x -> l != []",
    )
    .map_err(|d| d[0].message.clone())
    .unwrap();
}

// --- Normal and strict modes ---

/// The errors and the warnings, in both modes.
fn outcome(source: &str, mode: Mode) -> (usize, usize) {
    match herbrand::check(source, mode) {
        Ok(report) => (0, report.warnings.len()),
        Err(diags) => {
            let errors = diags.iter().filter(|d| d.is_error()).count();
            (errors, diags.len() - errors)
        }
    }
}

#[test]
fn what_is_not_proved_is_a_warning_or_an_error() {
    for unproved in [
        "law square(n): n * n >= 0",
        // True, but the search cannot tell: no result, then two results.
        "rule f(n: Int): Int\n| only: n * n >= 0 -> f(n) = 1",
        "rule f(n: Int): Int?\n| one: f(_) = 1\n| two: n * n < 0 -> f(n) = 2",
    ] {
        herbrand::analyse(unproved).expect(unproved);
        assert_eq!(outcome(unproved, Mode::Normal), (0, 1), "{unproved}");
        assert_eq!(outcome(unproved, Mode::Strict), (1, 0), "{unproved}");
    }
    for refuted in [
        "law l(n): n > 0",
        "admit law l(n): n > 0",
        "rule f(n: Int): Int\n| only: n > 0 -> f(n) = 1",
        "rule f(n: Int): Int?\n| one: f(_) = 1\n| two: n > 0 -> f(n) = 2",
    ] {
        // The program itself is well formed: only the proof fails.
        herbrand::analyse(refuted).expect(refuted);
        assert_eq!(outcome(refuted, Mode::Normal), (1, 0), "{refuted}");
        assert!(outcome(refuted, Mode::Strict).0 >= 1, "{refuted}");
    }
    let admitted = "admit law square(n): n * n >= 0";
    assert_eq!(outcome(admitted, Mode::Normal), (0, 0));
    assert_eq!(outcome(admitted, Mode::Strict), (1, 0));
    let proved = include_str!("../examples/pricing.herbrand");
    assert_eq!(outcome(proved, Mode::Strict), (0, 0));
}

/// An unproved statement must never serve as a silent assumption.
#[test]
fn nothing_relies_on_an_unproved_statement() {
    let report = herbrand::check(
        "rule f(n: Int): Int
| only: n * n >= 0 -> f(n) = 1
law square(n): n * n >= 0
law uses_law(n): n * n > -1
law uses_promise(n): f(n) = f(n)
law independent(n): f(n) = 1 -> n * n >= 0",
        Mode::Normal,
    )
    .unwrap();
    let status: Vec<&Status> = report.laws.iter().map(|l| &l.status).collect();
    let proved = Status::Proved(Default::default());
    assert_eq!(status, [&Status::Unproved, &Status::Unproved, &Status::Unproved, &proved]);
    let names: Vec<&str> = report.kernel.theorems().map(|(_, t)| t.name()).collect();
    assert_eq!(names, ["f, one result", "independent"]);
}
