//! What a report says: dependencies, warnings and modes. The laws themselves are
//! in `tests/cases`.

use herbrand::diag::Diag;
use herbrand::verify::{Mode, Report, Status};

/// In these tests, a warning is a failure like any other.
fn check(source: &str) -> Result<Report, Vec<Diag>> {
    let report = herbrand::check(source, Mode::Normal)?;
    if report.warnings.is_empty() { Ok(report) } else { Err(report.warnings) }
}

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

#[test]
fn the_m1_example_is_proved() {
    let report = check(include_str!("../examples/pricing.herbrand")).unwrap();
    assert_eq!(report.laws.len(), 3);
    assert!(report.laws.iter().all(|l| l.status == Status::Proved(Default::default())));
}

#[test]
fn a_negation_outside_of_the_type_says_what_is_missing() {
    let report = herbrand::check(
        "rule even(n: Nat)
| zero: even(0)
| next: even(n) -> even(n + 2)
rule wide(x: Int): Int
| only: wide(x) = x
law odd(x): wide(x) = -1, x = -1 -> not even(x) proof auto",
        Mode::Normal,
    );
    let warnings = format!("{:?}", report.unwrap().warnings);
    assert!(warnings.contains("0 - 1 >= 0"), "{warnings}");
}

#[test]
fn admitted_laws_are_contagious() {
    let report = proves(
        PRICING,
        "admit law square(n): n * n >= 0
law one(n): n * n >= 0 -> n * n > -1 proof auto
law two(n): n * n > -5, shipping(n) = 5 -> n * n + 5 >= shipping(n)
proof
  split n >= 50
  | yes: auto
  | no: auto
law three(n): shipping(n) >= 0 proof auto",
    );
    let status = |i: usize| &report.laws[i].status;
    assert_eq!(*status(0), Status::Admitted);
    let on_square = Status::Proved(["square".to_string()].into());
    assert_eq!(*status(2), on_square);
    assert_eq!(*status(3), Status::Proved(Default::default()));

    let report = proves(
        PRICING,
        "admit law few(c, d): discount(c) = d -> d >= 0
law uses(c, d): discount(c) = d, d < 0 -> 1 = 2 proof auto
law again(c): client(c, Vip) -> discount(c) >= 10 proof auto",
    );
    assert!(matches!(report.laws[2].status, Status::Proved(_)));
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
        "law square(n): n * n >= 0 proof auto",
        "law square(n): n * n >= 0 proof ?",
        // Without a proof, a law is not proved, even when it is obvious.
        "law l(n): n + 0 = n",
        // True, but the search cannot tell: no result, then two results.
        "rule f(n: Int): Int\n| only: n * n >= 0 -> f(n) = 1",
        "rule f(n: Int): Int?\n| one: f(_) = 1\n| two: n * n < 0 -> f(n) = 2",
    ] {
        herbrand::analyse(unproved).expect(unproved);
        assert_eq!(outcome(unproved, Mode::Normal), (0, 1), "{unproved}");
        assert_eq!(outcome(unproved, Mode::Strict), (1, 0), "{unproved}");
    }
    // False ones are not proved either. Nothing more is said about them.
    for refuted in [
        "law l(n): n > 0",
        "law l(n): n > 0 proof auto",
        "rule f(n: Int): Int\n| only: n > 0 -> f(n) = 1",
        "rule f(n: Int): Int?\n| one: f(_) = 1\n| two: n > 0 -> f(n) = 2",
    ] {
        // The program itself is well formed: only the proof fails.
        herbrand::analyse(refuted).expect(refuted);
        assert_eq!(outcome(refuted, Mode::Normal), (0, 1), "{refuted}");
        assert_eq!(outcome(refuted, Mode::Strict), (1, 0), "{refuted}");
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
law square(n): n * n >= 0 proof auto
law uses_law(n): n * n > -1 proof auto
law uses_promise(n): f(n) = f(n) proof auto
law independent(n): f(n) = 1 -> n * n >= 0 proof auto",
        Mode::Normal,
    )
    .unwrap();
    let status: Vec<&Status> = report.laws.iter().map(|l| &l.status).collect();
    let proved = Status::Proved(Default::default());
    assert_eq!(status, [&Status::Unproved, &Status::Unproved, &Status::Unproved, &proved]);
    let names: Vec<&str> = report.kernel.theorems().map(|(_, t)| t.name()).collect();
    assert_eq!(names, ["f is unique", "independent"]);
}

/// A false law must not prove the next one.
#[test]
fn a_false_law_proves_nothing() {
    let source = "rule f(n: Int): Int
| only: f(n) = n
law l(n): f(n) > 0
law next(n): f(n) >= 1 proof auto";
    let report = herbrand::check(source, Mode::Normal).unwrap();
    assert!(report.laws.iter().all(|l| l.status == Status::Unproved));
    // An admitted one does, and it is said.
    let report = herbrand::check(&source.replace("law l", "admit law l"), Mode::Normal).unwrap();
    assert_eq!(report.laws[1].status, Status::Proved(["l".to_string()].into()));
}

#[test]
fn the_environment_contains_what_a_proof_can_use() {
    let source = "input i(x: Int)
input j(x: Int)
given small(x): i(x) -> x <= 3
given other(x): j(x) -> x <= 3
rule f(x: Int): Int
| only: f(x) = x
law first(x): f(x) = x
proof auto
law later(x): f(x) = x
proof auto";
    let found = herbrand::source::environment(source, "i(x)\nf(x) = 2", &|l| l == "first");
    let expected = [
        "input i(x: Int)",
        "given small(x): i(x) -> x <= 3",
        "rule f(x: Int): Int\n| only: f(x) = x",
        "law first(x): f(x) = x",
    ];
    assert_eq!(found, expected);
}

#[test]
fn a_missing_proof_shows_where_it_stops() {
    let source = "input i(x: Int)\nlaw l(x): i(x) -> x * x >= 0 proof auto";
    let report = herbrand::check(source, Mode::Normal).unwrap();
    let detail = report.warnings[0].detail.as_deref().unwrap();
    assert_eq!(detail, "facts\n  i(x)\ngoal\n  x * x >= 0");
}

/// An admitted promise is like any admitted law: what uses it depends on it.
#[test]
fn a_promise_can_be_admitted() {
    let source = "rule f(n: Nat): Nat?
| one: f(_) = 1
| two: n * n < 0 -> f(n) = 2
admit law f is unique
law same(n, a, b): f(n) = a, f(n) = b -> a = b
proof
  exact
";
    let report = check(source).unwrap();
    let status: Vec<&Status> = report.laws.iter().map(|l| &l.status).collect();
    assert_eq!(status, [&Status::Admitted, &Status::Proved(["f is unique".to_string()].into())]);
    assert!(herbrand::check(source, Mode::Strict).is_err());
}
