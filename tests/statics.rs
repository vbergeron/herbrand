//! Programs without a well-defined meaning are rejected.

use herbrand::analyse;

fn rejects(program: &str, line: usize, message: &str) {
    let diags = analyse(program).expect_err(program);
    assert_eq!(diags.len(), 1, "{program}\n{diags:#?}");
    assert!(diags[0].message.contains(message), "{program}\n{diags:#?}");
    assert_eq!(diags[0].span.line, line, "{program}\n{diags:#?}");
}

fn accepts(program: &str) {
    analyse(program).unwrap_or_else(|d| panic!("{program}\n{d:#?}"));
}

#[test]
fn modes() {
    rejects(
        "rule f(x: Int): Int\n| a: y >= x -> f(x) = y",
        2,
        "does not give a single value to `y`",
    );
    rejects(
        "rule f(x: Int): Int\n| a: x * y = 0 -> f(x) = y",
        2,
        "does not give a single value to `y`",
    );
    rejects("rule f(x: Int): Int\n| a: f(_) = y + y", 2, "does not give a single value");
    rejects(
        "rule f(x: Int): Int\n| a: f(x) = x\nrule g(x: Int): Int\n| a: f(y) = x -> g(x) = y",
        4,
        "`y` has no value when `f` is called",
    );
    rejects(
        "input i(x: Int)\nrule f(x: Int)\n| a: i(x), not i(y), y != x -> f(x)",
        3,
        "`y` has no value when `not i(...)`",
    );
    rejects("rule f(x: Int): [Int]\n| a: f(_) = [y, y]", 2, "nothing gives a value to `y`");
    // The order of the conditions does not matter.
    accepts(
        "input i(x: Int, y: Int)\nrule f(x: Int): Int?\n| a: z = y + 1, not i(z, z), i(x, y) -> f(x) = z",
    );
    accepts("rule f(x: Int): Int\n| a: f(x + 1) = x");
    accepts("rule f(x: Int): Int?\n| a: x = 2 * y -> f(x) = y");
}

#[test]
fn a_relation_can_be_listed_when_its_cases_can() {
    let known = "input client(c: Int)\nrule known(c: Int)\n| a: client(c) -> known(c)\n";
    accepts(&format!("{known}rule f(x: Int)\n| a: known(y), y > x -> f(x)"));
    let big = "rule big(t: Int)\n| a: t > 50 -> big(t)\n";
    accepts(&format!("{big}rule f(x: Int)\n| a: big(x) -> f(x)"));
    rejects(&format!("{big}rule f(x: Int)\n| a: big(y), y > x -> f(x)"), 4, "`y` has no value");
}

#[test]
fn negation() {
    rejects("rule f(x: Int)\n| a: not f(x) -> f(x)", 2, "depends on its own negation");
    let diags =
        analyse("rule f(x: Int)\n| a: not g(x) -> f(x)\nrule g(x: Int)\n| a: not f(x) -> g(x)")
            .unwrap_err();
    assert!(diags.iter().all(|d| d.message.contains("depends on its own negation")));
    accepts(
        "input i(x: Int)\nrule f(x: Int)\n| a: i(x) -> f(x)\nrule g(x: Int)\n| a: not f(x) -> g(x)",
    );
}

#[test]
fn termination() {
    rejects("rule f(x: Int): Int\n| a: f(x) = f(x - 1)", 1, "cannot show that the recursion stops");
    rejects(
        "symbol N\ninput edge(a: N, b: N)\nrule path(a: N, b: N)\n| a: edge(a, b) -> path(a, b)\n| b: edge(a, c), path(c, b) -> path(a, b)",
        3,
        "cannot show that the recursion stops",
    );
    rejects("rule f(l: [Int]): Int\n| a: f([]) = 0\n| b: f([x, ..r]) = f([x, ..r])", 1, "stops");
    let diags = analyse(
        "rule f(l: [Int]): Int\n| a: f([]) = 0\n| b: f([_, ..r]) = g(r)
rule g(l: [Int]): Int\n| a: g([]) = 0\n| b: g([_, ..r]) = f(r)",
    )
    .unwrap_err();
    assert!(diags[0].message.contains("call each other"));
    // The second argument decreases.
    accepts(
        "rule add(a: Int, l: [Int]): Int\n| a: add(x, []) = x\n| b: add(x, [y, ..r]) = add(x + y, r)",
    );
}

#[test]
fn hypotheses_must_be_checkable_on_the_data() {
    rejects(
        "rule f(x: Int): Int\n| a: f(x) = x\ngiven g(x): f(x) = x",
        3,
        "do not list the values of `x`",
    );
    accepts("input i(x: Int)\ngiven g(x): i(x) -> x > 0");
}

#[test]
fn tactics() {
    rejects("law l(x): x = 1 by induction(x)", 1, "`x` is not a list");
    rejects(
        "rule f(x: Int): Int\n| a: f(x) = x\nlaw l(x): x = 1 by split(f(x) >= 1)",
        3,
        "`split` needs a simple condition",
    );
}
