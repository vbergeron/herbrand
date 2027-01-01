//! What the examples of `tests/cases/statics.herbrand` cannot say: programs with
//! several errors.

use herbrand::analyse;

#[test]
fn a_cycle_through_negation_is_reported_in_each_rule() {
    let diags =
        analyse("rule f(x: Int)\n| a: not g(x) -> f(x)\nrule g(x: Int)\n| a: not f(x) -> g(x)")
            .unwrap_err();
    assert_eq!(diags.len(), 2);
    assert!(diags.iter().all(|d| d.message.contains("depends on its own negation")));
}

#[test]
fn a_missing_case_is_reported_in_each_rule_that_needs_it() {
    let source = "type C = Red | Blue
rule f(l: [C]): Int
| none: f([]) = 0
| some: f([_, ..r]) = g(r)
rule g(l: [C]): Int
| some: g([_, ..r]) = f(r)";
    let diags = herbrand::check(source, herbrand::verify::Mode::Normal).unwrap().warnings;
    let messages: Vec<&str> = diags.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(messages.len(), 2);
    assert!(messages[0].contains("`f` promises a result (: Int), but this could not be proved"));
    assert!(messages[1].contains("`g` promises a result (: Int), but this could not be proved"));
}
