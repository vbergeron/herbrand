//! The kernel refuses wrong proofs, whoever writes them. See "Pitfalls to test"
//! in `docs/kernel.md`.

use herbrand::analyse;
use herbrand::core::*;
use herbrand::kernel::arith::{Part, Poly, Used, times};
use herbrand::kernel::{Evidence, Kernel, Proof, Source, Step};
use herbrand::search;
use herbrand::verify::Mode;

const PROGRAM: &str = "
type Colour = Red | Blue
input a(x: Colour)
rule q(x: Colour)
| red: q(Red)
rule len(ls: [Colour]): Int
| empty: len([]) = 0
| next: len([_, ..l]) = len(l) + 1
";

fn setup(laws: &str) -> (Kernel, Vec<Law>) {
    let program = analyse(&format!("{PROGRAM}{laws}")).unwrap();
    let laws = program.laws.clone();
    (Kernel::new(program), laws)
}

fn end(step: Step) -> Proof {
    Proof { step, children: vec![] }
}

fn then(step: Step, children: Vec<Proof>) -> Proof {
    Proof { step, children }
}

fn v(i: usize) -> Term {
    Term::Var(i)
}

fn red() -> Term {
    Term::Con("Red".into(), vec![])
}

fn refuse(kernel: &mut Kernel, law: &Law, proof: Proof, why: &str) {
    let before = kernel.theorems().count();
    let e = kernel.prove("bad", law.statement.clone(), &proof).expect_err("a wrong proof passed");
    assert!(e.contains(why), "{e}");
    assert_eq!(kernel.theorems().count(), before);
}

#[test]
fn induction_only_on_smaller_values() {
    // False. With the hypothesis on the list itself, it would be immediate.
    let (mut k, laws) = setup("law bad(l): len(l) = 7");
    let use_it =
        |t: Term| Step::Use { source: Source::Induction, instance: vec![t], evidence: vec![] };
    let done = end(Step::Exact {
        witness: vec![v(2)],
        evidence: vec![Evidence::Hyp(0), Evidence::Hyp(1)],
    });
    let proof = then(Step::Induction(0), vec![then(use_it(v(0)), vec![done.clone()])]);
    refuse(&mut k, &laws[0], proof, "strictly smaller");
    // Without the induction step, there is no hypothesis at all.
    refuse(&mut k, &laws[0], then(use_it(v(0)), vec![done.clone()]), "no induction hypothesis");
    // Induction cannot start in the middle of a proof.
    let late = then(Step::Let(Expr::int(1)), vec![then(Step::Induction(0), vec![done])]);
    refuse(&mut k, &laws[0], late, "first step");
}

#[test]
fn an_unknown_is_not_a_value_of_our_choice() {
    // `q(x)` holds for Red only.
    let (mut k, laws) = setup("law bad(x): q(x)\nlaw some(l): len(l) >= 0");
    let clause =
        |t| Step::Use { source: Source::Clause("q".into(), 0), instance: t, evidence: vec![] };
    let exact = end(Step::Exact { witness: vec![], evidence: vec![Evidence::Hyp(0)] });
    refuse(&mut k, &laws[0], then(clause(vec![]), vec![exact.clone()]), "does not prove");
    // One constructor cannot be forgotten.
    let one = then(Step::Cases(0), vec![then(clause(vec![]), vec![exact])]);
    refuse(&mut k, &laws[0], one, "number of branches");
    // Nor can `not q(x)` be obtained because `x` is not visibly Red.
    let (mut k, laws) = setup("law bad(x): not q(x)");
    let atom = Lit::Atom("q".into(), vec![v(0)]);
    let split = then(
        Step::Split(atom),
        vec![
            end(Step::Unfold(0)),
            end(Step::Exact { witness: vec![], evidence: vec![Evidence::Hyp(0)] }),
        ],
    );
    refuse(&mut k, &laws[0], split, "number of branches");
}

#[test]
fn terms_must_be_typed_and_in_scope() {
    let (mut k, laws) = setup("law bad(l): len(l) = 7");
    // Variable 1 is the unknown of the goal: a proof cannot use it as known.
    refuse(&mut k, &laws[0], end(Step::Let(Expr::var(1))).clone(), "an integer is expected");
    let split = |l| then(Step::Split(l), vec![]);
    refuse(&mut k, &laws[0], split(Lit::Eq(v(0), v(1))), "out of its scope");
    refuse(&mut k, &laws[0], split(Lit::Atom("q".into(), vec![Term::Int(3)])), "wrong type");
    refuse(&mut k, &laws[0], split(Lit::Atom("q".into(), vec![])), "number of arguments");
    refuse(&mut k, &laws[0], split(Lit::Atom("zz".into(), vec![])), "unknown relation");
    let witness =
        Step::Exact { witness: vec![red()], evidence: vec![Evidence::Same, Evidence::Same] };
    refuse(&mut k, &laws[0], end(witness), "wrong type");
}

#[test]
fn certificates_are_checked() {
    let (mut k, laws) = setup(
        "law bad(x, y): x <= y, y <= x + 3 -> x = y\nlaw good(x, y): x <= y, y <= x -> x = y",
    );
    let exact = |a, b| {
        end(Step::Exact { witness: vec![], evidence: vec![Evidence::Arithmetic(vec![a, b])] })
    };
    let first = vec![times(Used::Hyp(1), 1), times(Used::Assumed, 1)];
    let second = vec![times(Used::Hyp(0), 1), times(Used::Assumed, 1)];
    k.prove("good", laws[1].statement.clone(), &exact(first.clone(), second.clone())).unwrap();
    refuse(&mut k, &laws[0], exact(first.clone(), second.clone()), "does not prove");
    // An inequality cannot be multiplied by a negative number.
    let negative = vec![times(Used::Hyp(0), -1), times(Used::Assumed, 1)];
    refuse(&mut k, &laws[1], exact(negative, second.clone()), "does not prove");
    // Both sides of an equality are needed.
    let half = Step::Exact { witness: vec![], evidence: vec![Evidence::Arithmetic(vec![first])] };
    refuse(&mut k, &laws[1], end(half), "does not prove");
    refuse(&mut k, &laws[1], end(Step::Absurd(vec![])), "certificate is wrong");
    refuse(
        &mut k,
        &laws[1],
        end(Step::Absurd(vec![times(Used::Hyp(9), 1)])),
        "certificate is wrong",
    );
    let overflow = vec![
        times(Used::Hyp(0), i128::MAX),
        times(Used::Hyp(1), i128::MAX),
        times(Used::Assumed, i128::MAX),
    ];
    refuse(&mut k, &laws[1], end(Step::Absurd(overflow)), "certificate is wrong");
}

#[test]
fn data_says_nothing_about_its_origin() {
    let (mut k, laws) = setup("law bad(x): a(x) -> x = Red");
    refuse(&mut k, &laws[0], end(Step::Unfold(0)), "how an input is produced");
    refuse(&mut k, &laws[0], end(Step::Contradiction(0, 0)), "not opposite");
}

/// The proof of one law must not be accepted for another one that is false.
#[test]
fn proofs_cannot_be_moved_to_false_laws() {
    let good = "law good1(l): len(l) >= 0
law good2(x): q(x) -> x = Red
law good3(l, k): len(l ++ k) >= len(k)
";
    let bad = "law bad1(l): len(l) >= 1
law bad2(x): a(x) -> x = Red
law bad3(l, k): len(l ++ k) > len(k)
law bad4(l): len(l) <= 0
law bad5(x): x = Red";
    let mut kernel = herbrand::check(&format!("{PROGRAM}{good}"), Mode::Normal).unwrap().kernel;
    let (_, laws) = setup(&format!("{good}{bad}"));
    for good in &laws[..3] {
        let proof = search::prove(&kernel, &good.statement, &Tactic::Auto).unwrap();
        for bad in &laws[3..] {
            assert!(kernel.prove("bad", bad.statement.clone(), &proof).is_err());
        }
    }
}

fn nat_program(laws: &str) -> (Kernel, Vec<Law>) {
    setup(&format!(
        "input stock(n: Nat)
input debt(n: Int)
rule sum(n: Nat): Nat
| zero: sum(0) = 0
| next: sum(n) = n + sum(n - 1)
{laws}"
    ))
}

fn less(a: Term, b: Term) -> Lit {
    Lit::Cmp(Cmp::Lt, Expr::Term(a), Expr::Term(b))
}

#[test]
fn counting_down_needs_a_smaller_natural_number() {
    // False for 1. The hypothesis on `n` itself would prove it.
    let (mut k, laws) = nat_program("law bad(n): sum(n) = 7");
    let use_it =
        |t: Term| Step::Use { source: Source::Induction, instance: vec![t], evidence: vec![] };
    let start = |next| then(Step::Induction(0), vec![next]);
    refuse(&mut k, &laws[0], start(end(use_it(v(0)))), "strictly smaller");
    // A smaller number that may be negative: there would be no end.
    let minus = Expr::Bin(Arith::Sub, Box::new(Expr::var(0)), Box::new(Expr::int(1)));
    let smaller = Evidence::Arithmetic(vec![vec![times(Used::Hyp(1), 1), times(Used::Assumed, 1)]]);
    let note = Step::Note(less(v(2), v(0)), smaller.clone());
    let descent = then(note, vec![end(use_it(v(2)))]);
    refuse(&mut k, &laws[0], start(then(Step::Let(minus), vec![descent])), "wrong type");
    refuse(&mut k, &laws[0], start(end(use_it(Term::Int(-1)))), "wrong type");
    // A natural number that is not known to be smaller.
    refuse(&mut k, &laws[0], start(end(use_it(Term::Int(0)))), "strictly smaller");
    // A note is checked like everything else.
    let wrong = Step::Note(less(Term::Int(0), v(0)), smaller);
    refuse(&mut k, &laws[0], start(end(wrong)), "does not prove");
    // On an `Int`, there is no order to use.
    let (mut k, laws) = nat_program("law bad(n): debt(n) -> n = 7");
    let note = Step::Note(
        less(v(0), Term::Int(9)),
        Evidence::Arithmetic(vec![vec![times(Used::Assumed, 1)]]),
    );
    refuse(&mut k, &laws[0], start(end(note)), "does not prove");
    let use_it = Step::Use {
        source: Source::Induction,
        instance: vec![Term::Int(0)],
        evidence: vec![Evidence::Hyp(0)],
    };
    refuse(&mut k, &laws[0], start(end(use_it)), "strictly smaller");
}

#[test]
fn an_integer_is_not_always_a_natural_number() {
    let (mut k, laws) = nat_program(
        "law bad(n): debt(n) -> n >= 0\nlaw pos(n): sum(n) >= 0\nlaw some(n): stock(n) -> n >= 0",
    );
    let known = |i| end(Step::Exact { witness: vec![], evidence: vec![Evidence::Hyp(i)] });
    refuse(&mut k, &laws[0], known(0), "does not prove");
    // It is what the type of `n` says in the last law.
    k.prove("some", laws[2].statement.clone(), &known(0)).unwrap();
    // A theorem about `Nat` says nothing about an `Int`, nor about -1.
    let theorem = k.theorems().next().unwrap().0;
    for t in [v(0), Term::Int(-1)] {
        let source = Source::Theorem(theorem);
        let step = Step::Use { source, instance: vec![t], evidence: vec![Evidence::Hyp(0)] };
        refuse(&mut k, &laws[0], end(step), "wrong type");
    }
    let split = Step::Split(Lit::Atom("stock".into(), vec![v(0)]));
    refuse(&mut k, &laws[0], end(split), "wrong type");
    // The value given to an unknown of type `Nat` is checked too.
    let (mut k, laws) = nat_program("law bad(n): debt(n) -> stock(n)");
    let step = Step::Exact { witness: vec![v(0)], evidence: vec![Evidence::Same, Evidence::Same] };
    refuse(&mut k, &laws[0], end(step), "wrong type");
}

#[test]
fn products_of_constraints_are_checked() {
    let (mut k, laws) = nat_program(
        "law bad(x, y): x <= 5, y <= 5 -> x * y <= 25
law good(x, y): stock(x), stock(y) -> x * y >= 0
law square(x, y): x = y + 1 -> x * x = x * y + x",
    );
    let exact = |cs: Vec<Vec<Part>>| {
        end(Step::Exact { witness: vec![], evidence: vec![Evidence::Arithmetic(cs)] })
    };
    let part = |product: &[usize], by: Poly| Part {
        product: product.iter().map(|i| Used::Hyp(*i)).collect(),
        by,
    };
    let variable = |v: usize| Poly::monomial(&vec![v]);
    let one = || Poly::constant(1);
    let goal = || times(Used::Assumed, 1);
    // -10 * -10 is not at most 25: an inequality has no multiple by an unknown.
    for by in [variable(1), Poly::constant(-1), one()] {
        let proof = exact(vec![vec![part(&[0], by.clone()), goal()]]);
        refuse(&mut k, &laws[0], proof, "does not prove");
        let proof = exact(vec![vec![part(&[0, 1], by), goal()]]);
        refuse(&mut k, &laws[0], proof, "does not prove");
    }
    // Hypotheses 0 and 1 are `x >= 0` and `y >= 0`.
    k.prove("good", laws[1].statement.clone(), &exact(vec![vec![part(&[0, 1], one()), goal()]]))
        .unwrap();
    for by in [Poly::constant(-1), variable(0), Poly::constant(0)] {
        let proof = exact(vec![vec![part(&[0, 1], by), goal()]]);
        refuse(&mut k, &laws[1], proof, "does not prove");
    }
    // The empty product would be `-1 <= 0`, or worse with another sign.
    refuse(&mut k, &laws[1], end(Step::Absurd(vec![part(&[], one())])), "certificate is wrong");
    refuse(
        &mut k,
        &laws[1],
        end(Step::Absurd(vec![part(&[], Poly::constant(-1))])),
        "certificate is wrong",
    );
    // An equality can be multiplied by an unknown, with either sign. Here
    // `x - y - 1 = 0` is multiplied by `x`.
    let opposite = Poly::default().add_scaled(&variable(0), -1).unwrap();
    let both =
        vec![vec![part(&[0], variable(0)), goal()], vec![part(&[0], opposite.clone()), goal()]];
    let swapped = vec![both[1].clone(), both[0].clone()];
    let results = [both, swapped]
        .map(|cs| k.clone().prove("square", laws[2].statement.clone(), &exact(cs)).is_ok());
    assert_eq!(results.iter().filter(|ok| **ok).count(), 1);
}
