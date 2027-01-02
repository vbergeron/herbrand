//! The kernel refuses wrong proofs, whoever writes them. See "Pitfalls to test"
//! in `docs/kernel.md`.

use herbrand::analyse;
use herbrand::core::*;
use herbrand::kernel::arith::{Cases, Certificate, Part, Poly, Split, Used, times};
use herbrand::kernel::{Evidence, Kernel, Measure, Proof, Sequent, Source, Step};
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

/// The induction hypothesis, with what shows that the instance is smaller.
fn hypothesis(order: Vec<Evidence>, instance: Vec<Term>, evidence: Vec<Evidence>) -> Step {
    Step::Use { source: Source::Induction(order), instance, evidence }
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
    let use_it = |t: Term| hypothesis(vec![], vec![t], vec![]);
    let done = end(Step::Exact {
        witness: vec![v(2)],
        evidence: vec![Evidence::Hyp(0), Evidence::Hyp(1)],
    });
    let proof =
        then(Step::Induction(Measure::Data(0)), vec![then(use_it(v(0)), vec![done.clone()])]);
    refuse(&mut k, &laws[0], proof, "strictly smaller");
    // Without the induction step, there is no hypothesis at all.
    refuse(&mut k, &laws[0], then(use_it(v(0)), vec![done.clone()]), "no induction hypothesis");
    // Induction cannot start in the middle of a proof.
    let late =
        then(Step::Let(Expr::int(1)), vec![then(Step::Induction(Measure::Data(0)), vec![done])]);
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
        end(Step::Exact {
            witness: vec![],
            evidence: vec![Evidence::Arithmetic(vec![vec![a].into(), vec![b].into()])],
        })
    };
    let first = vec![times(Used::Hyp(1), 1), times(Used::Assumed, 1)];
    let second = vec![times(Used::Hyp(0), 1), times(Used::Assumed, 1)];
    k.prove("good", laws[1].statement.clone(), &exact(first.clone(), second.clone())).unwrap();
    refuse(&mut k, &laws[0], exact(first.clone(), second.clone()), "does not prove");
    // An inequality cannot be multiplied by a negative number.
    let negative = vec![times(Used::Hyp(0), -1), times(Used::Assumed, 1)];
    refuse(&mut k, &laws[1], exact(negative, second.clone()), "does not prove");
    // Both sides of an equality are needed.
    let half = Step::Exact {
        witness: vec![],
        evidence: vec![Evidence::Arithmetic(vec![vec![first].into()])],
    };
    refuse(&mut k, &laws[1], end(half), "does not prove");
    refuse(&mut k, &laws[1], end(Step::Absurd(vec![].into())), "certificate is wrong");
    refuse(
        &mut k,
        &laws[1],
        end(Step::Absurd(vec![vec![times(Used::Hyp(9), 1)]].into())),
        "certificate is wrong",
    );
    let overflow = vec![
        times(Used::Hyp(0), i128::MAX),
        times(Used::Hyp(1), i128::MAX),
        times(Used::Assumed, i128::MAX),
    ];
    refuse(&mut k, &laws[1], end(Step::Absurd(vec![overflow].into())), "certificate is wrong");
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
        let proof = search::prove(&kernel, &good.statement).unwrap();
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

/// Each hypothesis with its coefficient, and the opposite of the goal.
fn sum(parts: &[(usize, i128)]) -> Evidence {
    let hyps = parts.iter().map(|(h, k)| times(Used::Hyp(*h), *k));
    Evidence::Arithmetic(vec![vec![hyps.chain([times(Used::Assumed, 1)]).collect()].into()])
}

fn minus(a: Term, n: i128) -> Expr {
    Expr::Bin(Arith::Sub, Box::new(Expr::Term(a)), Box::new(Expr::int(n)))
}

#[test]
fn counting_down_needs_a_smaller_natural_number() {
    // False for 1. The hypothesis on `n` itself would prove it.
    let (mut k, laws) = nat_program("law bad(n): sum(n) = 7");
    let start = |next| then(Step::Induction(Measure::Int(0)), vec![next]);
    let natural = || Evidence::Hyp(0);
    let use_it = |t, order| end(hypothesis(order, vec![t], vec![natural()]));
    for high in [Evidence::Same, sum(&[]), sum(&[(0, 1)])] {
        refuse(&mut k, &laws[0], start(use_it(v(0), vec![natural(), high])), "strictly smaller");
    }
    // The evidence cannot be left out, nor can the proof that it is a `Nat`.
    refuse(&mut k, &laws[0], start(use_it(v(0), vec![])), "strictly smaller");
    let order = vec![natural(), natural()];
    refuse(&mut k, &laws[0], start(use_it(Term::Int(-1), order)), "strictly smaller");
    let untyped = end(hypothesis(vec![], vec![v(0)], vec![]));
    refuse(&mut k, &laws[0], start(untyped), "number of arguments");
    // Another measure would not look at the evidence.
    let other = then(Step::Induction(Measure::Data(0)), vec![use_it(v(0), vec![])]);
    refuse(&mut k, &laws[0], other, "strictly smaller");
}

#[test]
fn counting_down_must_stop_at_zero() {
    // `0 = 1` for any integer `n`, because it holds for `n - 1`, and so on.
    let (mut k, laws) = nat_program("law bad(n): debt(n) -> 0 = 1");
    let mut law = laws[0].clone();
    law.statement.hyps.clear();
    let done = end(Step::Exact { witness: vec![], evidence: vec![Evidence::Hyp(1)] });
    let start = |next| {
        let next = then(Step::Let(minus(v(0), 1)), vec![next]);
        then(Step::Induction(Measure::Int(0)), vec![next])
    };
    // Hypothesis 0 is `m = n - 1`. It does show that `m < n`...
    let s = k.start(&law.statement).step(&k, &Step::Let(minus(v(0), 1))).unwrap().remove(0);
    let less = Lit::Cmp(Cmp::Lt, Expr::var(1), Expr::var(0));
    let high = sum(&[(0, 1)]);
    assert!(s.step(&k, &Step::Note(less, high.clone())).is_ok());
    // ... but nothing shows that `m >= 0`.
    for low in [Evidence::Same, sum(&[]), sum(&[(0, 1)]), sum(&[(0, -1)]), Evidence::Hyp(0)] {
        let use_it = hypothesis(vec![low, high.clone()], vec![v(1)], vec![]);
        refuse(&mut k, &law, start(then(use_it, vec![done.clone()])), "strictly smaller");
    }
}

fn even_program(laws: &str) -> (Kernel, Vec<Law>) {
    setup(&format!(
        "rule even(n: Nat)
| zero: even(0)
| next: even(n - 2) -> even(n)
{laws}"
    ))
}

#[test]
fn induction_only_on_derivations_inside() {
    // False. Hypothesis 0 is `n >= 0`, and hypothesis 1 is `even(n)`.
    let (mut k, laws) = even_program("law bad(n): even(n) -> n = 7");
    let start = |next| then(Step::Induction(Measure::Derivation(0)), vec![next]);
    let use_it = |t, natural, h| hypothesis(vec![], vec![t], vec![natural, Evidence::Hyp(h)]);
    // The derivation itself.
    let done = end(Step::Exact { witness: vec![], evidence: vec![Evidence::Hyp(2)] });
    let same = start(then(use_it(v(0), Evidence::Hyp(0), 1), vec![done]));
    refuse(&mut k, &laws[0], same, "strictly smaller");
    // A derivation made for the occasion: `even(0)`, from which `0 = 7`.
    let zero =
        Step::Use { source: Source::Clause("even".into(), 0), instance: vec![], evidence: vec![] };
    for sign in [1, -1] {
        let absurd = end(Step::Absurd(vec![vec![times(Used::Hyp(3), sign)]].into()));
        let made = then(use_it(Term::Int(0), sum(&[]), 2), vec![absurd]);
        refuse(&mut k, &laws[0], start(then(zero.clone(), vec![made])), "strictly smaller");
    }
    // It must be a premise, and a relation.
    let wrong = then(Step::Induction(Measure::Derivation(1)), vec![]);
    refuse(&mut k, &laws[0], wrong, "not a relation");
}

#[test]
fn only_the_inside_of_the_derivation_is_smaller() {
    let (k, laws) = even_program("law l(a, b): even(a), even(b) -> even(a + b)");
    let below = |s: &Sequent| (0..s.hyps().len()).filter(|h| s.is_below(*h)).collect::<Vec<_>>();
    let step = |s: &Sequent, step| s.step(&k, &step).unwrap().pop().unwrap();
    let start = k.start(&laws[0].statement);
    // Hypotheses 2 and 3 are the premises.
    let s = step(&start, Step::Induction(Measure::Derivation(0)));
    assert!(below(&s).is_empty());
    assert!(below(&step(&s, Step::Unfold(3))).is_empty());
    let inside = step(&s, Step::Unfold(2));
    let [h] = below(&inside)[..] else { panic!("one derivation is inside") };
    assert!(matches!(&inside.hyps()[h], Lit::Atom(p, _) if p == "even"));
    // What is inside a smaller derivation is smaller too.
    assert_eq!(below(&step(&inside, Step::Unfold(h))).len(), 2);
    // Without induction, there is nothing to compare with.
    assert!(below(&step(&start, Step::Unfold(2))).is_empty());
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
        for natural in [Evidence::Same, Evidence::Hyp(0), sum(&[])] {
            let source = Source::Theorem(theorem);
            let evidence = vec![natural, Evidence::Hyp(0)];
            let step = Step::Use { source, instance: vec![t.clone()], evidence };
            refuse(&mut k, &laws[0], end(step), "does not prove");
        }
        let source = Source::Theorem(theorem);
        let step = Step::Use { source, instance: vec![t], evidence: vec![Evidence::Hyp(0)] };
        refuse(&mut k, &laws[0], end(step), "number of arguments");
    }
    // A condition says nothing about the type of its arguments.
    let split = Step::Split(Lit::Atom("stock".into(), vec![v(0)]));
    refuse(&mut k, &laws[0], then(split, vec![known(1), known(1)]), "does not prove");
    // The value given to an unknown of type `Nat` is checked too: here, some `m >= 0` is `n`.
    let (mut k, laws) = nat_program("law bad(n): debt(n) -> stock(n)");
    let mut law = laws[0].clone();
    law.statement.goals.retain(|g| matches!(g, Lit::Cmp(..)));
    let assumed = || vec![vec![times(Used::Assumed, 1)]].into();
    let same = Evidence::Arithmetic(vec![assumed(), assumed()]);
    let exact = |evidence| end(Step::Exact { witness: vec![v(0)], evidence });
    refuse(&mut k, &law, exact(vec![same.clone()]), "number of witnesses");
    for natural in [Evidence::Same, Evidence::Hyp(0), sum(&[])] {
        refuse(&mut k, &law, exact(vec![same.clone(), natural]), "does not prove");
    }
    law.statement.ex_types.clear();
    k.prove("true", law.statement.clone(), &exact(vec![same])).unwrap();
}

#[test]
fn a_list_has_a_type_when_its_elements_do() {
    let (mut k, laws) = nat_program(
        "rule safe(l: [Nat])
| any: safe(_)
law bad(n): debt(n) -> n >= 0
law some(n): safe([n]), debt(n) -> n >= 0",
    );
    let name = type_name(&Ty::List(Box::new(Ty::Nat)));
    let nil = || Term::Con(NIL.into(), vec![]);
    let case = |i, instance, evidence| Step::Use {
        source: Source::Clause(name.clone(), i),
        instance,
        evidence,
    };
    let known = |i| end(Step::Exact { witness: vec![], evidence: vec![Evidence::Hyp(i)] });
    // `[]` is a list of natural numbers, and then `[n]` would be one.
    for natural in [Evidence::Same, Evidence::Hyp(0), Evidence::Hyp(1), sum(&[])] {
        let add = case(1, vec![v(0), nil()], vec![natural, Evidence::Hyp(1)]);
        let proof = then(case(0, vec![], vec![]), vec![then(add, vec![known(0)])]);
        refuse(&mut k, &laws[0], proof, "does not prove");
    }
    let add = case(1, vec![v(0), nil()], vec![sum(&[])]);
    refuse(&mut k, &laws[0], end(add), "number of arguments");
    // In the other direction, the type of the list gives `n >= 0`, once it is opened.
    let mut law = laws[1].clone();
    law.statement.types = vec![Lit::Atom(name, vec![Term::Con(CONS.into(), vec![v(0), nil()])])];
    law.statement.hyps.clear();
    refuse(&mut k, &law, known(0), "does not prove");
    k.prove("some", law.statement.clone(), &then(Step::Unfold(0), vec![known(1)])).unwrap();
}

#[test]
fn products_of_constraints_are_checked() {
    let (mut k, laws) = nat_program(
        "law bad(x, y): x <= 5, y <= 5 -> x * y <= 25
law good(x, y): stock(x), stock(y) -> x * y >= 0
law square(x, y): x = y + 1 -> x * x = x * y + x",
    );
    let exact = |cs: Vec<Vec<Part>>| {
        end(Step::Exact {
            witness: vec![],
            evidence: vec![Evidence::Arithmetic(cs.into_iter().map(|c| vec![c].into()).collect())],
        })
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
    refuse(
        &mut k,
        &laws[1],
        end(Step::Absurd(vec![vec![part(&[], one())]].into())),
        "certificate is wrong",
    );
    refuse(
        &mut k,
        &laws[1],
        end(Step::Absurd(vec![vec![part(&[], Poly::constant(-1))]].into())),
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

#[test]
fn rounding_is_checked() {
    let (mut k, laws) = setup(
        "law bad(x): 2 * x >= 1, x <= 1 -> 1 = 2
law good(x): 2 * x >= 1, x <= 0 -> 1 = 2
law parity(x): 2 * x = 1 -> 1 = 2
law even(x): 2 * x = 2 -> 1 = 2",
    );
    let hyp = |i, by| times(Used::Hyp(i), by);
    let line = |i, by| times(Used::Line(i), by);
    let wrong = "certificate is wrong";
    let rounded = vec![vec![hyp(0, 1)], vec![line(0, 1), hyp(1, 1)]];
    let absurd = |lines: &Vec<Vec<Part>>| end(Step::Absurd(lines.clone().into()));
    k.prove("good", laws[1].statement.clone(), &absurd(&rounded)).unwrap();
    refuse(&mut k, &laws[0], absurd(&rounded), wrong);
    // A rounded inequality is still an inequality.
    refuse(&mut k, &laws[1], absurd(&vec![vec![hyp(0, 1)], vec![line(0, -1), hyp(1, 1)]]), wrong);
    // A line uses only those before it, and the last one is what counts.
    for lines in [
        vec![vec![line(0, 1)]],
        vec![vec![line(1, 1)], vec![hyp(0, 1)]],
        vec![rounded[0].clone(), rounded[1].clone(), vec![hyp(0, 1)]],
        vec![vec![]],
    ] {
        refuse(&mut k, &laws[1], absurd(&lines), wrong);
    }
    for by in [1, -1, 3] {
        k.prove("parity", laws[2].statement.clone(), &absurd(&vec![vec![hyp(0, by)]])).unwrap();
        refuse(&mut k, &laws[3], absurd(&vec![vec![hyp(0, by)]]), wrong);
    }
}

#[test]
fn cases_and_squares_are_checked() {
    let (mut k, laws) = setup(
        "law bad(x): x != 0, x >= 0 -> 1 = 2
law good(x): x != 0, x >= 0, x <= 0 -> 1 = 2
law square(x): x * x < 0, x = 3 -> 1 = 2
law cube(x): x * x * x < 0, x = -1 -> 1 = 2",
    );
    let wrong = "certificate is wrong";
    let hyp = |i| times(Used::Hyp(i), 1);
    let line = |i| times(Used::Line(i), 1);
    let close = |h| Certificate::from(vec![vec![line(0), hyp(h)]]);
    let cases = |split, low, high| {
        let cases = Some(Box::new(Cases { split, low, high }));
        end(Step::Absurd(Certificate { lines: vec![], cases }))
    };
    let x = || Poly::monomial(&vec![0]);
    let unequal = |i| Split::Unequal(Used::Hyp(i));
    let good = cases(unequal(0), close(1), close(2));
    k.prove("good", laws[1].statement.clone(), &good).unwrap();
    // Each side needs its own reason, and only `!=` has two sides.
    let none = Certificate::default;
    for (split, low, high) in [
        (unequal(0), close(1), close(1)),
        (unequal(0), close(2), close(1)),
        (unequal(0), close(1), none()),
        (unequal(0), none(), close(2)),
        (unequal(1), close(1), close(2)),
        (unequal(9), close(1), close(2)),
        (Split::Unequal(Used::Line(0)), close(1), close(2)),
        // `x <= 0` or `x >= 1`: the first one is possible.
        (Split::Integer(x()), close(1), close(2)),
    ] {
        refuse(&mut k, &laws[1], cases(split, low, high), wrong);
    }
    refuse(&mut k, &laws[0], cases(unequal(0), close(1), close(1)), wrong);
    // What one side supposes is not known on the other, nor after.
    let inner = Certificate { lines: vec![], cases: None };
    refuse(&mut k, &laws[1], cases(unequal(0), close(1), inner), wrong);
    // A square is not negative. Its opposite, or a cube, can be.
    let with_square = |by| vec![vec![hyp(0), times(Used::Square(x()), by)]].into();
    k.prove("square", laws[2].statement.clone(), &end(Step::Absurd(with_square(1)))).unwrap();
    refuse(&mut k, &laws[2], end(Step::Absurd(with_square(-1))), wrong);
    refuse(&mut k, &laws[3], end(Step::Absurd(with_square(1))), wrong);
}
