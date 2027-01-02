//! A program as a set of declarations.

use herbrand::source::{Declaration, Sort, join, split};
use herbrand::verify::Mode;
use herbrand::{analyse, check};

/// The laws and whether they are proved, or the messages.
fn verdict(source: &str) -> Result<Vec<String>, Vec<String>> {
    let sorted = |mut v: Vec<String>| {
        v.sort();
        v
    };
    match check(source, Mode::Normal) {
        Ok(r) => Ok(sorted(
            r.laws.iter().chain(&r.proofs).map(|l| format!("{}: {:?}", l.name, l.status)).collect(),
        )),
        Err(diags) => Err(sorted(diags.into_iter().map(|d| d.message).collect())),
    }
}

/// Every program of the repository keeps its meaning.
#[test]
fn a_program_is_the_set_of_its_declarations() {
    let root = env!("CARGO_MANIFEST_DIR");
    let mut seen = 0;
    for dir in ["examples", "examples/air", "book/examples"] {
        for entry in std::fs::read_dir(format!("{root}/{dir}")).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|e| e != "herbrand") {
                continue;
            }
            let source = std::fs::read_to_string(&path).unwrap();
            let set = split(&source).unwrap();
            let joined = join(&set);
            assert_eq!(split(&joined).unwrap(), set, "{}", path.display());
            assert_eq!(join(&split(&joined).unwrap()), joined);
            assert_eq!(verdict(&joined), verdict(&source), "{}\n{joined}", path.display());
            // Nothing is lost, not even a comment.
            let sorted = |s: &str| {
                let mut lines: Vec<String> = s
                    .lines()
                    .map(|l| l.trim_end().into())
                    .filter(|l: &String| !l.is_empty())
                    .collect();
                lines.sort();
                lines
            };
            assert_eq!(sorted(&joined), sorted(&source));
            seen += 1;
        }
    }
    assert!(seen > 10);
}

#[test]
fn comments_follow_their_declaration() {
    let set = split(
        "# the people\n# we know\nsymbol P # short\n\n# them\ninput a(p: P) input b(p: P)\n# end\n",
    )
    .unwrap();
    let texts: Vec<&str> = set.iter().map(Declaration::text).collect();
    assert_eq!(
        texts,
        [
            "# the people\n# we know\nsymbol P # short",
            "# them\ninput a(p: P)",
            "input b(p: P)\n# end"
        ]
    );
}

/// Each text must be a program of its own, so a comment is never cut in two.
#[test]
fn a_block_comment_is_never_cut() {
    let source = "###\ntype X = Y\n\n###\nsymbol P ### one\ntwo ###\n### three\n# four\n### input a(p: P) ### five\nsix ### input b(p: P)\n";
    let set = split(source).unwrap();
    let texts: Vec<&str> = set.iter().map(Declaration::text).collect();
    assert_eq!(
        texts,
        [
            "###\ntype X = Y\n\n###\nsymbol P ### one\ntwo ###",
            "### three\n# four\n### input a(p: P) ### five\nsix ###",
            "input b(p: P)"
        ]
    );
    for d in &set {
        assert_eq!(split(d.text()).unwrap(), [d.clone()].into());
    }
    assert_eq!(split(&join(&set)).unwrap(), set);
}

/// `z` must be proved before `a`, and `m` uses itself, by induction.
#[test]
fn a_law_comes_after_those_it_uses() {
    let source = "rule len(l: [Int]): Nat
| none: len([]) = 0
| some: len([_, ..r]) = len(r) + 1
law z(l): len(l) >= 0
proof auto
law a(l): len(l) + 1 >= 1
proof
  use z(l)
  arith
law m(a, b): len(a ++ b) = len(a) + len(b)
proof
  induction a
  | []:
    compute
    exact
  | [_, ..r]:
    use m(r, b)
    compute
    arith";
    let set = split(source).unwrap();
    let joined = join(&set);
    let names: Vec<&str> =
        joined.lines().filter_map(|l| l.strip_prefix("law ")).map(|l| &l[..1]).collect();
    assert_eq!(names, ["m", "z", "a"]);
    assert_eq!(verdict(&joined), verdict(source));
}

/// The proof of `gift` uses `z_one`, which needs the proof of `bit`. The law `a` needs both.
#[test]
fn a_proof_comes_after_the_promises_that_it_needs() {
    let source = "rule bit(n: Nat): Nat
| small: n <= 1 -> bit(n) = 0
| large: n >= 2 -> bit(n) = 1
law y(n): n >= 2 -> n > 1
proof
  arith
proof bit: exists
  split n >= 2
  | yes:
    use y(n)
    use bit.large(n)
    exact
  | no:
    use bit.small(n)
    exact
law z_one(n): bit(n) >= 0
proof auto
rule gift(n: Nat): Nat
| only: bit(n) >= 0 -> gift(n) = bit(n)
proof gift: exists
  use z_one(n)
  use gift.only(n)
  exact
law a(n): gift(n) >= 0
proof auto
";
    let set = split(source).unwrap();
    let joined = join(&set);
    let proofs = |l: &&str| l.starts_with("law ") || l.starts_with("proof ") && l.contains(':');
    let names: Vec<&str> = joined.lines().filter(proofs).collect();
    assert_eq!(
        names,
        [
            "law y(n): n >= 2 -> n > 1",
            "proof bit: exists",
            "law z_one(n): bit(n) >= 0",
            "proof gift: exists",
            "law a(n): gift(n) >= 0"
        ]
    );
    assert!(check(source, Mode::Strict).is_ok());
    assert_eq!(verdict(&joined), verdict(source));
    for d in &set {
        assert_eq!(split(d.text()).unwrap(), [d.clone()].into());
    }
}

/// This is what makes a conflict when two branches change the same declaration.
#[test]
fn two_declarations_of_the_same_name_are_refused() {
    for (sort, a, b) in [
        (Sort::Type, "type T = A | B", "type T = A | C"),
        (Sort::Type, "type T = A | B", "symbol T"),
        (Sort::Input, "input i(x: Int)", "input i(x: Nat)"),
        (Sort::Fact, "fact f(x: Int) | f(1)", "fact f(x: Int) | f(2)"),
        (
            Sort::Rule,
            "rule r(x: Int): Int\n| only: r(x) = x",
            "rule r(x: Int): Int\n| only: r(x) = x + 1",
        ),
        (
            Sort::Given,
            "input i(x: Int)\ngiven g(x): i(x) -> x > 0",
            "input i(x: Int)\ngiven g(x): i(x) -> x > 1",
        ),
        (Sort::Law, "law l(x): x + 1 > x", "law l(x): x + 2 > x"),
    ] {
        let (a, b) = (split(a).unwrap(), split(b).unwrap());
        assert!(a.iter().any(|d| d.sort() == sort));
        for one in [&a, &b] {
            analyse(&join(one)).unwrap();
        }
        let diags = analyse(&join(&(&a | &b))).unwrap_err();
        assert!(diags[0].message.contains("already declared"), "{}", diags[0].message);
    }
}
