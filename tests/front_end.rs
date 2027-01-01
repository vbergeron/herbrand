//! What the examples of `tests/cases` cannot say about the parser.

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

/// `code` gives exactly one error, on the given line of `code`.
fn rejects(code: &str, line: usize, message: &str) {
    let diags = check(&format!("{PRELUDE}{code}")).expect_err(code);
    assert_eq!(diags.len(), 1, "{code}\n{diags:#?}");
    assert!(diags[0].message.contains(message), "{code}\n{diags:#?}");
    assert_eq!(diags[0].span.line, PRELUDE.lines().count() + line, "{code}\n{diags:#?}");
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
fn deep_expressions_are_rejected_without_crashing() {
    let deep = 100_000;
    rejects(&format!("law l(t): t = {}1", "(".repeat(deep)), 1, "too deeply nested");
    rejects(&format!("law l(t): t = 1{}", " + 1".repeat(deep)), 1, "too deeply nested");
    rejects(&format!("law l(t): t{} = 1", ".a".repeat(deep)), 1, "too deeply nested");
    rejects(&format!("input i(t: {}Int)", "[".repeat(deep)), 1, "too deeply nested");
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

#[test]
fn a_text_can_contain_the_marks_of_comments() {
    use herbrand::lexer::{Tok, lex};
    let tokens = lex("\"# a ### b -- c\" # d").unwrap();
    let found: Vec<Tok> = tokens.into_iter().map(|t| t.tok).collect();
    assert_eq!(found, [Tok::Text("# a ### b -- c".into()), Tok::Eof]);
}

/// The colours of the book must follow the language.
#[test]
fn the_syntax_colouring_knows_every_word() {
    let syntax = include_str!("../book/syntax/herbrand.sublime-syntax");
    let words = |line_with: &str| -> Vec<&str> {
        let line = syntax.lines().find(|l| l.contains(line_with)).expect(line_with);
        line.split(|c: char| !c.is_ascii_lowercase()).collect()
    };
    let declarations = words("declaration: ");
    for k in herbrand::lexer::KEYWORDS.iter().filter(|k| !["proof", "not"].contains(k)) {
        assert!(declarations.contains(k), "{k}");
    }
    assert!(syntax.contains(r"\bproof\b") && syntax.contains(r"\bnot\b"));
    let tactics = words("(induction|");
    for t in herbrand::parser::TACTICS {
        assert!(tactics.contains(t), "{t}");
    }
}
