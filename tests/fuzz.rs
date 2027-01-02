//! Random statements: nothing that is proved may have a counterexample, and the
//! emitted Prolog must agree with the reference evaluator.

use std::collections::BTreeSet;

use herbrand::analyse;
use herbrand::ast::LawProof;
use herbrand::core::*;
use herbrand::eval::{Evaluator, Random};
use herbrand::kernel::{Kernel, Measure};
use herbrand::verify::Mode;
use herbrand::{check, prolog, script, search};

mod swipl;
mod worlds;

use worlds::{Gen, counterexample};

const PROGRAM: &str = "
symbol Person
type Colour = Red | Blue
type Line = { qty: Nat, price: Int }
type Tree = { colour: Colour, children: [Tree] }
input a(x: Colour)
input b(x: Colour, y: Colour)
input owns(p: Person, x: Colour)
input stock(x: Colour, n: Nat)
given one_owner(p, q, x): owns(p, x), owns(q, x) -> p = q
fact rank(x: Colour): Int
| rank(Red) = 1
| rank(Blue) = 2
rule p(x: Colour, n: Int)
| one: a(x) -> p(x, 1)
| two: b(x, y), not a(y) -> p(x, 2)
rule q(x: Colour)
| red: q(Red)
| any: b(x, x) -> q(x)
rule r(t: Int): Int
| low: t <= 1 -> r(t) = 0
| high: t > 1 -> r(t) = 2 * t - 1
rule s(x: Colour): Int?
| one: not q(x) -> s(x) = 1
| two: q(x), a(x) -> s(x) = 2
rule len(ls: [Colour]): Int
| empty: len([]) = 0
| next: len([_, ..l]) = len(l) + 1
rule total(ls: [Line]): Int
| empty: total([]) = 0
| next: total([l, ..rest]) = l.qty * l.price + total(rest)
rule reds(ls: [Colour]): [Colour]
| empty: reds([]) = []
| keep: reds([Red, ..l]) = [Red, ..reds(l)]
| skip: reds([Blue, ..l]) = reds(l)
rule sum(n: Nat): Nat
| zero: sum(0) = 0
| next: sum(n) = n + sum(n - 1)
rule prod(a: Nat, b: Int): Int
| zero: prod(0, _) = 0
| next: prod(a, b) = prod(a - 1, b) + b
rule third(n: Nat): Nat
| small: n < 3 -> third(n) = 0
| next: third(n + 3) = third(n) + 1
rule abs(n: Int): Nat
| neg: n < 0 -> abs(n) = 0 - n
| pos: n >= 0 -> abs(n) = n
rule minus(a: Nat, b: Nat): Nat?
| only: a >= b -> minus(a, b) = a - b
rule double(n: Nat)
| zero: double(0)
| next: double(n - 2) -> double(n)
rule triple(n: Nat, m: Nat)
| zero: triple(0, 0)
| next: triple(n - 1, m - 3) -> triple(n, m)
rule prefix(a: [Colour], b: [Colour])
| none: prefix([], _)
| next: prefix(a, b) -> prefix([x, ..a], [x, ..b])
rule first(n: Nat, ls: [Colour]): [Colour]
| stop: first(0, _) = []
| end: n > 0 -> first(n, []) = []
| next: first(n, [x, ..l]) = [x, ..first(n - 1, l)]
rule even(ls: [Colour])
| empty: even([])
| next: odd(l) -> even([_, ..l])
rule odd(ls: [Colour])
| next: even(l) -> odd([_, ..l])
rule size(t: Tree): Int
| only: size(t) = 1 + sizes(t.children)
rule sizes(ts: [Tree]): Int
| empty: sizes([]) = 0
| next: sizes([t, ..rest]) = size(t) + sizes(rest)
rule left(t: Tree): Int
| leaf: left({ colour: _, children: [] }) = 0
| node: left({ colour: _, children: [t, .._] }) = 1 + left(t)
rule count(from: Int, ls: [Colour]): Int
| empty: count(n, []) = n
| red: count(n, [Red, ..l]) = count(n + 1, l)
| blue: count(n, [Blue, ..l]) = count(n - 1, l)
rule nats(v: [Nat]): Nat
| empty: nats([]) = 0
| next: nats([x, ..v]) = x + nats(v)
rule ints(v: [Int]): Int
| empty: ints([]) = 0
| next: ints([x, ..v]) = x + ints(v)
rule safe(v: [Nat])
| any: safe(_)
rule both(v: [Int]): Nat?
| only: ints(v) = n, n >= 0 -> both(v) = nats(v) + n
rule from(n: Int, v: [Int]): [Nat]?
| only: n >= 0, safe(v) -> from(n, v) = [n, ..v]
rule boxes(t: [[Nat]]): Int
| empty: boxes([]) = 0
| next: boxes([v, ..t]) = ints(v) + boxes(t)
";

/// Records with conditions, as arguments, results and elements of a list.
const RECORDS: &str = "
type Span = { low: Int, high: Int, ordered: low <= high }
rule wide(s: Span): Nat
| only: wide(s) = s.high - s.low
rule wides(ss: [Span]): Nat
| empty: wides([]) = 0
| next: wides([s, ..r]) = wide(s) + wides(r)
rule span(m: Int, n: Int): Span?
| only: m <= n -> span(m, n) = { low: m, high: n }
rule up(m: Int, n: Nat): { to: Int, above: to >= m }
| zero: up(m, 0) = { to: m }
| next: n >= 1 -> up(m, n) = { to: up(m, n - 1).to + 1 }
type Move = Jump(Span) | Step(Nat) | Stay
rule far(a: Move): Nat
| jump: far(Jump(s)) = wide(s)
| step: far(Step(n)) = n
| stay: far(Stay) = 0
rule back(a: Move): Move
| jump: back(Jump(s)) = Step(wide(s))
| step: back(Step(n)) = Jump({ low: 0 - n, high: 0 })
| stay: back(Stay) = Stay
";

/// Writes random laws over colours x, y, integers m, n, lists k, l, a tree t and
/// lists of trees f, g.
struct Writer(Random);

impl Writer {
    fn pick<'a>(&mut self, options: &[&'a str]) -> &'a str {
        options[self.0.below(options.len())]
    }

    fn colour(&mut self) -> String {
        self.pick(&["x", "x", "y", "y", "Red", "Blue"]).into()
    }

    fn list(&mut self) -> String {
        match self.0.below(7) {
            0 => "[]".into(),
            1 => format!("[{}, ..l]", self.colour()),
            2 => "k ++ l".into(),
            3 => "reds(l)".into(),
            4 => "k".into(),
            _ => "l".into(),
        }
    }

    fn forest(&mut self) -> String {
        self.pick(&["f", "f", "g", "[]", "[t, ..f]", "f ++ g", "t.children"]).into()
    }

    fn integer(&mut self) -> String {
        match self.0.below(23) {
            20 => self.pick(&["m * n", "m * m", "n * n", "(m + 1) * n", "(m - 1) * m"]).into(),
            21 => format!("n * {}", self.pick(&["sum(m)", "rank(x)", "abs(m)", "len(l)"])),
            22 => format!("prod(m, {})", self.pick(&["n", "n + 1", "m"])),
            15 | 16 => format!("sum({})", self.pick(&["m", "n", "m - 1", "n + 1"])),
            17 => format!("third({})", self.pick(&["m", "n", "n + 3"])),
            18 => format!("abs({})", self.pick(&["m", "n", "m - n"])),
            19 => self.pick(&["minus(m, n)", "minus(n, 1)", "len(first(n, l))"]).into(),
            10 => format!("count({}, {})", self.pick(&["m", "n", "0"]), self.list()),
            11 => self.pick(&["left(t)", "size(t)"]).into(),
            12 => format!("sizes({})", self.forest()),
            13 => format!("sizes({}) + {}", self.forest(), self.pick(&["n", "1", "size(t)"])),
            0 => format!("r({})", self.pick(&["m", "n", "0", "m + 1"])),
            1 => format!("rank({})", self.colour()),
            2 => format!("s({})", self.colour()),
            3 | 4 => format!("len({})", self.list()),
            5 => format!("{} + {}", self.pick(&["m", "n"]), self.pick(&["1", "n", "2"])),
            _ => self.pick(&["m", "n", "0", "1", "2"]).into(),
        }
    }

    fn literal(&mut self) -> String {
        match self.0.below(13) {
            11 => format!(
                "{}({})",
                self.pick(&["double", "not double"]),
                self.pick(&["m", "n", "n - 1", "m + 2"])
            ),
            12 => format!("stock({}, {})", self.colour(), self.pick(&["m", "n", "m + 1"])),
            9 => format!("{}({})", self.pick(&["even", "odd", "not even", "not odd"]), self.list()),
            10 => format!("{} = {}", self.forest(), self.forest()),
            0 => format!("a({})", self.colour()),
            1 => format!("b({}, {})", self.colour(), self.colour()),
            2 => format!("p({}, {})", self.colour(), self.pick(&["m", "1", "2"])),
            3 => format!("q({})", self.colour()),
            4 => format!("not {}({})", self.pick(&["a", "q"]), self.colour()),
            5 => format!("{} {} {}", self.colour(), self.pick(&["=", "!="]), self.colour()),
            6 => format!("{} = {}", self.list(), self.list()),
            _ => {
                let op = self.pick(&["=", "=", "!=", "<", "<=", ">", ">="]);
                format!("{} {op} {}", self.integer(), self.integer())
            }
        }
    }

    /// A fact with a derivation inside.
    fn recursive(&mut self) -> String {
        match self.0.below(4) {
            0 => format!("triple({}, {})", self.pick(&["m", "n"]), self.pick(&["m", "n", "n + 3"])),
            1 => format!("prefix({}, {})", self.pick(&["k", "l"]), self.pick(&["k", "l"])),
            _ => format!("double({})", self.pick(&["m", "n", "n", "n + 1", "m + n"])),
        }
    }

    /// What such facts can say about each other.
    fn about_derivations(&mut self, name: &str) -> String {
        let mut premises = vec![self.recursive()];
        if self.0.below(2) == 0 {
            premises.push(self.recursive());
        }
        let goal = match self.0.below(6) {
            0 => self.recursive(),
            1 | 2 => format!("not {}", self.recursive()),
            3 => format!("len(k) {} len(l)", self.pick(&["<", "<=", "=", ">="])),
            4 => format!("m {} {}", self.pick(&["=", ">=", "!="]), self.pick(&["3 * n", "n", "1"])),
            _ => format!("n {} {}", self.pick(&["!=", ">="]), self.pick(&["1", "3", "0"])),
        };
        let body = format!("{} -> {goal}", premises.join(", "));
        let used = |v: &str| body.split(|c: char| !c.is_alphanumeric()).any(|w| w == v);
        let vars: Vec<&str> = ["m", "n", "k", "l"].into_iter().filter(|v| used(v)).collect();
        format!("law {name}({}): {body}", vars.join(", "))
    }

    /// Lists of natural numbers among lists of integers.
    fn about_types(&mut self, name: &str) -> String {
        let list = |w: &mut Self| w.pick(&["k", "k", "l", "[m]", "[m, ..k]", "k ++ l", "[]"]);
        let fact = |w: &mut Self| {
            let (a, b) = (list(w), list(w));
            let op = w.pick(&["=", ">=", "<=", "!="]);
            match w.0.below(9) {
                0 | 1 => format!("safe({a})"),
                2 => format!("not safe({a})"),
                3 => format!("nats({a}) {op} ints({b})"),
                4 => format!("nats({a}) {op} {}", w.pick(&["0", "m"])),
                5 | 6 => format!("ints({a}) {op} {}", w.pick(&["0", "0", "m"])),
                7 => format!("both({a}) {op} {}", w.pick(&["0", "ints(l)"])),
                _ => format!("m {op} {}", w.pick(&["0", "1"])),
            }
        };
        let premises: Vec<String> = (0..self.0.below(3)).map(|_| fact(self)).collect();
        let arrow = if premises.is_empty() { "" } else { " -> " };
        let body = format!("{}{arrow}{}", premises.join(", "), fact(self));
        let used = |v: &str| body.split(|c: char| !c.is_alphanumeric()).any(|w| w == v);
        let vars: Vec<&str> = ["m", "k", "l"].into_iter().filter(|v| used(v)).collect();
        format!("law {name}({}): {body}\nproof auto", vars.join(", "))
    }

    /// A law about records with conditions: spans s, t, lists of spans k, l, integers m, n.
    fn about_records(&mut self, name: &str) -> String {
        let fact = |w: &mut Self| {
            let op = w.pick(&["=", ">=", "<=", "<", "!="]);
            let list = w.pick(&["k", "[s]", "[s, ..k]", "k ++ l"]);
            let number =
                |w: &mut Self| w.pick(&["0", "0", "m", "n", "s.low", "s.high", "t.low", "wide(t)"]);
            match w.0.below(8) {
                0 | 1 => format!("s.low {op} {}", number(w)),
                2 => format!("s.high {op} {}", number(w)),
                3 => format!("wide(s) {op} {}", number(w)),
                4 => format!("wides({list}) {op} {}", w.pick(&["0", "wides(k)", "wide(s)"])),
                5 => format!("span(m, n).{} {op} {}", w.pick(&["low", "high"]), number(w)),
                6 => format!("up(m, n).to {op} {}", number(w)),
                _ => format!("span(m, n) {} s", w.pick(&["=", "!="])),
            }
        };
        // `wide` says which record it is.
        let mut premises = vec!["wide(s) >= 0".to_string(), "wide(t) >= 0".to_string()];
        premises.extend((0..self.0.below(3)).map(|_| fact(self)));
        let body = format!("{} -> {}", premises.join(", "), fact(self));
        let used = |v: &str| body.split(|c: char| !c.is_alphanumeric()).any(|w| w == v);
        let vars: Vec<&str> =
            ["s", "t", "k", "l", "m", "n"].into_iter().filter(|v| used(v)).collect();
        format!("law {name}({}): {body}\nproof auto", vars.join(", "))
    }

    /// A law about constructors with a value: moves a, b, spans s, integers m, n.
    fn about_choices(&mut self, name: &str) -> String {
        let fact = |w: &mut Self| {
            let op = w.pick(&["=", ">=", "<=", "<", "!="]);
            let same = w.pick(&["=", "!="]);
            let other = w.pick(&["b", "Stay", "Jump(s)", "Step(wide(s))", "back(b)"]);
            let number = w.pick(&["0", "m", "wide(s)", "far(b)", "s.high"]);
            match w.0.below(5) {
                0 | 1 => format!("a {same} {other}"),
                2 => format!("back(a) {same} {other}"),
                3 => format!("far(back(a)) {op} {number}"),
                _ => format!("far(a) {op} {number}"),
            }
        };
        let mut premises = vec!["wide(s) >= 0".to_string()];
        premises.extend((0..self.0.below(3)).map(|_| fact(self)));
        let body = format!("{} -> {}", premises.join(", "), fact(self));
        let used = |v: &str| body.split(|c: char| !c.is_alphanumeric()).any(|w| w == v);
        let vars: Vec<&str> = ["a", "b", "s", "m"].into_iter().filter(|v| used(v)).collect();
        format!("law {name}({}): {body}\nproof auto", vars.join(", "))
    }

    fn law(&mut self, name: &str) -> String {
        let premises: Vec<String> = (0..self.0.below(4)).map(|_| self.literal()).collect();
        let mut body = premises.join(", ");
        if !premises.is_empty() {
            body += " -> ";
        }
        body += &self.literal();
        let word = |v: &str| body.split(|c: char| !c.is_alphanumeric()).any(|w| w == v);
        let mut vars: Vec<&str> =
            ["x", "y", "m", "n", "k", "l", "t", "f", "g"].into_iter().filter(|v| word(v)).collect();
        if vars.is_empty() {
            // A law needs a variable.
            vars.push("x");
            body = if body.contains("->") {
                format!("a(x), {body}")
            } else {
                format!("a(x) -> {body}")
            };
        }
        let proof = match self.0.below(6) {
            0 if vars.contains(&"l") => "induction l\n | []: auto\n | [x1, ..r1]: auto".into(),
            1 if vars.contains(&"f") => "induction f\n | []: auto\n | [t1, ..f1]: auto".into(),
            2 if vars.contains(&"t") => "induction t\n auto".into(),
            2 | 3
                if body.contains("prod(m")
                    || body.contains("sum(n)")
                    || body.contains("double(n)") =>
            {
                "induction n\n auto".into()
            }
            4 | 5 => self.script(&vars),
            _ => "auto".to_string(),
        };
        format!("law {name}({}): {body}\nproof {proof}", vars.join(", "))
    }

    /// A few tactics chosen without much thought: most of them do not apply.
    fn script(&mut self, vars: &[&str]) -> String {
        let mut out = String::new();
        if self.0.below(3) == 0 {
            out += &format!("induction {}\n ", self.pick(vars));
        }
        for _ in 0..1 + self.0.below(3) {
            let (a, b) = (self.pick(vars), self.pick(vars));
            out += &match self.0.below(6) {
                0 => format!("cases {a}\n "),
                1 => format!("split {a} = {b}\n "),
                2 => format!("split {a} >= {}\n ", self.0.below(3)),
                3 => format!("use fuzz({})\n ", vars.join(", ")),
                4 => format!("have {a} >= 0\n "),
                _ => "compute\n ".into(),
            };
        }
        let last = self.pick(&["auto", "exact", "absurd", "arith"]);
        // Nothing closes by itself: a case analysis needs its two or more branches.
        if out.contains("split") && self.0.below(2) == 0 {
            let close = self.pick(&["auto", "exact", "absurd", "arith"]);
            return format!("{}| yes: {last}\n | no: {close}", split_last(&out));
        }
        out + last
    }
}

/// The tactics up to the last `split`.
fn split_last(script: &str) -> String {
    let at = script.rfind("split").expect("checked by the caller");
    let end = script[at..].find('\n').map_or(script.len(), |i| at + i);
    format!("{}\n ", &script[..end])
}

#[derive(Clone, Copy, PartialEq)]
enum About {
    Anything,
    Derivations,
    Types,
    Records,
    Choices,
}

fn fuzz(seed: u64, count: usize, about: About) {
    let on_derivations = about == About::Derivations;
    let kernel_of = |source: &str| {
        check(source, Mode::Normal).map_err(|d| d[0].message.clone()).unwrap().kernel
    };
    let base = if matches!(about, About::Records | About::Choices) { RECORDS } else { PROGRAM };
    let kernel: Kernel = kernel_of(base);
    let mut writer = Writer(Random(seed));
    let (mut tried, mut proved) = (0, 0);
    while tried < count {
        let text = match about {
            About::Anything => writer.law("fuzz"),
            About::Derivations => writer.about_derivations("fuzz"),
            About::Types => writer.about_types("fuzz"),
            About::Records => writer.about_records("fuzz"),
            About::Choices => writer.about_choices("fuzz"),
        };
        // Some are ill-typed, for example `[] = []`.
        let Ok(program) = analyse(&format!("{base}{text}")) else { continue };
        tried += 1;
        let law = &program.laws[0];
        // The base program may lack `++` if this law is the first to use it.
        let fresh;
        let k = if program.preds.keys().all(|p| kernel.program().preds.contains_key(p)) {
            &kernel
        } else {
            let joined = match about {
                About::Records => "law joined(k, l): wides(k ++ l) = wides(k ++ l) proof auto",
                _ => {
                    "law use(k, l, f): len(k ++ l) + sizes(f ++ f) = sizes(f ++ f) + len(k ++ l) proof auto
law nats_of(k, l): nats(k ++ l) = nats(k ++ l) proof auto
law ints_of(k, l): ints(k ++ l) = ints(k ++ l) proof auto"
                }
            };
            fresh = kernel_of(&format!("{base}{joined}"));
            &fresh
        };
        let start = std::time::Instant::now();
        let proof = match &law.proof {
            _ if on_derivations => {
                search::induction(k, &law.statement, Measure::Derivation(0), false).ok()
            }
            LawProof::Script(script) => script::run(k, law, script).proof,
            _ => unreachable!("every law of this test has a proof"),
        };
        if start.elapsed().as_millis() > 500 {
            eprintln!("slow ({:?}): {text}", start.elapsed());
        }
        let Some(proof) = proof else { continue };
        k.clone().prove("fuzz", law.statement.clone(), &proof).expect("the kernel accepts it");
        proved += 1;
        let example = counterexample(&program, &law.statement);
        if let Some(c) = example {
            panic!("UNSOUND: {text}\nfalse for {}", c.show(&program, &law.statement));
        }
    }
    eprintln!("seed {seed}: {proved} proved out of {tried}");
    assert!(proved * 20 > tried, "the test proves too little to mean anything");
}

#[test]
fn fuzz_1() {
    fuzz(2026, 250, About::Anything);
}
#[test]
fn fuzz_2() {
    fuzz(12, 250, About::Anything);
}
#[test]
fn fuzz_3() {
    fuzz(28, 250, About::Anything);
}
#[test]
fn fuzz_4() {
    fuzz(777, 250, About::Anything);
}
#[test]
fn fuzz_derivations() {
    fuzz(5, 250, About::Derivations);
}
#[test]
fn fuzz_choices() {
    fuzz(7, 150, About::Choices);
}
#[test]
fn fuzz_records() {
    fuzz(53, 150, About::Records);
}
#[test]
fn fuzz_types() {
    fuzz(41, 120, About::Types);
}

// --- Prolog against the reference evaluator ---

fn prolog_term(t: &Term) -> String {
    match t {
        Term::Var(_) => unreachable!("values have no variables"),
        Term::Int(n) => n.to_string(),
        Term::Con(c, args) if c == CONS => {
            format!("'[|]'({},{})", prolog_term(&args[0]), prolog_term(&args[1]))
        }
        Term::Con(c, _) if c == NIL => "[]".into(),
        Term::Con(c, args) if args.is_empty() => c.to_lowercase(),
        Term::Con(c, args) => {
            let args: Vec<String> = args.iter().map(prolog_term).collect();
            format!("{}({})", c.to_lowercase(), args.join(","))
        }
    }
}

#[test]
fn prolog_agrees_with_the_evaluator() {
    if !swipl::available() {
        return;
    }
    let core = analyse(PROGRAM).unwrap();
    let evaluator = Evaluator::new(&core);
    let mut random = Random(99);
    let numbers = [-3, -1, 0, 1, 2, 3, 7];
    let inputs: BTreeSet<String> =
        core.preds.iter().filter(|(_, p)| p.kind == Kind::Input).map(|(n, _)| n.clone()).collect();
    let mut script = prolog::emit(&core) + "\n:- style_check(-singleton).\n";
    let mut expected = Vec::new();
    for _ in 0..150 {
        let mut sample = Gen { program: &core, numbers: &numbers, random: &mut random, size: 3 };
        let world = sample.world(&inputs, 2);
        let facts: Vec<String> = world
            .iter()
            .flat_map(|(p, ts)| ts.iter().map(move |t| (p, t)))
            .map(|(p, t)| {
                format!("{p}({})", t.iter().map(prolog_term).collect::<Vec<_>>().join(","))
            })
            .collect();
        for (name, pred) in core.preds.iter().filter(|(_, p)| p.kind != Kind::Append) {
            // In the promised direction, and backwards when it is finite.
            let listed = inputs.contains(name) || ["rank", "s", "q"].contains(&name.as_str());
            for backwards in [false, true] {
                if backwards && !listed {
                    continue;
                }
                let args: Vec<Option<Term>> = pred
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, v)| (i < pred.inputs() && !backwards).then(|| sample.value(&v.ty, 0)))
                    .collect();
                if backwards && name == "s" {
                    // Not listable: the negation waits for a value.
                    continue;
                }
                let mut tuples: Vec<String> = evaluator
                    .call(&world, name, &args)
                    .unwrap()
                    .iter()
                    .map(|t| t.iter().map(prolog_term).collect::<Vec<_>>().join(","))
                    .collect();
                tuples.sort();
                expected.push(tuples.join(";"));
                let quoted = format!("'h:{name}'");
                let name = if pred.kind == Kind::Type { &quoted } else { name };
                let given: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| a.as_ref().map_or(format!("X{i}"), prolog_term))
                    .collect();
                script += &format!(
                    ":- maplist(assertz, [{}]), findall(S, (G = {name}({}), call(G), G =.. [_|As], findall(A, (member(T, As), format(atom(A), '~W', [T, [ignore_ops(true), dotlists(false)]])), Bs), atomic_list_concat(Bs, ',', S)), L0), sort(L0, L), atomic_list_concat(L, ';', R), format('~w~n', [R]), {}.\n",
                    facts.join(","),
                    given.join(","),
                    inputs
                        .iter()
                        .map(|i| format!(
                            "retractall({i}({}))",
                            vec!["_"; core.preds[i].params.len()].join(",")
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
            }
        }
    }
    let answers = swipl::run(&script);
    let answers: Vec<&str> = answers.lines().collect();
    assert_eq!(answers.len(), expected.len());
    for (i, (got, want)) in answers.iter().zip(&expected).enumerate() {
        // Lists are compared without their notation.
        let plain = |s: &str| s.replace("'[|]'", "").replace(['[', ']', '(', ')', ',', '|'], " ");
        let words = |s: &str| plain(s).split_whitespace().map(String::from).collect::<Vec<_>>();
        assert_eq!(words(got), words(want), "query {i}: {got} instead of {want}");
    }
}

#[test]
fn queries_run_in_both_directions() {
    if !swipl::available() {
        return;
    }
    let source = include_str!("../examples/pricing.herbrand");
    for (query, answer) in [
        ("total([{ qty: 2, price: 10 }, { qty: 1, price: 3 }]) = t?", "t? = 23\n"),
        ("total([{ qty: q?, price: 10 }]) = 50", "q? = 5\n"),
        ("total([{ qty: q?, price: 10 }]) = 55", "no\n"),
        ("shipping(t?) = 0", "t? >= 50\n"),
        ("shipping(t?) = 5, t? > 47", "t? >= 48, t? <= 49\n"),
        ("shipping(60) = 5", "no\n"),
        ("shipping(60) = 0", "yes\n"),
        ("l?.qty = 3, total([l?]) = 9", "l? = { qty: 3, price: 3 }\n"),
        ("s? = [Vip, ..r?], r? = [Standard]", "s? = [Vip, Standard], r? = [Standard]\n"),
        (
            "a? ++ b? = [{ qty: 1, price: 2 }]",
            "a? = [], b? = [{ qty: 1, price: 2 }]\na? = [{ qty: 1, price: 2 }], b? = []\n",
        ),
    ] {
        let program = herbrand::query(source, query, 10).unwrap();
        assert_eq!(swipl::run(&program), answer, "{query}");
    }
}

#[test]
fn answers_satisfy_the_conditions_of_the_records() {
    if !swipl::available() {
        return;
    }
    let source = "type Percent = { n: Nat, valid: n <= 100 }
type Kind = Free | Paid | Gift
type Order = { kind: Kind, price: Nat, real: kind != Gift, free: price > 0 }
type Cart = { orders: [Order], some: orders != [] }
rule discount(price: Nat, rate: Percent): { amount: Nat, valid: amount <= price }?
| only: 100 * a = price * rate.n -> discount(price, rate) = { amount: a }
rule first(c: Cart): Kind?
| only: c.orders = [o, .._] -> first(c) = o.kind";
    for (query, answer) in [
        ("discount(200, { n: 10 }) = d?", "d? = { amount: 20 }\n"),
        ("discount(3, r?) = d?, r?.n > 50", "r? = { n: 100 }, d? = { amount: 3 }\n"),
        ("discount(3, r?).amount = 4", "no\n"),
        ("first({ orders: [{ kind: k?, price: 3 }] }) = Gift", "no\n"),
        (
            "first(c?) = Paid, c?.orders = [_]",
            "c? = { orders: [{ kind: Paid, price: _1 }] }, _1 >= 1\n",
        ),
    ] {
        let program = herbrand::query(source, query, 10).unwrap();
        assert_eq!(swipl::run(&program), answer, "{query}");
    }
}

#[test]
fn a_choice_with_a_value_is_an_answer() {
    if !swipl::available() {
        return;
    }
    let source = "type Percent = { n: Nat, valid: n <= 100 }
type Promo = Rate(Percent) | Amount(Nat) | None
rule cut(price: Nat, p: Promo): Nat?
| rate: 100 * d = price * r.n -> cut(price, Rate(r)) = d
| amount: a <= price -> cut(price, Amount(a)) = a
| none: cut(_, None) = 0
rule some(p: Promo)
| only: p != None -> some(p)";
    for (query, answer) in [
        ("cut(200, p?) = 20", "p? = Rate({ n: 10 })\np? = Amount(20)\n"),
        ("cut(5, Amount(9)) = d?", "no\n"),
        (
            "some(p?), p? != Amount(3), p? != Amount(4)",
            "p? != Amount(3), p? != None, p? != Amount(4), p?: Promo\n",
        ),
    ] {
        let program = herbrand::query(source, query, 10).unwrap();
        assert_eq!(swipl::run(&program), answer, "{query}");
    }
}

/// The clauses for several types are mixed, which is a warning of SWI-Prolog by default.
#[test]
fn a_query_works_with_several_types() {
    if !swipl::available() {
        return;
    }
    let source = "type A = X | Y
type B = Z | W
type P = { a: A, b: B }
type Q = { p: P }
rule f(a: A): B
| x: f(X) = Z
| y: f(Y) = W";
    for (query, answer) in [
        ("f(a?) = b?", "a? = X, b? = Z\na? = Y, b? = W\n"),
        ("q? = { p: { a: X, b: f(X) } }", "q? = { p: { a: X, b: Z } }\n"),
    ] {
        let program = herbrand::query(source, query, 10).unwrap();
        assert_eq!(swipl::run(&program), answer, "{query}");
    }
}

const NOTE: &str = "   (no example found)";

/// Prolog alone would print conditions that contradict each other as an answer.
#[test]
fn impossible_answers_are_not_printed() {
    if !swipl::available() {
        return;
    }
    let source = "type Kind = Food | Book | Other
rule same(k: Kind): Kind
| only: same(k) = k
rule len(l: [Int]): Nat
| none: len([]) = 0
| some: len([_, ..r]) = len(r) + 1";
    for (query, answer) in [
        ("x? < y?, y? < x?", "no\n"),
        ("x? < y?, y? < z?, z? < x?", "no\n"),
        ("2 * x? = 2 * y? + 1", "no\n"),
        ("x? * x? = 2", "no\n"),
        ("x? < y?", "x? <= y? + -1\n"),
        ("x? > 5000, x? < y?", "x? >= 5001, x? <= y? + -1, y? >= 5002\n"),
        ("k? != Food, k? != Other", "k? != Food, k? != Other\n"),
        ("k? != Food, k? != Other, k? != Book", "no\n"),
        ("a? != Food, a? != Other, b? != Book", "a? != Food, a? != Other, b? != Book\n"),
    ] {
        assert_eq!(swipl::run(&herbrand::query(source, query, 10).unwrap()), answer, "{query}");
    }
    // Neither an example nor a proof that there is none: the answer says so.
    let unknown =
        swipl::run(&herbrand::query(source, "x? * x? = 2 * y? * y?, x? > 0", 10).unwrap());
    assert!(unknown.trim_end().ends_with(NOTE), "{unknown}");
    // Every list is refused, and there is always a longer one.
    let endless = "len(l?) = n?, x? < y?, y? < x? + n? - n?";
    let endless = swipl::run(&herbrand::query(source, endless, 10).unwrap());
    assert!(endless == "no\n" || endless.starts_with("... stopped after 1000"), "{endless}");
}

/// A wrong `no` would hide an answer: random conditions, compared with a search in a box.
#[test]
fn random_conditions_are_judged_correctly() {
    if !swipl::available() {
        return;
    }
    let one = |seed: u64| {
        let mut rng = Random(seed * 7919 + 1);
        let boxed = seed.is_multiple_of(2);
        let mut conditions: Vec<(i64, i64, i64, i64, &str)> = Vec::new();
        for _ in 0..2 + rng.below(3) {
            let mut k = |n: usize| rng.below(2 * n + 1) as i64 - n as i64;
            let (a, b, c, d) = (k(3), k(3), if k(2) == 0 { k(1) } else { 0 }, k(12));
            conditions.push((a, b, c, d, ["=", "<", "<=", ">", ">=", "!="][rng.below(6)]));
        }
        let mut text: Vec<String> = conditions
            .iter()
            .map(|(a, b, c, d, op)| format!("{a} * x? + {b} * y? + {c} * x? * y? {op} {d}"))
            .collect();
        if boxed {
            text.push("x? >= -9, x? <= 9, y? >= -9, y? <= 9".into());
        }
        let query = text.join(", ");
        let size = if boxed { 9 } else { 60 };
        let holds = |x: i64, y: i64| {
            conditions.iter().all(|(a, b, c, d, op)| {
                let left = a * x + b * y + c * x * y;
                match *op {
                    "=" => left == *d,
                    "<" => left < *d,
                    "<=" => left <= *d,
                    ">" => left > *d,
                    ">=" => left >= *d,
                    _ => left != *d,
                }
            })
        };
        let exists = (-size..=size).any(|x| (-size..=size).any(|y| holds(x, y)));
        let answer = swipl::run(&herbrand::query("symbol S", &query, 10).unwrap());
        assert!(!answer.is_empty(), "{query}");
        assert!(!(exists && answer == "no\n"), "a wrong `no`: {query}");
        if boxed {
            assert_eq!(exists, answer != "no\n", "{query}: {answer}");
            assert!(!answer.contains(NOTE), "{query}: {answer}");
        }
        (answer == "no\n") as usize
    };
    let refused: usize = std::thread::scope(|s| {
        let one = &one;
        let threads: Vec<_> = (0..4)
            .map(|t| s.spawn(move || (0..15).map(|i| one(4 * i + t)).sum::<usize>()))
            .collect();
        threads.into_iter().map(|t| t.join().unwrap()).sum()
    });
    eprintln!("{refused} of 60 have no answer");
    assert!((5..55).contains(&refused), "the test is too easy: {refused}");
}

/// Answers a query when this `input`, the only one, has no rows.
fn no_rows(source: &str, input: &str, query: &str) -> String {
    let rules = herbrand::rules::Rules::new(source).unwrap();
    let rows: [herbrand::data::Row; 0] = [];
    rules.world([(input, &rows)]).unwrap().query(query, 10).unwrap()
}

#[test]
fn listing_a_rule_terminates() {
    if !swipl::available() {
        return;
    }
    // Without its input, `len` would list all lists before `known` is asked.
    let source = "type C = Red | Blue
input known(l: [C])
rule len(l: [C]): Int
| empty: len([]) = 0
| next: len([_, ..l]) = len(l) + 1
rule short(l: [C])
| only: len(l) = n, n < 3, known(l) -> short(l)
rule any(n: Int)
| only: short(l), len(l) = n -> any(n)";
    let program = no_rows(source, "known", "any(n?)");
    assert_eq!(swipl::run(&program), "no\n");
}

#[test]
fn names_of_the_prolog_system_are_safe() {
    if !swipl::available() {
        return;
    }
    let source = "type Op = Is | Mod | Dynamic | In | Table | Xor
input is(a: Op, b: Op)
rule member(a: Op, ls: [Op])
| here: member(a, [a, .._])
| next: member(a, ls) -> member(a, [_, ..ls])
rule format(x: Int): Op
| a: x < 0 -> format(x) = Mod
| b: x >= 0 -> format(x) = Is
rule mod(a: Op): Int
| a: not is(a, Mod) -> mod(a) = 1
| b: is(a, Mod) -> mod(a) = 2
rule atom(x: Op): Op
| a: x != Is -> atom(x) = Mod
| b: atom(Is) = Dynamic
rule call(x: Int): Int
| a: call(x) = x + 1";
    check(source, Mode::Normal).map_err(|d| d[0].message.clone()).unwrap();
    for (query, answer) in [
        ("member(a?, [Mod, In])", "a? = Mod\na? = In\n"),
        ("format(3) = x?, mod(Is) = y?, call(1) = z?", "x? = Is, y? = 1, z? = 2\n"),
        ("atom(z?) = w?", "w? = Mod, z? != Is\nz? = Is, w? = Dynamic\n"),
        // A negation never guesses: it waits for a value.
        ("mod(a?) = 1", "not is(a?, Mod)\n"),
    ] {
        assert_eq!(swipl::run(&no_rows(source, "is", query)), answer, "{query}");
    }
}

/// The solver against a list of every value. What it refutes must have no solution, and the
/// kernel must accept its certificate. With cases, it finds everything
/// here; without, it may miss something, but not often.
#[test]
fn arithmetic_agrees_with_enumeration() {
    use herbrand::kernel::arith::is_absurd;
    let (mut without, mut refuted) = (0, [0, 0]);
    for seed in 0..3_000 {
        let mut rng = Random(seed * 7919 + 1);
        let unknowns = 2 + rng.below(2);
        let int = |n: i128| Expr::Term(Term::Int(n));
        let var = |v| Expr::Term(Term::Var(v));
        let bin = |op, a, b| Expr::Bin(op, Box::new(a), Box::new(b));
        // Each unknown is between 0 and 4.
        let mut facts: Vec<Lit> = (0..unknowns)
            .flat_map(|v| [Lit::Cmp(Cmp::Ge, var(v), int(0)), Lit::Cmp(Cmp::Le, var(v), int(4))])
            .collect();
        for _ in 0..1 + rng.below(3) {
            let sum = (0..unknowns).fold(int(0), |sum, v| {
                bin(Arith::Add, sum, bin(Arith::Mul, int(rng.below(13) as i128 - 6), var(v)))
            });
            let op = [Cmp::Eq, Cmp::Ne, Cmp::Lt, Cmp::Le, Cmp::Gt, Cmp::Ge][rng.below(6)];
            facts.push(Lit::Cmp(op, sum, int(rng.below(25) as i128 - 12)));
        }
        let solution = (0..5i128.pow(unknowns as u32)).find(|n| {
            let values: Vec<i128> = (0..unknowns).map(|v| n / 5i128.pow(v as u32) % 5).collect();
            facts.iter().all(|f| holds(f, &values))
        });
        let found = [herbrand::linear::absurd(&facts), herbrand::linear::absurd_hard(&facts)];
        for (c, refuted) in found.iter().zip(&mut refuted) {
            if let Some(c) = c {
                assert!(solution.is_none(), "seed {seed} has a solution");
                assert!(is_absurd(&facts, None, c), "seed {seed}: wrong certificate");
                *refuted += 1;
            }
        }
        without += usize::from(solution.is_none());
    }
    eprintln!("{refuted:?} refuted out of {without} without solution");
    assert_eq!(refuted[1], without);
    assert!(refuted[0] * 100 >= without * 90);
}

/// Products: whatever the solver writes, the kernel must accept it, and a small value of the
/// unknowns must not contradict it.
#[test]
fn products_have_correct_certificates() {
    use herbrand::kernel::arith::is_absurd;
    let one = |seed: u64| {
        let mut rng = Random(seed * 7919 + 1);
        let bin = |op, a, b| Expr::Bin(op, Box::new(a), Box::new(b));
        let mut facts = Vec::new();
        for _ in 0..2 + rng.below(3) {
            let mut sum = Expr::Term(Term::Int(rng.below(7) as i128 - 3));
            for _ in 0..1 + rng.below(3) {
                let factor = Expr::Term(Term::Int(rng.below(7) as i128 - 3));
                let product = (0..[1, 1, 2, 2, 2, 3][rng.below(6)])
                    .fold(factor, |p, _| bin(Arith::Mul, p, Expr::Term(Term::Var(rng.below(3)))));
                sum = bin(Arith::Add, sum, product);
            }
            let op = [Cmp::Eq, Cmp::Ne, Cmp::Lt, Cmp::Le, Cmp::Gt, Cmp::Ge][rng.below(6)];
            facts.push(Lit::Cmp(op, sum, Expr::Term(Term::Int(0))));
        }
        let Some(c) = herbrand::linear::absurd_hard(&facts) else { return false };
        assert!(is_absurd(&facts, None, &c), "seed {seed}: wrong certificate");
        let solution = (0..11usize.pow(3)).find(|n| {
            let values = [n % 11, n / 11 % 11, n / 121].map(|v| v as i128 - 5);
            facts.iter().all(|f| holds(f, &values))
        });
        assert_eq!(solution, None, "seed {seed} has a solution");
        true
    };
    let refuted: usize = std::thread::scope(|scope| {
        let parts = (0..4).map(|part| {
            scope.spawn(move || (part..400).step_by(4).filter(|seed| one(*seed)).count())
        });
        let parts: Vec<_> = parts.collect();
        parts.into_iter().map(|p| p.join().unwrap()).sum()
    });
    eprintln!("{refuted} refuted");
    assert!(refuted > 70, "{refuted}");
}

fn value(e: &Expr, values: &[i128]) -> i128 {
    match e {
        Expr::Term(Term::Int(n)) => *n,
        Expr::Term(Term::Var(v)) => values[*v],
        Expr::Bin(op, a, b) => {
            let (a, b) = (value(a, values), value(b, values));
            match op {
                Arith::Add => a + b,
                Arith::Sub => a - b,
                Arith::Mul => a * b,
            }
        }
        _ => unreachable!("only numbers here"),
    }
}

fn holds(l: &Lit, values: &[i128]) -> bool {
    let Lit::Cmp(op, a, b) = l else { unreachable!("only comparisons here") };
    let (a, b) = (value(a, values), value(b, values));
    match op {
        Cmp::Eq => a == b,
        Cmp::Ne => a != b,
        Cmp::Lt => a < b,
        Cmp::Le => a <= b,
        Cmp::Gt => a > b,
        Cmp::Ge => a >= b,
    }
}
