//! Finds arithmetic certificates: see [`System::refute`]. Not trusted: the kernel checks each of them.

mod equations;
mod fraction;
mod simplex;
mod tree;

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::BTreeSet;

use crate::core::{Arith, Cmp, Expr, Lit};
use crate::kernel::Evidence;
use crate::kernel::arith::{
    Certificate, Constraint, Monomial, Part, Poly, Split, Used, around, constraint, product, sides,
    square, times,
};

use simplex::{Answer, Table, Work};
use tree::{Branches, Tree};

/// Times that the solution in fractions is excluded, before giving up.
const MAX_CUTS: usize = 10;

/// The same, once the constraints are separated into cases.
const MAX_CUTS_IN_CASE: usize = 2;

/// Separations into cases, in the whole search.
const MAX_CASES: usize = 200;

/// The same, with products: there are many more constraints.
const MAX_CASES_WITH_PRODUCTS: usize = 20;

/// Numbers computed by the simplex method in one search: a fraction of a second.
const MAX_WORK: usize = 1_000_000;

/// Facts `a != b` whose two sides are tried before multiplying.
const MAX_UNEQUAL: usize = 3;

/// Products of constraints added to the hypotheses, for each of the two sorts.
const MAX_PRODUCTS: usize = 40;

/// The same, when everything is multiplied.
const MAX_ALL_PRODUCTS: usize = 250;

/// A constraint, and how it was obtained.
#[derive(Clone)]
struct Known {
    constraint: Constraint,
    part: Part,
}

fn known((used, l): (Used, &Lit)) -> Option<Known> {
    Some(Known { constraint: constraint(l)?, part: times(used, 1) })
}

/// Shows that the literals have no solution: quickly, or giving up.
fn refute(lits: &[(Used, &Lit)]) -> Option<Certificate> {
    let mut known: Vec<Known> = lits.iter().cloned().filter_map(known).collect();
    let found = eliminate(&known).or_else(|| {
        // Products cost more: only when there are some, and nothing else works.
        let before = known.len();
        multiply(&mut known);
        if known.len() > before { eliminate(&known) } else { None }
    });
    found.map(Tree::finish)
}

#[derive(Clone, Copy)]
enum Products {
    /// Those that are about products that already appear.
    Useful,
    /// Also each pair of facts or squares.
    Pairs,
    /// Also the facts with all the squares, and the equalities with the unknowns.
    More,
}

/// The same, trying much more: cases, squares, and all the products.
fn refute_hard(lits: &[(Used, &Lit)]) -> Option<Certificate> {
    let mut facts: Vec<Known> = lits.iter().cloned().filter_map(known).collect();
    let unequal = lits.iter().filter_map(|(used, l)| {
        let [low, high] = sides(l)?;
        Some(Unequal { used: used.clone(), low, high })
    });
    let unequal: Vec<Unequal> = unequal.collect();
    let search = |known: &[Known], unequal: &[Unequal], next, cases: usize| {
        let limits = Limits { cases: cases.into(), work: MAX_WORK.into() };
        System::new(known, next).refute(unequal, &limits)
    };
    if let Some(found) = search(&facts, &unequal, 0, MAX_CASES) {
        return Some(found.finish());
    }
    let polys = facts.iter().map(|k| &k.constraint.poly);
    let mut polys = polys.chain(unequal.iter().map(|u| &u.low.poly));
    if !polys.any(|p| p.terms().any(|(m, _)| m.len() > 1)) {
        return None;
    }
    let (mut squares, mut others) = squares(lits, &facts);
    // `2 * x >= 1` gives better products once it is `x >= 1`.
    let mut lines = Vec::new();
    for known in [&mut facts, &mut squares, &mut others].into_iter().flatten() {
        let rounded = known.constraint.rounded()?;
        if rounded.poly != known.constraint.poly {
            let part = times(Used::Line(lines.len()), 1);
            let before = std::mem::replace(known, Known { constraint: rounded, part });
            lines.push((lines.len(), vec![before.part]));
        }
    }
    let with_products = |facts: &[Known], next, products| {
        let mut known = [facts, &squares].concat();
        let first = known.len();
        known.extend_from_slice(&others);
        multiply(&mut known);
        match products {
            Products::Useful => {}
            Products::Pairs => multiply_all(&mut known, 0, first),
            Products::More => {
                multiply_equalities(&mut known, facts.len());
                multiply_all(&mut known, facts.len(), first);
            }
        }
        search(&known, &unequal, next, MAX_CASES_WITH_PRODUCTS)
    };
    let next = lines.len();
    let mut found = with_products(&facts, next, Products::Useful);
    // More products also means a longer search, which can give up before the end.
    for products in [Products::Pairs, Products::More] {
        found = found.or_else(|| with_products(&facts, next, products));
    }
    // A product does not know on which side of `a != b` it is, so the cases come before.
    let first = &unequal[..unequal.len().min(MAX_UNEQUAL)];
    for products in [Products::Pairs, Products::More] {
        if found.is_none() && !first.is_empty() {
            let refute = |known: &[Known], next| with_products(known, next, products);
            found = on_each_side(&facts, first, next, &refute);
        }
    }
    Some(found?.after(lines).finish())
}

/// A fact `a != b`, and what it says on each side.
struct Unequal {
    used: Used,
    low: Constraint,
    high: Constraint,
}

/// Refutes each combination of the sides. `next` is the number of the next line.
fn on_each_side(
    known: &[Known],
    unequal: &[Unequal],
    next: usize,
    refute: &dyn Fn(&[Known], usize) -> Option<Tree>,
) -> Option<Tree> {
    let [first, rest @ ..] = unequal else { return refute(known, next) };
    let side = |constraint: &Constraint| {
        let part = times(Used::Line(next), 1);
        let more = [Known { constraint: constraint.clone(), part }];
        on_each_side(&[&more, known].concat(), rest, next + 1, refute)
    };
    let low = side(&first.low)?;
    if !low.uses(next) {
        return Some(low);
    }
    let high = side(&first.high)?;
    let split = Split::Unequal(first.used.clone());
    Some(Tree::cases(vec![], Branches { line: next, split, low, high }))
}

/// Squares that may help. The first ones are worth multiplying: those that are written, `x * x`
/// when `x` is in a product, and `(x - y) * (x - y)` or `(x + y) * (x + y)` when `x * y` appears.
///
/// The others compare `x * x` with `x`: `(2 * x - 1) * (2 * x - 1) >= 0` is `x * x >= x`. And
/// when a fact contains `a * x * x + b * x`, the square of `2 * a * x + b` gives its least value.
fn squares(lits: &[(Used, &Lit)], known: &[Known]) -> (Vec<Known>, Vec<Known>) {
    fn written(e: &Expr, out: &mut BTreeSet<Poly>) {
        if let Expr::Bin(op, a, b) = e {
            written(a, out);
            written(b, out);
            if *op == Arith::Mul
                && let (Some(a), Some(b)) = (Poly::of(a), Poly::of(b))
                && a == b
            {
                out.insert(a);
            }
        }
    }
    let mut roots = BTreeSet::new();
    for (_, l) in lits {
        if let Lit::Cmp(_, a, b) = l {
            written(a, &mut roots);
            written(b, &mut roots);
        }
    }
    let mut others = BTreeSet::new();
    for p in known.iter().map(|k| &k.constraint.poly) {
        let factor = |m: Monomial| p.terms().find(|(n, _)| **n == m).map_or(0, |(_, k)| k);
        for x in p.vars() {
            let (a, b) = (factor(vec![x, x]), factor(vec![x]));
            if let Some(twice) = a.checked_mul(2).filter(|a| *a != 0 && b != 0) {
                others.extend(Poly::constant(b).add_scaled(&Poly::monomial(&vec![x]), twice));
            }
        }
    }
    for (m, _) in known.iter().flat_map(|k| k.constraint.poly.terms()) {
        if m.len() == 2 && m[0] != m[1] {
            let [x, y] = [0, 1].map(|i| Poly::monomial(&vec![m[i]]));
            roots.extend([1, -1].into_iter().filter_map(|k| x.clone().add_scaled(&y, k)));
        } else if m.len() > 1 && m.chunks(2).all(|c| c.len() == 2 && c[0] == c[1]) {
            roots.insert(Poly::monomial(&m.iter().copied().step_by(2).collect()));
        }
        for x in m.iter().filter(|_| m.len() > 1).map(|x| Poly::monomial(&vec![*x])) {
            for (by, number) in [(2, 1), (2, -1), (1, 1), (1, -1)] {
                others.extend(Poly::constant(number).add_scaled(&x, by));
            }
            roots.insert(x);
        }
    }
    let squared = |roots: BTreeSet<Poly>| {
        let roots = roots.into_iter().filter(|r| r.as_constant().is_none());
        let known = |root: Poly| {
            Some(Known { constraint: square(&root)?, part: times(Used::Square(root), 1) })
        };
        roots.filter_map(known).collect()
    };
    (squared(roots), squared(others))
}

/// Adds the product of each equality, among the facts, by each unknown.
fn multiply_equalities(known: &mut Vec<Known>, facts: usize) {
    let vars: BTreeSet<usize> = known.iter().flat_map(|k| k.constraint.poly.vars()).collect();
    for i in (0..facts).filter(|i| known[*i].constraint.equality).collect::<Vec<_>>() {
        for by in vars.iter().map(|x| Poly::monomial(&vec![*x])) {
            let Some(poly) = known[i].constraint.poly.times(&by) else { continue };
            let part = Part { product: known[i].part.product.clone(), by };
            known.push(Known { constraint: Constraint { poly, equality: true }, part });
        }
    }
}

/// Adds the product of each pair among the first ones, and of each fact with everything. The
/// facts come first.
fn multiply_all(known: &mut Vec<Known>, facts: usize, first: usize) {
    let all = known.len();
    let limit = all + MAX_ALL_PRODUCTS;
    let mut seen: BTreeSet<Poly> = known.iter().map(|k| k.constraint.poly.clone()).collect();
    for i in 0..first {
        for j in i..if i < facts { all } else { first } {
            if known.len() >= limit {
                return;
            }
            let both = [known[i].constraint.clone(), known[j].constraint.clone()];
            let Some(constraint) = product(&both) else { continue };
            if constraint.poly.as_constant().is_none() && seen.insert(constraint.poly.clone()) {
                let parts = [&known[i].part, &known[j].part];
                // Only an equality is multiplied by an unknown, and the product is then one too.
                let Some(by) = parts[0].by.times(&parts[1].by) else { continue };
                let part = Part { product: parts.map(|p| &*p.product).concat(), by };
                known.push(Known { constraint, part });
            }
        }
    }
}

/// Adds products of the constraints, when they say something about the products
/// of unknowns that already appear.
fn multiply(known: &mut Vec<Known>) {
    fn nonlinear(p: &Poly) -> impl Iterator<Item = &Monomial> {
        p.terms().map(|(m, _)| m).filter(|m| m.len() > 1)
    }
    let mut met: BTreeSet<Monomial> =
        known.iter().flat_map(|k| nonlinear(&k.constraint.poly)).cloned().collect();
    if met.is_empty() {
        return;
    }
    let degree = met.iter().map(Vec::len).max().unwrap_or(0);
    let base = known.len();
    // An equality `x = e` says what `x * y` is, for each `x * y` that appears.
    let mut done: BTreeSet<(usize, Monomial)> = BTreeSet::new();
    let mut todo: Vec<Monomial> = met.iter().cloned().collect();
    while let Some(m) = todo.pop() {
        for i in 0..base {
            if !known[i].constraint.equality {
                continue;
            }
            for x in known[i].constraint.poly.vars() {
                let Some(at) = m.iter().position(|y| *y == x) else { continue };
                let mut rest = m.clone();
                rest.remove(at);
                let by = Poly::monomial(&rest);
                let Some(poly) = known[i].constraint.poly.times(&by) else { continue };
                let small = poly.terms().all(|(m, _)| m.len() <= degree);
                if !small || known.len() >= base + MAX_PRODUCTS || !done.insert((i, rest)) {
                    continue;
                }
                let new = nonlinear(&poly).filter(|m| met.insert((*m).clone()));
                todo.extend(new.cloned());
                let part = Part { product: known[i].part.product.clone(), by };
                known.push(Known { constraint: Constraint { poly, equality: true }, part });
            }
        }
    }
    // Two inequalities. The second round gives products of three.
    let limit = known.len() + MAX_PRODUCTS;
    // The other unknowns could only give products that do not appear.
    let vars: BTreeSet<usize> = met.iter().flatten().copied().collect();
    let mut seen: Vec<Poly> = Vec::new();
    let mut first: Vec<usize> = Vec::new();
    for (i, Known { constraint, .. }) in known[..base].iter().enumerate() {
        let some = constraint.poly.vars();
        let related = !some.is_empty() && some.is_subset(&vars);
        if related && !constraint.equality && !seen.contains(&constraint.poly) {
            seen.push(constraint.poly.clone());
            first.push(i);
        }
    }
    let second = first.clone();
    for _ in 1..degree.min(3) {
        let from = known.len();
        for (n, i) in first.iter().enumerate() {
            // In the first round, each pair is met twice.
            let others = if first == second { &second[n..] } else { &second[..] };
            for j in others {
                if known.len() >= limit {
                    return;
                }
                let both = [known[*i].constraint.clone(), known[*j].constraint.clone()];
                let Some(constraint) = product(&both) else { continue };
                let products: Vec<&Monomial> = nonlinear(&constraint.poly).collect();
                let useful = !products.is_empty()
                    && products.iter().all(|m| met.iter().any(|n| divides(m, n)));
                if !useful {
                    continue;
                }
                let mut used = known[*i].part.product.clone();
                used.extend_from_slice(&known[*j].part.product);
                let part = Part { product: used, by: Poly::constant(1) };
                known.push(Known { constraint, part });
            }
        }
        first = (from..known.len()).collect();
    }
}

/// Is `n` a multiple of `m`? Both are sorted.
fn divides(m: &Monomial, n: &Monomial) -> bool {
    let mut left = n.iter();
    m.iter().all(|x| left.any(|y| x == y))
}

/// What is left for a search.
struct Limits {
    cases: Cell<usize>,
    work: Work,
}

/// The constraints, and the lines written from them.
#[derive(Clone)]
struct System<'a> {
    known: &'a [Known],
    /// With their numbers.
    lines: Vec<(usize, Vec<Part>)>,
    next: usize,
    /// What the solver works on: first one for each `known`, then some lines.
    constraints: Vec<(Cow<'a, Constraint>, Origin)>,
}

#[derive(Clone, Copy)]
enum Origin {
    Known(usize),
    Line(usize),
}

impl<'a> System<'a> {
    fn new(known: &'a [Known], next: usize) -> System<'a> {
        let all = known.iter().enumerate();
        let constraints =
            all.map(|(i, k)| (Cow::Borrowed(&k.constraint), Origin::Known(i))).collect();
        System { known, lines: vec![], next, constraints }
    }

    /// Adds the line that sums these constraints, and says whether it is absurd.
    fn add(&mut self, sum: &[(usize, i128)]) -> Option<bool> {
        let mut parts = Vec::new();
        let mut total = Constraint { poly: Poly::default(), equality: true };
        for (i, k) in sum {
            let (c, origin) = &self.constraints[*i];
            parts.push(match origin {
                Origin::Known(i) => {
                    let Part { product, by } = &self.known[*i].part;
                    let by = Poly::default().add_scaled(by, *k)?;
                    Part { product: product.clone(), by }
                }
                Origin::Line(i) => times(Used::Line(*i), *k),
            });
            total.poly = total.poly.add_scaled(&c.poly, *k)?;
            total.equality &= c.equality;
        }
        let rounded = total.rounded()?;
        let absurd = rounded.is_absurd();
        self.constraints.push((Cow::Owned(rounded), Origin::Line(self.next)));
        self.lines.push((self.next, parts));
        self.next += 1;
        Some(absurd)
    }

    fn finish(self) -> Option<Tree> {
        Some(Tree::end(self.lines))
    }

    /// Shows that the constraints have no solution in integers.
    ///
    /// The simplex method says whether they have one in fractions. If the one it finds is not
    /// made of integers, the equations are tried alone: see [`equations`]. Then, some sums of the
    /// constraints can be rounded, which excludes this solution (the cuts of Gomory), and the
    /// search starts again with them.
    ///
    /// Then, if `limits` allow cases: one unknown is below the solution, or above.
    /// A fact `a != b` also gives two cases, when the solution says that `a = b`.
    fn refute(mut self, unequal: &[Unequal], limits: &Limits) -> Option<Tree> {
        // What can be rounded alone is the cheapest to use.
        for (i, Known { constraint: c, .. }) in self.known.iter().enumerate() {
            let common = c.common()?;
            let useful = c.is_absurd() || common > 1 && c.poly.number() % common != 0;
            if useful && self.add(&[(i, 1)])? {
                return self.finish();
            }
        }
        let constraints: Vec<&Constraint> = self.constraints.iter().map(|(c, _)| &**c).collect();
        let mut table = Table::new(&constraints, unequal.iter().map(|u| &u.low.poly))?;
        if let Answer::Cuts(_) = table.solve(&limits.work)?
            && let Some(sum) = equations::solve(self.known.iter().map(|k| &k.constraint))
        {
            return if self.add(&sum)? { self.finish() } else { None };
        }
        self.search(table, unequal, limits, MAX_CUTS)
    }

    fn search(
        mut self,
        mut table: Table,
        unequal: &[Unequal],
        limits: &Limits,
        cuts: usize,
    ) -> Option<Tree> {
        for round in 0.. {
            let last = round >= cuts;
            match table.solve(&limits.work)? {
                Answer::Impossible(sum) => {
                    return if self.add(&sum)? { self.finish() } else { None };
                }
                Answer::Cuts(sums) if !last && !sums.is_empty() => {
                    for sum in &sums {
                        if self.add(sum)? {
                            return self.finish();
                        }
                        table.add(&self.constraints.last()?.0)?;
                    }
                }
                _ => break,
            }
        }
        limits.cases.set(limits.cases.get().checked_sub(1)?);
        let (split, [low, high]) = match table.broken() {
            Some((unknown, below)) => {
                let p = Poly::monomial(unknown).add_scaled(&Poly::constant(below), -1)?;
                let sides = around(&p)?;
                (Split::Integer(p), sides)
            }
            None => {
                let equal = |u: &&Unequal| {
                    // `low` is `a - b + 1 <= 0`.
                    table.value(&u.low.poly).is_some_and(|v| (v.top, v.bottom) == (1, 1))
                };
                let u = unequal.iter().find(equal)?;
                (Split::Unequal(u.used.clone()), [u.low.clone(), u.high.clone()])
            }
        };
        let line = self.next;
        let side = |constraint: Constraint| {
            let mut table = table.clone();
            table.add(&constraint)?;
            let mut constraints = self.constraints.clone();
            constraints.push((Cow::Owned(constraint), Origin::Line(line)));
            System { known: self.known, lines: vec![], next: line + 1, constraints }.search(
                table,
                unequal,
                limits,
                MAX_CUTS_IN_CASE,
            )
        };
        let low = side(low)?;
        if !low.uses(line) {
            return Some(low.after(self.lines));
        }
        let high = side(high)?;
        Some(Tree::cases(self.lines, Branches { line, split, low, high }))
    }
}

/// Without cases: cheap enough to be tried everywhere.
fn eliminate(known: &[Known]) -> Option<Tree> {
    System::new(known, 0).refute(&[], &Limits { cases: 0.into(), work: MAX_WORK.into() })
}

fn numbered(hyps: &[Lit]) -> impl Iterator<Item = (Used, &Lit)> {
    hyps.iter().enumerate().map(|(i, h)| (Used::Hyp(i), h))
}

/// The same as [`absurd`], without products: cheap enough to ask about each case of a rule.
pub fn impossible(hyps: &[Lit]) -> Option<Certificate> {
    eliminate(&numbered(hyps).filter_map(known).collect::<Vec<_>>()).map(Tree::finish)
}

/// Shows a comparison from the equalities of the hypotheses only.
pub fn equal(hyps: &[Lit], goal: &Lit) -> Option<Evidence> {
    let equalities = numbered(hyps).filter(|(_, l)| matches!(l, Lit::Cmp(Cmp::Eq, ..)));
    show(&equalities.collect::<Vec<_>>(), goal, &refute)
}

/// Shows a comparison without reasoning: a hypothesis says the same thing, perhaps in another
/// order, or it is about known numbers. `expand` replaces the names by their values.
pub fn stated(hyps: &[Lit], goal: &Lit, expand: &dyn Fn(Poly) -> Option<Poly>) -> Option<Evidence> {
    let mut used: Vec<(Used, &Lit)> =
        numbered(hyps).filter(|(_, l)| matches!(l, Lit::Cmp(Cmp::Eq, ..))).collect();
    if let Some(wanted) = constraint(goal) {
        let value = expand(wanted.poly)?;
        if let Some(n) = value.as_constant() {
            // Facts that contradict each other do not count.
            if n > 0 || wanted.equality && n != 0 {
                return None;
            }
        } else {
            let opposite = Poly::default().add_scaled(&value, -1)?;
            let same = |l: &Lit| {
                constraint(l).filter(|c| c.equality == wanted.equality).is_some_and(|c| {
                    let found = expand(c.poly);
                    found.as_ref() == Some(&value)
                        || wanted.equality && found.as_ref() == Some(&opposite)
                })
            };
            let hyp = numbered(hyps).find(|(_, l)| same(l))?;
            if !wanted.equality {
                used.push(hyp);
            }
        }
    }
    show(&used, goal, &refute)
}

/// Shows that the hypotheses cannot hold together.
pub fn absurd(hyps: &[Lit]) -> Option<Certificate> {
    refute(&numbered(hyps).collect::<Vec<_>>())
}

/// Shows that a comparison follows from the hypotheses.
pub fn entails(hyps: &[Lit], goal: &Lit) -> Option<Evidence> {
    show(&numbered(hyps).collect::<Vec<_>>(), goal, &refute)
}

/// The same as [`absurd`], with everything the solver knows: for a tactic, not for a search.
pub fn absurd_hard(hyps: &[Lit]) -> Option<Certificate> {
    refute_hard(&numbered(hyps).collect::<Vec<_>>())
}

/// The same as [`entails`], with everything the solver knows.
pub fn entails_hard(hyps: &[Lit], goal: &Lit) -> Option<Evidence> {
    let hyps: Vec<_> = numbered(hyps).collect();
    show(&hyps, goal, &refute).or_else(|| show(&hyps, goal, &refute_hard))
}

type Refute<'a> = &'a dyn Fn(&[(Used, &Lit)]) -> Option<Certificate>;

fn show(hyps: &[(Used, &Lit)], goal: &Lit, refute: Refute) -> Option<Evidence> {
    let Lit::Cmp(op, a, b) = goal else { return None };
    let opposite = if *op == Cmp::Eq { vec![Cmp::Lt, Cmp::Gt] } else { vec![op.negated()] };
    let certificates = opposite.into_iter().map(|op| {
        let assumed = Lit::Cmp(op, a.clone(), b.clone());
        refute(&hyps.iter().cloned().chain([(Used::Assumed, &assumed)]).collect::<Vec<_>>())
    });
    certificates.collect::<Option<_>>().map(Evidence::Arithmetic)
}
