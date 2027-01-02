//! Looks for proofs. Not trusted: a mistake here can only lose a proof.
//!
//! The search repeats three things until the goal is reached: draw the
//! immediate consequences, try to establish the goal from the cases of the
//! relations, then reason by cases. Reasoning by cases never loses information,
//! so no choice is ever undone at this level.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use crate::core::*;
use crate::kernel::arith::{Poly, Used, times};
use crate::kernel::*;
use crate::linear;
use crate::statics::{measures, recursive};

/// Total number of steps for one attempt, tries included.
pub(crate) const BUDGET: usize = 2_000;
/// Consequences drawn between two case analyses.
const MAX_CONSEQUENCES: usize = 60;
/// Theorems applied to values named by theorems, themselves applied to...
const MAX_GENERATION: usize = 4;
/// Ways to recognise the premises of one theorem.
const MAX_MATCHES: usize = 500;
/// Nested uses of the cases of a relation to reach one goal.
const MAX_DEPTH: usize = 6;

/// Variables from this number on are placeholders to be found.
pub(crate) const HOLE: usize = 1 << 40;

/// Where a search stopped.
#[derive(Debug, Clone)]
pub struct Stuck {
    /// The first situation in which nothing more could be tried.
    pub sequent: Sequent,
    pub out_of_budget: bool,
}

/// Looks for a proof without the admitted laws first, so that a law depends on
/// them only when it has to.
pub fn prove(kernel: &Kernel, statement: &Statement) -> Result<Proof, Box<Stuck>> {
    without_admitted_first(kernel, |admitted| prove_with(kernel, statement, admitted))
}

/// Proves that a function has at most one result when this follows from the same promise of the
/// functions that it calls: only its own cases are opened. Otherwise [`prove`] opens the calls of
/// the calls first, and a long chain of simple rules takes minutes.
pub fn compose(
    kernel: &Kernel,
    function: &str,
    statement: &Statement,
) -> Result<Proof, Box<Stuck>> {
    let start = kernel.start(statement);
    let run = |induction: Option<usize>| {
        attempt(kernel, false, &start, |search| {
            search.opened = Some(function.into());
            match induction {
                Some(v) => search.induction(&start, statement, on_value(statement, v)),
                None => search.solve(start.clone(), State::default()),
            }
        })
    };
    let mut result = run(None);
    if recursive(kernel.program()).contains(function) {
        for (v, var) in statement.vars.iter().enumerate() {
            if result.is_err() && kernel.program().is_inductive(&var.ty) {
                result = run(Some(v));
            }
        }
    }
    result
}

/// The same from a point inside a proof, without a new induction.
pub fn finish(kernel: &Kernel, sequent: &Sequent) -> Result<Proof, Box<Stuck>> {
    without_admitted_first(kernel, |admitted| {
        attempt(kernel, admitted, sequent, |search| search.solve(sequent.clone(), State::default()))
    })
}

/// Induction on this measure, then the search.
pub fn induction(
    kernel: &Kernel,
    statement: &Statement,
    measure: Measure,
    admitted: bool,
) -> Result<Proof, Box<Stuck>> {
    let start = kernel.start(statement);
    attempt(kernel, admitted, &start, |search| search.induction(&start, statement, measure))
}

fn without_admitted_first(
    kernel: &Kernel,
    run: impl Fn(bool) -> Result<Proof, Box<Stuck>>,
) -> Result<Proof, Box<Stuck>> {
    let any_admitted = kernel.theorems().any(|(_, t)| !t.admitted().is_empty());
    match run(false) {
        Err(_) if any_admitted => run(true),
        result => result,
    }
}

fn attempt(
    kernel: &Kernel,
    admitted: bool,
    start: &Sequent,
    run: impl Fn(&mut Search) -> Option<Proof>,
) -> Result<Proof, Box<Stuck>> {
    let mut search = Search::new(kernel, admitted);
    run(&mut search).ok_or_else(|| {
        Box::new(Stuck {
            out_of_budget: search.budget == 0,
            sequent: search.stuck.unwrap_or_else(|| start.clone()),
        })
    })
}

/// The measure of an induction on this variable.
pub fn on_value(statement: &Statement, v: usize) -> Measure {
    if statement.vars[v].ty.is_integer() { Measure::Int(v) } else { Measure::Data(v) }
}

fn prove_with(kernel: &Kernel, statement: &Statement, admitted: bool) -> Result<Proof, Box<Stuck>> {
    let start = kernel.start(statement);
    let mut result =
        attempt(kernel, admitted, &start, |search| search.solve(start.clone(), State::default()));
    for (v, var) in statement.vars.iter().enumerate() {
        if result.is_err() && kernel.program().is_inductive(&var.ty) {
            result = induction(kernel, statement, on_value(statement, v), admitted);
        }
    }
    // For a function, induction on its argument already does the same.
    let recursive = recursive(kernel.program());
    let relation = |p: &String| kernel.program().preds[p].promise == Promise::None;
    for (i, h) in statement.hyps.iter().enumerate() {
        if result.is_err()
            && let Lit::Atom(p, _) = h
            && recursive.contains(p)
            && relation(p)
        {
            result = induction(kernel, statement, Measure::Derivation(i), admitted).or(result);
        }
    }
    result
}

/// What one branch of the search remembers.
#[derive(Clone, Default)]
struct State {
    /// Hypotheses already analysed.
    done: HashSet<usize>,
    consequences: usize,
    /// How many theorems in a row led to each value that has a name.
    generation: HashMap<usize, usize>,
    /// How many case analyses of each sort are above this point.
    unfolded: usize,
    unfolded_recursive: usize,
    split: usize,
    cases: usize,
    unequal: usize,
}

/// Steps with a single result, applied one after the other.
#[derive(Clone)]
pub(crate) struct Line {
    pub sequent: Sequent,
    pub steps: Vec<Step>,
}

/// A case analysis that would help, after some preparation.
struct Idea {
    line: Vec<Step>,
    step: Step,
}

/// What remains to be established to reach a goal.
#[derive(Clone)]
pub(crate) enum Task {
    Prove {
        lit: Lit,
        depth: usize,
    },
    /// The conditions of this case hold: conclude.
    Conclude {
        pred: String,
        case: usize,
        instance: Vec<Term>,
        body: Vec<Lit>,
    },
}

pub(crate) type Holes = HashMap<usize, Term>;

pub(crate) struct Search<'a> {
    /// Without it, a comparison must be among the facts.
    pub(crate) arithmetic: bool,
    /// Is everything that the arithmetic solver knows tried? Only when a tactic asks.
    pub(crate) hard: bool,
    kernel: &'a Kernel,
    /// The theorems that may be used.
    theorems: Vec<TheoremId>,
    /// The theorem that says that a function always has a result.
    pub totality: HashMap<String, TheoremId>,
    recursive: BTreeSet<String>,
    /// The argument that gets smaller, when it is a natural number.
    counters: HashMap<String, usize>,
    pub budget: usize,
    pub next_hole: usize,
    ideas: Vec<Idea>,
    stuck: Option<Sequent>,
    /// The only relation whose cases are opened, or any of them.
    opened: Option<String>,
}

impl<'a> Search<'a> {
    pub(crate) fn new(kernel: &'a Kernel, admitted: bool) -> Self {
        let mut total = HashMap::new();
        for (id, t) in kernel.theorems() {
            if let Some(p) = totality(t.statement()) {
                total.insert(p.to_string(), id);
            }
        }
        let recursive = recursive(kernel.program());
        let preds = &kernel.program().preds;
        let counters = measures(kernel.program())
            .into_iter()
            .flat_map(|(_, measure)| measure.unwrap_or_default())
            .filter(|(p, i)| preds[p].params[*i].ty == Ty::Nat)
            .collect();
        let theorems = kernel
            .theorems()
            .filter(|(_, t)| admitted || t.admitted().is_empty())
            .map(|(id, _)| id)
            .collect();
        Search {
            kernel,
            arithmetic: true,
            hard: false,
            theorems,
            totality: total,
            recursive,
            counters,
            budget: BUDGET,
            next_hole: HOLE,
            ideas: vec![],
            stuck: None,
            opened: None,
        }
    }

    /// Allows the induction hypothesis, then looks at how the value was built, or
    /// at the case that gave the derivation.
    fn induction(&mut self, start: &Sequent, s: &Statement, m: Measure) -> Option<Proof> {
        let step = Step::Induction(m);
        let next = self.step(start, &step)?.remove(0);
        let child = match m {
            Measure::Int(_) => self.solve(next, State::default())?,
            Measure::Data(v) => self.branch(&next, Step::Cases(v), |_| State::default())?,
            Measure::Derivation(i) => {
                // The premises are the last hypotheses.
                let h = start.hyps().len() - s.hyps.len() + i;
                let state = State { done: HashSet::from([h]), ..State::default() };
                self.branch(&next, Step::Unfold(h), |_| state.clone())?
            }
        };
        Some(Proof { step, children: vec![child] })
    }

    fn step(&mut self, s: &Sequent, step: &Step) -> Option<Vec<Sequent>> {
        self.budget = self.budget.checked_sub(1)?;
        s.step(self.kernel, step).ok()
    }

    /// A step that must leave exactly one sequent.
    fn extend(&mut self, line: &mut Line, step: Step) -> Option<()> {
        for step in self.complete(&line.sequent, step).ok()? {
            self.apply(line, step)?;
        }
        Some(())
    }

    /// This step with the evidence that the types need, after the steps that prepare it. The
    /// error is a condition that does not follow from the hypotheses.
    pub(crate) fn complete(&self, s: &Sequent, mut step: Step) -> Result<Vec<Step>, Lit> {
        let mut steps = Vec::new();
        match &mut step {
            Step::Use { source, instance, evidence } => {
                let Ok(statement) = self.kernel.statement(source, s) else { return Ok(vec![step]) };
                if statement.types.is_empty() || evidence.len() != statement.hyps.len() {
                    return Ok(vec![step]);
                }
                let f = |v: usize| instance[v].clone();
                let types: Vec<Lit> = statement.types.iter().map(|l| l.map(&f)).collect();
                let all = self.typed(s, &types, &mut steps)?;
                evidence.splice(0..0, all);
            }
            Step::Exact { witness, evidence } if evidence.len() == s.goals().len() => {
                let f = |v: usize| match s.existentials().iter().position(|(e, _)| *e == v) {
                    Some(i) => witness[i].clone(),
                    None => Term::Var(v),
                };
                let types: Vec<Lit> = s.ex_types().iter().map(|l| l.map(&f)).collect();
                evidence.extend(self.typed(s, &types, &mut steps)?);
            }
            _ => {}
        }
        steps.push(step);
        Ok(steps)
    }

    /// Why these arguments have the types that the relation expects.
    pub(crate) fn in_domain(&self, s: &Sequent, p: &str, args: &[Term]) -> Result<(), Lit> {
        let program = self.kernel.program();
        let params = program.preds[p].params.iter().zip(args);
        let types: Vec<Lit> =
            params.filter_map(|(v, t)| program.condition(&v.ty, t.clone())).collect();
        self.typed(s, &types, &mut vec![]).map(|_| ())
    }

    /// Evidence for conditions that come from types, once these steps are done. A value built
    /// with a constructor has its type when its parts have theirs.
    fn typed(
        &self,
        s: &Sequent,
        types: &[Lit],
        steps: &mut Vec<Step>,
    ) -> Result<Vec<Evidence>, Lit> {
        let mut added = Vec::new();
        types.iter().map(|l| self.type_evidence(s, l, &mut added, steps)).collect()
    }

    fn type_evidence(
        &self,
        s: &Sequent,
        l: &Lit,
        added: &mut Vec<Lit>,
        steps: &mut Vec<Step>,
    ) -> Result<Evidence, Lit> {
        if let Some(i) = s.hyps().iter().chain(&*added).position(|h| h == l) {
            return Ok(Evidence::Hyp(i));
        }
        let Lit::Atom(p, args) = l else {
            return evidence(s, l).ok_or_else(|| l.clone());
        };
        let Some((case, instance, body)) = self.type_case(p, &args[0]) else {
            return Err(l.clone());
        };
        let evidence = body
            .iter()
            .map(|l| self.type_evidence(s, l, added, steps))
            .collect::<Result<_, _>>()?;
        steps.push(Step::Use { source: Source::Clause(p.clone(), case), instance, evidence });
        added.push(l.clone());
        Ok(Evidence::Hyp(s.hyps().len() + added.len() - 1))
    }

    /// For the relation of a type: the case of this value, its parts, and their conditions.
    fn type_case(&self, p: &str, t: &Term) -> Option<(usize, Vec<Term>, Vec<Lit>)> {
        let program = self.kernel.program();
        let Term::Con(c, parts) = t else { return None };
        if !program.is_type(p) {
            return None;
        }
        let case = program.preds[p].clauses.iter().position(|k| k.name == *c)?;
        let body = &program.preds[p].clauses[case].body;
        let f = |v: usize| parts[v].clone();
        Some((case, parts.clone(), body.iter().map(|l| l.map(&f)).collect()))
    }

    /// The type of a value built with a constructor says something about its parts.
    pub(crate) fn open_type(&self, s: &Sequent) -> Option<Step> {
        let known = |l: &Lit| s.hyps().contains(l) || l.is_true() == Some(true);
        s.hyps().iter().enumerate().find_map(|(i, h)| {
            let Lit::Atom(p, args) = h else { return None };
            let (_, _, body) = self.type_case(p, args.first()?)?;
            (!body.iter().all(known)).then_some(Step::Unfold(i))
        })
    }

    /// Why the induction hypothesis applies to this instance.
    pub(crate) fn order(&self, s: &Sequent, instance: &[Term]) -> Option<Vec<Evidence>> {
        let (measure, bound) = s.induction()?;
        let Measure::Int(v) = measure else { return Some(vec![]) };
        let new = || Expr::Term(instance[v].clone());
        let low = evidence(s, &Lit::Cmp(Cmp::Ge, new(), Expr::int(0)))?;
        let high = evidence(s, &Lit::Cmp(Cmp::Lt, new(), Expr::Term(bound.clone())))?;
        Some(vec![low, high])
    }

    fn apply(&mut self, line: &mut Line, step: Step) -> Option<()> {
        let mut left = self.step(&line.sequent, &step)?;
        if left.len() != 1 {
            return None;
        }
        line.sequent = left.remove(0);
        line.steps.push(step);
        Some(())
    }

    fn branch(&mut self, s: &Sequent, step: Step, state: impl Fn(usize) -> State) -> Option<Proof> {
        let left = self.step(s, &step)?;
        let mut children = Vec::new();
        for (i, s) in left.into_iter().enumerate() {
            children.push(self.solve(s, state(i))?);
        }
        Some(Proof { step, children })
    }

    fn solve(&mut self, sequent: Sequent, mut state: State) -> Option<Proof> {
        let mut line = Line { sequent, steps: vec![] };
        // 1. Immediate consequences.
        while let Some(step) = self.consequence(&line.sequent, &mut state) {
            let mut steps = self.complete(&line.sequent, step).ok()?;
            let step = steps.pop()?;
            for step in steps {
                self.apply(&mut line, step)?;
            }
            if self.step(&line.sequent, &step)?.is_empty() {
                return Some(chain(line.steps, Proof { step, children: vec![] }));
            }
            let (generation, used) = self.generation(&line.sequent, &state, &step);
            let before = variables(&line.sequent);
            self.apply(&mut line, step)?;
            if generation > 0 {
                let new = variables(&line.sequent);
                let new = new.into_iter().filter(|v| !before.contains(v) && !used.contains(v));
                state.generation.extend(new.map(|v| (v, generation)));
            }
        }
        // 2. The goal, or a contradiction with a negative hypothesis.
        self.ideas.clear();
        if let Some(proof) = self.reach_goal(&line, MAX_DEPTH).or_else(|| self.contradict(&line)) {
            return Some(chain(line.steps, proof));
        }
        // 3. Reasoning by cases.
        let ideas = std::mem::take(&mut self.ideas);
        let Some((step, state)) = self.choose(&mut line, state, ideas) else {
            self.stuck.get_or_insert(line.sequent);
            return None;
        };
        let last = self.branch(&line.sequent, step, |_| state.clone())?;
        Some(chain(line.steps, last))
    }

    // --- 1. Immediate consequences ---

    fn consequence(&mut self, s: &Sequent, state: &mut State) -> Option<Step> {
        if let Some(step) = immediate(s).or_else(|| self.open_type(s)) {
            return Some(step);
        }
        let hyps = s.hyps();
        // A hypothesis that only one case can produce, or none.
        for (i, h) in hyps.iter().enumerate() {
            if let Lit::Atom(p, args) = h
                && !state.done.contains(&i)
                && self.forced(s, p, args)
            {
                state.done.insert(i);
                return Some(Step::Unfold(i));
            }
        }
        if state.consequences >= MAX_CONSEQUENCES {
            return None;
        }
        // The time of each step grows with the number of hypotheses.
        self.budget = self.budget.checked_sub(hyps.len() / 8)?;
        let step = self.instance(s, state)?;
        state.consequences += if self.names(s, &step) { 4 } else { 1 };
        Some(step)
    }

    fn opens(&self, p: &str) -> bool {
        self.opened.as_deref().is_none_or(|only| only == p)
    }

    /// Is there at most one possible case, found without guessing the shape of
    /// a recursive argument?
    fn forced(&self, s: &Sequent, p: &str, args: &[Term]) -> bool {
        let pred = &self.kernel.program().preds[p];
        if matches!(pred.kind, Kind::Input | Kind::Type) || !self.opens(p) {
            return false;
        }
        let is_guess = |holes: &Holes| {
            holes.iter().any(|(v, t)| {
                let several =
                    |ty| self.kernel.program().constructors(ty).is_some_and(|cs| cs.len() > 1);
                matches!(t, Term::Con(..)) && s.var_type(*v).is_some_and(several)
            })
        };
        let inputs = pred.inputs();
        let mut matching = 0;
        // Counting down from an unknown number would never end.
        let mut guesses =
            self.counters.get(p).is_some_and(|i| args.get(*i).is_some_and(|a| !is_number(a)));
        for c in &pred.clauses {
            let mut holes = Holes::new();
            let f = |v: usize| Term::Var(HOLE + v);
            let mut pairs = args.iter().zip(&c.head).map(|(a, h)| (a, h.map(&f)));
            if !pairs.by_ref().take(inputs).all(|(a, h)| unify(a, &h, &mut holes)) {
                continue;
            }
            // The shape of a result follows from the inputs: it is not a guess.
            let guess = is_guess(&holes);
            if pairs.all(|(a, h)| unify(a, &h, &mut holes)) {
                matching += 1;
                guesses |= guess;
            }
        }
        matching == 0 || matching == 1 && !(guesses && self.recursive.contains(p))
    }

    /// Does this step give names to new values?
    fn names(&self, s: &Sequent, step: &Step) -> bool {
        matches!(step, Step::Use { source, .. }
            if self.kernel.statement(source, s).is_ok_and(|t| !t.ex.is_empty()))
    }

    /// The generation of the values that this step names, and the variables that
    /// it uses.
    fn generation(&self, s: &Sequent, state: &State, step: &Step) -> (usize, BTreeSet<usize>) {
        let mut vars = Default::default();
        let mut next = 0;
        match step {
            Step::Use { instance, .. } => {
                instance.iter().for_each(|t| t.vars(&mut vars));
                next = 1;
            }
            Step::Unfold(i) => s.hyps()[*i].vars(&mut vars),
            _ => {}
        }
        let last = vars.iter().filter_map(|v| state.generation.get(v)).max().unwrap_or(&0);
        (last + next, vars)
    }

    /// A useful instance of a theorem or of the induction hypothesis.
    fn instance(&mut self, s: &Sequent, state: &State) -> Option<Step> {
        let mut sources: Vec<Source> = Vec::new();
        if s.induction().is_some() {
            sources.push(Source::Induction(vec![]));
        }
        sources.extend(self.theorems.iter().map(|id| Source::Theorem(*id)));
        // The goals, once the results that are already known are filled in.
        let goals = known_results(self.kernel.program(), s);
        for source in sources {
            let statement = self.kernel.statement(&source, s).ok()?;
            let mut found = Vec::new();
            let main = match (&source, s.induction()) {
                (Source::Induction(_), Some((Measure::Derivation(i), _))) => Some(i),
                _ => None,
            };
            self.instances(s, &goals, &statement, main, &mut found);
            if let (Source::Induction(_), Some((Measure::Data(v), bound))) =
                (&source, s.induction())
            {
                let ty = &statement.vars[v].ty;
                found = smaller(self.kernel.program(), found, v, ty, bound);
            }
            for instance in found {
                // A theorem can apply to the values that it names, for ever.
                if let Some(step) = self.useful(s, &source, &statement, instance)
                    && (statement.ex.is_empty()
                        || self.generation(s, state, &step).0 <= MAX_GENERATION)
                {
                    return Some(step);
                }
            }
        }
        None
    }

    /// Instances suggested by the hypotheses and by the goals. The premise `main`,
    /// if any, must be inside the derivation of the induction.
    fn instances(
        &self,
        s: &Sequent,
        goals: &[Lit],
        t: &Statement,
        main: Option<usize>,
        out: &mut Vec<Vec<Term>>,
    ) {
        let hole = |v: usize| Term::Var(HOLE + v);
        // Patterns to recognise: first the premises, then what is concluded.
        let premises = t.hyps.iter().enumerate().filter(|(_, h)| !matches!(h, Lit::Cmp(..)));
        let hyps = |premise: usize| {
            let usable = move |i: &usize| main != Some(premise) || s.is_below(*i);
            s.hyps().iter().enumerate().filter(move |(i, _)| usable(i)).map(|(_, h)| h)
        };
        let triggers: Vec<Lit> =
            t.goals.iter().filter(|g| matches!(g, Lit::Atom(..))).map(|g| g.map(&hole)).collect();
        let mut partial = vec![Holes::new()];
        for (i, p) in premises {
            let p = p.map(&hole);
            partial = partial
                .iter()
                .flat_map(|holes| hyps(i).filter_map(|h| match_lit(&p, h, holes)))
                .take(MAX_MATCHES)
                .collect();
        }
        let complete = |holes: &Holes| (0..t.vars.len()).all(|v| ground(&resolve(&hole(v), holes)));
        for p in &triggers {
            if partial.iter().all(complete) {
                break;
            }
            partial = partial
                .iter()
                .flat_map(|holes| {
                    let seen = s.hyps().iter().chain(goals);
                    seen.filter_map(|h| match_lit(p, h, holes)).collect::<Vec<_>>()
                })
                .take(MAX_MATCHES)
                .collect();
        }
        // A theorem of pure arithmetic: try the integers at hand.
        let is_cmp = |l: &&Lit| matches!(l, Lit::Cmp(..));
        if t.hyps.iter().chain(&t.goals).all(|l| is_cmp(&l)) && t.vars.len() <= 2 {
            let mut near = Default::default();
            s.hyps().iter().chain(goals).filter(is_cmp).for_each(|l| l.vars(&mut near));
            let integers: Vec<usize> = near
                .into_iter()
                .filter(|v| s.var_type(*v).is_some_and(Ty::is_integer))
                .take(8)
                .collect();
            for v in 0..t.vars.len() {
                partial = partial
                    .iter()
                    .flat_map(|holes| {
                        integers.iter().map(move |n| {
                            let mut holes = holes.clone();
                            holes.insert(HOLE + v, Term::Var(*n));
                            holes
                        })
                    })
                    .collect();
            }
        }
        for holes in partial.iter().filter(|h| complete(h)) {
            let instance: Vec<Term> = (0..t.vars.len()).map(|v| resolve(&hole(v), holes)).collect();
            if !out.contains(&instance) {
                out.push(instance);
            }
        }
    }

    /// The step that adds an instance, unless it says nothing new.
    fn useful(
        &self,
        s: &Sequent,
        source: &Source,
        t: &Statement,
        instance: Vec<Term>,
    ) -> Option<Step> {
        let f = |v: usize| match instance.get(v) {
            Some(t) => t.clone(),
            None => Term::Var(HOLE + v),
        };
        // An instance about the unknowns of the goal is out of scope.
        let mut vars = Default::default();
        instance.iter().for_each(|t| t.vars(&mut vars));
        if vars.iter().any(|v| s.var_type(*v).is_none()) {
            return None;
        }
        let mut evidence =
            t.hyps.iter().map(|h| evidence(s, &h.map(&f))).collect::<Option<Vec<_>>>()?;
        let mut source = source.clone();
        if let Source::Induction(order) = &mut source {
            *order = self.order(s, &instance)?;
            if let Some((Measure::Derivation(i), _)) = s.induction() {
                let l = t.hyps[i].map(&f);
                let mut hyps = s.hyps().iter().enumerate();
                evidence[i] = Evidence::Hyp(hyps.find(|(j, h)| **h == l && s.is_below(*j))?.0);
            }
        }
        let goals: Vec<Lit> = t.goals.iter().map(|g| g.map(&f)).collect();
        if already_known(s, &goals, &Holes::new()) {
            return None;
        }
        let step = Step::Use { source, instance, evidence };
        self.complete(s, step.clone()).is_ok().then_some(step)
    }

    // --- 2. Reaching the goal ---

    /// With a depth of 0, the cases of the rules are not tried.
    pub(crate) fn reach_goal(&mut self, line: &Line, depth: usize) -> Option<Proof> {
        let start = Line { sequent: line.sequent.clone(), steps: vec![] };
        let tasks =
            start.sequent.goals().iter().map(|g| Task::Prove { lit: g.clone(), depth }).collect();
        let (line, holes) = self.achieve(start, Holes::new(), tasks)?;
        let s = &line.sequent;
        let witness: Vec<Term> =
            s.existentials().iter().map(|(e, _)| resolve(&Term::Var(*e), &holes)).collect();
        let f = |v: usize| resolve(&Term::Var(v), &holes);
        let evidence =
            s.goals().iter().map(|g| self.evidence(s, &g.map(&f))).collect::<Option<_>>()?;
        let step = Step::Exact { witness, evidence };
        let mut line = line;
        let mut steps = self.complete(&line.sequent, step).ok()?;
        let step = steps.pop()?;
        for step in steps {
            self.apply(&mut line, step)?;
        }
        self.step(&line.sequent, &step)?;
        Some(chain(line.steps, Proof { step, children: vec![] }))
    }

    /// Proves the opposite of a negative hypothesis.
    fn contradict(&mut self, line: &Line) -> Option<Proof> {
        for (i, h) in line.sequent.hyps().iter().enumerate() {
            let Lit::Not(p, args) = h else { continue };
            if self.kernel.program().preds[p].kind == Kind::Input {
                continue;
            }
            let lit = Lit::Atom(p.clone(), args.clone());
            let start = Line { sequent: line.sequent.clone(), steps: vec![] };
            let tasks = VecDeque::from([Task::Prove { lit: lit.clone(), depth: MAX_DEPTH }]);
            if let Some((line, _)) = self.achieve(start, Holes::new(), tasks) {
                let at = line.sequent.hyps().iter().position(|h| *h == lit)?;
                let last = Proof { step: Step::Contradiction(at, i), children: vec![] };
                return Some(chain(line.steps, last));
            }
        }
        None
    }

    /// Establishes the tasks in order, trying the possibilities in turn. Fills
    /// the holes, and notes in `ideas` the case analyses that would help.
    pub(crate) fn achieve(
        &mut self,
        mut line: Line,
        mut holes: Holes,
        mut tasks: VecDeque<Task>,
    ) -> Option<(Line, Holes)> {
        self.budget = self.budget.checked_sub(1)?;
        let Some(task) = tasks.pop_front() else { return Some((line, holes)) };
        let (lit, depth) = match task {
            Task::Conclude { pred, case, instance, body } => {
                let f = |v: usize| resolve(&Term::Var(v), &holes);
                let instance = instance.iter().map(|t| t.map(&f)).collect();
                let evidence = body
                    .iter()
                    .map(|l| self.evidence(&line.sequent, &l.map(&f)))
                    .collect::<Option<_>>()?;
                let source = Source::Clause(pred, case);
                self.extend(&mut line, Step::Use { source, instance, evidence })?;
                return self.achieve(line, holes, tasks);
            }
            Task::Prove { lit, depth } => (lit.map(&|v| resolve(&Term::Var(v), &holes)), depth),
        };
        let is_hole = |v: usize| v >= HOLE || line.sequent.var_type(v).is_none();
        let open: Vec<usize> = lit.var_set().into_iter().filter(|v| is_hole(*v)).collect();
        match &lit {
            Lit::Eq(a, b) => {
                if !fill(a, b, &mut holes, &is_hole) {
                    self.mismatch(&line, a, b);
                    return None;
                }
                self.achieve(line, holes, tasks)
            }
            Lit::Cmp(Cmp::Eq, a, b) if !open.is_empty() => {
                let [x] = open.as_slice() else { return None };
                let value = isolate(a, b, *x)?;
                let value = match value {
                    Expr::Term(t) => t,
                    value => {
                        let hyps = line.sequent.hyps();
                        if let Some(v) = Definitions::new(hyps).and_then(|d| d.name(&value)) {
                            holes.insert(*x, Term::Var(v));
                            return self.achieve(line, holes, tasks);
                        }
                        let v = Term::Var(line.sequent.var_count());
                        self.extend(&mut line, Step::Let(value))?;
                        v
                    }
                };
                holes.insert(*x, value);
                self.achieve(line, holes, tasks)
            }
            Lit::Atom(p, _) if self.kernel.program().is_type(p) => {
                if !open.is_empty() {
                    return None;
                }
                let mut steps = Vec::new();
                if let Err(l) = self.typed(&line.sequent, std::slice::from_ref(&lit), &mut steps) {
                    self.idea(&line, Step::Split(l));
                    return None;
                }
                for step in steps {
                    self.apply(&mut line, step)?;
                }
                self.achieve(line, holes, tasks)
            }
            Lit::Atom(p, args) => {
                let hyps = line.sequent.hyps().to_vec();
                for h in &hyps {
                    if let Lit::Atom(q, given) = h
                        && p == q
                    {
                        let mut holes = holes.clone();
                        if args.iter().zip(given).all(|(a, g)| fill(a, g, &mut holes, &is_hole))
                            && let Some(found) = self.achieve(line.clone(), holes, tasks.clone())
                        {
                            return Some(found);
                        }
                    }
                }
                // A total function has a result: name it.
                let inputs = &args[..self.kernel.program().preds[p].inputs()];
                let same_call =
                    |h: &Lit| matches!(h, Lit::Atom(q, g) if p == q && g.starts_with(inputs));
                let known = inputs.iter().all(|t| {
                    let mut vars = Default::default();
                    t.vars(&mut vars);
                    !vars.iter().any(|v| is_hole(*v))
                });
                if known
                    && !hyps.iter().any(same_call)
                    && let Some(source) = self.total(&line.sequent, p, inputs)
                {
                    let order = match source {
                        Source::Induction(_) => self.order(&line.sequent, inputs),
                        _ => Some(vec![]),
                    };
                    let source = match (source, &order) {
                        (Source::Induction(_), Some(order)) => Source::Induction(order.clone()),
                        (source, _) => source,
                    };
                    let step = Step::Use { source, instance: inputs.to_vec(), evidence: vec![] };
                    match self.complete(&line.sequent, step.clone()) {
                        // The induction hypothesis is about smaller values only.
                        Ok(_) if order.is_none() => {}
                        Ok(_) => {
                            self.extend(&mut line, step)?;
                            tasks.push_front(Task::Prove { lit, depth });
                            return self.achieve(line, holes, tasks);
                        }
                        // Outside its domain, the function has no result.
                        Err(l) => {
                            self.idea(&line, Step::Split(l));
                            return None;
                        }
                    }
                }
                // Its result has a name: opening the cases again would only count
                // down for ever.
                let counts = self.counters.get(p).is_some_and(|i| !is_number(&args[*i]));
                if counts
                    && self.totality.contains_key(p)
                    && let Some(i) = hyps.iter().position(same_call)
                {
                    self.idea(&line, Step::Unfold(i));
                    return None;
                }
                let clauses = self.kernel.program().preds[p].clauses.clone();
                // Counting down from an unknown number: two steps, then reason by cases.
                let enough = if self.counters.get(p).is_some_and(|i| !is_number(&args[*i])) {
                    MAX_DEPTH - 2
                } else {
                    0
                };
                if depth > enough {
                    for (case, c) in clauses.iter().enumerate() {
                        let base = self.next_hole;
                        self.next_hole += c.vars.len();
                        let f = |v: usize| Term::Var(base + v);
                        let mut holes = holes.clone();
                        let head: Vec<Term> = c.head.iter().map(|t| t.map(&f)).collect();
                        if let Some((a, h)) =
                            args.iter().zip(&head).find(|(a, h)| !fill(a, h, &mut holes, &is_hole))
                        {
                            let g = |v: usize| resolve(&Term::Var(v), &holes);
                            self.mismatch(&line, &a.map(&g), &h.map(&g));
                            continue;
                        }
                        let body: Vec<Lit> = c.body.iter().map(|l| l.map(&f)).collect();
                        let mut next: VecDeque<Task> = with_types(c)
                            .iter()
                            .map(|l| Task::Prove { lit: l.map(&f), depth: depth - 1 })
                            .collect();
                        let instance = (0..c.vars.len()).map(f).collect();
                        next.push_back(Task::Conclude { pred: p.clone(), case, instance, body });
                        next.extend(tasks.iter().cloned());
                        if let Some(found) = self.achieve(line.clone(), holes, next) {
                            return Some(found);
                        }
                    }
                }
                if open.is_empty() {
                    self.idea(&line, Step::Split(lit));
                }
                None
            }
            _ if !open.is_empty() => None,
            _ => {
                if self.evidence(&line.sequent, &lit).is_some() {
                    return self.achieve(line, holes, tasks);
                }
                // The opposite of a goal is already assumed when it is checked.
                if depth == MAX_DEPTH && matches!(lit, Lit::Cmp(..)) {
                    return None;
                }
                let question = match &lit {
                    Lit::Not(..) | Lit::Ne(..) => lit.negated(),
                    _ => lit,
                };
                self.idea(&line, Step::Split(question));
                None
            }
        }
    }

    /// What says that this call has a result: a theorem, or the statement being
    /// proved by induction.
    fn total(&self, s: &Sequent, p: &str, inputs: &[Term]) -> Option<Source> {
        if let Some(id) = self.totality.get(p) {
            return Some(Source::Theorem(*id));
        }
        let (measure, bound) = s.induction()?;
        let source = Source::Induction(vec![]);
        let statement = self.kernel.statement(&source, s).ok()?;
        if totality(&statement) != Some(p) {
            return None;
        }
        // For an integer, `order` tells whether it is smaller.
        let smaller = match measure {
            Measure::Data(v) => inputs[v].strictly_inside(bound),
            Measure::Int(_) => true,
            Measure::Derivation(_) => false,
        };
        smaller.then_some(source)
    }

    /// Two terms differ: find which variable should be looked at.
    fn mismatch(&mut self, line: &Line, a: &Term, b: &Term) {
        match (a, b) {
            _ if a == b => {}
            (Term::Con(c, xs), Term::Con(d, ys)) if c == d && xs.len() == ys.len() => {
                xs.iter().zip(ys).for_each(|(x, y)| self.mismatch(line, x, y));
            }
            (Term::Var(v), Term::Con(..)) | (Term::Con(..), Term::Var(v)) => {
                if line.sequent.var_type(*v).is_some() {
                    self.idea(line, Step::Cases(*v));
                }
            }
            (Term::Var(v), other @ (Term::Int(_) | Term::Var(_)))
            | (other @ Term::Int(_), Term::Var(v)) => {
                let integer = |t: &Term| match t {
                    Term::Var(v) => line.sequent.var_type(*v).is_some_and(Ty::is_integer),
                    _ => true,
                };
                if !integer(a) || !integer(b) {
                    return;
                }
                let equal = Lit::equal(&Ty::Int, Term::Var(*v), other.clone());
                match linear::entails(line.sequent.hyps(), &equal) {
                    Some(evidence) => {
                        let (var, value) = (*v, other.clone());
                        self.idea(line, Step::Replace { var, value, evidence });
                    }
                    None => self.idea(line, Step::Split(equal)),
                }
            }
            _ => {}
        }
    }

    /// Why a literal without holes holds.
    pub(crate) fn evidence(&self, s: &Sequent, l: &Lit) -> Option<Evidence> {
        match l {
            Lit::Cmp(..) if !self.arithmetic && !s.hyps().contains(l) => {
                let names = Definitions::new(s.hyps());
                let expand = |p| names.as_ref().map_or(Some(Poly::clone(&p)), |d| d.expand(p));
                linear::stated(s.hyps(), l, &expand)
            }
            Lit::Cmp(..) if self.hard && !s.hyps().contains(l) => linear::entails_hard(s.hyps(), l),
            _ => evidence(s, l),
        }
    }

    fn idea(&mut self, line: &Line, step: Step) {
        if !self.arithmetic {
            return;
        }
        let s = &line.sequent;
        if let Step::Split(l) = &step {
            let decided = evidence(s, l).is_some() || evidence(s, &l.negated()).is_some();
            if decided || l.var_set().iter().any(|v| s.var_type(*v).is_none()) {
                return;
            }
        }
        self.ideas.push(Idea { line: line.steps.clone(), step });
    }

    // --- 3. Reasoning by cases ---

    /// The next case analysis, cheapest first. May extend the line.
    fn choose(
        &mut self,
        line: &mut Line,
        mut state: State,
        ideas: Vec<Idea>,
    ) -> Option<(Step, State)> {
        let to_unfold = |search: &Self, recursive: bool, state: &State| {
            line.sequent.hyps().iter().enumerate().find_map(|(i, h)| match h {
                Lit::Atom(p, _)
                    if !matches!(
                        search.kernel.program().preds[p].kind,
                        Kind::Input | Kind::Type
                    ) && search.opens(p)
                        && search.recursive.contains(p) == recursive
                        && !state.done.contains(&i) =>
                {
                    Some(i)
                }
                _ => None,
            })
        };
        // A call on a known number: the types and the conditions leave one case.
        let on_number = line.sequent.hyps().iter().enumerate().position(|(i, h)| match h {
            Lit::Atom(p, args) => {
                !state.done.contains(&i)
                    && self.opens(p)
                    && self.counters.get(p).is_some_and(|c| is_number(&args[*c]))
            }
            _ => false,
        });
        if let Some(i) = on_number {
            state.done.insert(i);
            return Some((Step::Unfold(i), state));
        }
        if state.unfolded < 6
            && let Some(i) = to_unfold(self, false, &state)
        {
            state.unfolded += 1;
            state.done.insert(i);
            return Some((Step::Unfold(i), state));
        }
        let done = |i: &Idea| matches!(i.step, Step::Unfold(h) if state.done.contains(&h));
        let (splits, cases): (Vec<Idea>, Vec<Idea>) =
            ideas.into_iter().filter(|i| !done(i)).partition(|i| matches!(i.step, Step::Split(_)));
        let mut chosen = None;
        if state.split < 8 {
            chosen = splits.into_iter().min_by_key(|i| i.line.len());
        }
        if chosen.is_some() {
            state.split += 1;
        } else if state.cases < 4 {
            chosen = cases.into_iter().min_by_key(|i| i.line.len());
            state.cases += 1;
        }
        if let Some(idea) = chosen {
            for step in idea.line {
                self.extend(line, step)?;
            }
            if let Step::Unfold(i) = idea.step {
                state.done.insert(i);
            }
            return Some((idea.step, state));
        }
        if state.unequal < 3
            && let Some(i) =
                line.sequent.hyps().iter().enumerate().position(|(i, h)| {
                    matches!(h, Lit::Cmp(Cmp::Ne, ..)) && !state.done.contains(&i)
                })
        {
            state.unequal += 1;
            state.done.insert(i);
            return Some((Step::Unequal(i), state));
        }
        if state.unfolded_recursive < 4
            && let Some(i) = to_unfold(self, true, &state)
        {
            state.unfolded_recursive += 1;
            state.done.insert(i);
            return Some((Step::Unfold(i), state));
        }
        None
    }
}

/// An equality between integers, to apply.
pub(crate) fn equality(hyps: &[Lit]) -> Option<Step> {
    hyps.iter().enumerate().find_map(|(i, h)| replacement(i, h)).or_else(|| same_integer(hyps))
}

/// A contradiction, or an equality to apply.
pub(crate) fn immediate(s: &Sequent) -> Option<Step> {
    let hyps = s.hyps();
    for (i, h) in hyps.iter().enumerate() {
        match h {
            Lit::Ne(a, b) if a == b => return Some(Step::Irreflexive(i)),
            Lit::Eq(a, b) if a != b => return Some(Step::Equate(i)),
            Lit::Atom(p, a) => {
                let opposite = Lit::Not(p.clone(), a.clone());
                if let Some(j) = hyps.iter().position(|h| *h == opposite) {
                    return Some(Step::Contradiction(i, j));
                }
            }
            _ => {}
        }
    }
    equality(hyps).or_else(|| linear::absurd(hyps).map(Step::Absurd))
}

/// The name of the theorem that says that a function has at most one result.
pub fn one_result(function: &str) -> String {
    crate::ast::Half::Unique.law(function)
}

/// The name of the theorem that says that the results of a rule satisfy this condition.
pub fn one_condition(rule: &str, condition: &str) -> String {
    format!("{rule}.{condition}")
}

/// The relation that always has a result, if this is what the statement says.
fn totality(s: &Statement) -> Option<&str> {
    let ([], [Lit::Atom(p, args)], [_]) = (&s.hyps[..], &s.goals[..], &s.ex[..]) else {
        return None;
    };
    let plain = args.iter().enumerate().all(|(i, a)| *a == Term::Var(i));
    (plain && args.len() == s.vars.len() + 1).then_some(p)
}

/// The conditions of a case, each followed by what the types say about the variables that
/// have been mentioned.
fn with_types(c: &Clause) -> Vec<Lit> {
    let mut seen = BTreeSet::new();
    c.head[..c.head.len().saturating_sub(1)].iter().for_each(|t| t.vars(&mut seen));
    let mentioned = c.body.iter().fold(BTreeSet::new(), |mut all, l| {
        l.vars(&mut all);
        all
    });
    let mut left = c.types.clone();
    let mut ready = |seen: &BTreeSet<usize>| -> Vec<Lit> {
        left.extract_if(.., |l| l.var_set().is_subset(seen)).collect()
    };
    // A variable of the conclusion that has no condition of its own.
    seen.retain(|v| !mentioned.contains(v));
    let mut out = ready(&seen);
    for l in &c.body {
        out.push(l.clone());
        l.vars(&mut seen);
        out.extend(ready(&seen));
    }
    out.extend(left);
    out
}

fn variables(s: &Sequent) -> BTreeSet<usize> {
    let mut vars = Default::default();
    s.hyps().iter().for_each(|h| h.vars(&mut vars));
    vars
}

fn is_number(t: &Term) -> bool {
    matches!(t, Term::Int(_))
}

pub(crate) fn chain(steps: Vec<Step>, last: Proof) -> Proof {
    steps.into_iter().rev().fold(last, |p, step| Proof { step, children: vec![p] })
}

/// `x = y` or `x = 3` as a hypothesis on integers: remove `x`.
fn replacement(i: usize, h: &Lit) -> Option<Step> {
    let Lit::Cmp(Cmp::Eq, a, b) = h else { return None };
    let poly = Poly::of(a)?.add_scaled(&Poly::of(b)?, -1)?;
    let var = poly.vars().into_iter().next_back()?;
    let Expr::Term(value) = isolate(a, b, var)? else { return None };
    // The hypothesis is `k * (x - value) = 0`, where k is 1 or -1.
    let k = poly.terms().find(|(m, _)| **m == [var])?.1;
    let certificate = |k| vec![vec![times(Used::Hyp(i), k), times(Used::Assumed, 1)]].into();
    let cs = vec![certificate(-k), certificate(k)];
    Some(Step::Replace { var, value, evidence: Evidence::Arithmetic(cs) })
}

/// What the equalities of the hypotheses say about the integers: some variables
/// are defined in terms of the others.
pub(crate) struct Definitions {
    values: Vec<(usize, Poly)>,
    /// All the variables of these equalities.
    met: BTreeSet<usize>,
}

impl Definitions {
    pub(crate) fn new(hyps: &[Lit]) -> Option<Self> {
        let mut out = Definitions { values: vec![], met: BTreeSet::new() };
        for h in hyps {
            let Lit::Cmp(Cmp::Eq, a, b) = h else { continue };
            h.vars(&mut out.met);
            let p = out.expand(Poly::of(a)?.add_scaled(&Poly::of(b)?, -1)?)?;
            // A definition does not contain what it defines: not `x + x * y = 3`.
            let once = |x: usize| p.terms().filter(|(m, _)| m.contains(&x)).count() == 1;
            let alone = p.terms().filter(|(m, k)| m.len() == 1 && k.abs() == 1 && once(m[0]));
            let Some((x, k)) = alone.map(|(m, k)| (m[0], k)).last() else { continue };
            // `k * x + rest = 0`, where k is 1 or -1.
            let value = Poly::default().add_scaled(&p.add_scaled(&variable(x), -k)?, -k)?;
            for (_, other) in &mut out.values {
                *other = replace(other.clone(), x, &value)?;
            }
            out.values.push((x, value));
        }
        Some(out)
    }

    /// Without the variables that have a definition.
    pub(crate) fn expand(&self, p: Poly) -> Option<Poly> {
        self.values.iter().try_fold(p, |p, (x, value)| replace(p, *x, value))
    }

    /// A variable that has this value.
    pub(crate) fn name(&self, value: &Expr) -> Option<usize> {
        let p = self.expand(Poly::of(value)?)?;
        self.met.iter().copied().find(|v| self.expand(variable(*v)).as_ref() == Some(&p))
    }
}

fn variable(v: usize) -> Poly {
    Poly::of(&Expr::var(v)).expect("a variable is a polynomial")
}

/// Also inside the products, unless they become too large.
fn replace(p: Poly, x: usize, value: &Poly) -> Option<Poly> {
    if let Some(all) = replace_all(p.clone(), x, value) {
        return Some(all);
    }
    let k = p.terms().find(|(m, _)| **m == [x]).map(|(_, k)| k);
    match k {
        Some(k) => p.add_scaled(&variable(x), -k)?.add_scaled(value, k),
        None => Some(p),
    }
}

/// The longest sum, and the longest product, that are still worth comparing.
const MAX_TERMS: usize = 60;
const MAX_DEGREE: usize = 6;

fn replace_all(mut p: Poly, x: usize, value: &Poly) -> Option<Poly> {
    // `value` does not contain `x`: each round removes one of them.
    loop {
        if p.terms().count() > MAX_TERMS || p.terms().any(|(m, _)| m.len() > MAX_DEGREE) {
            return None;
        }
        let found = p.terms().find(|(m, _)| m.contains(&x)).map(|(m, k)| (m.clone(), k));
        let Some((m, k)) = found else { return Some(p) };
        let mut rest = m.clone();
        rest.remove(m.iter().position(|v| *v == x)?);
        let new = value.times(&Poly::monomial(&rest))?;
        p = p.add_scaled(&Poly::monomial(&m), -k)?.add_scaled(&new, k)?;
    }
}

/// Two names for the same integer, such as `x = n + 1` and `y = n + 1`: keep one.
fn same_integer(hyps: &[Lit]) -> Option<Step> {
    let definitions = Definitions::new(hyps)?;
    let mut seen: Vec<(usize, Poly)> = Vec::new();
    for v in definitions.met.iter().copied() {
        let p = definitions.expand(variable(v))?;
        let value = match (p.as_constant(), seen.iter().find(|(_, q)| *q == p)) {
            (Some(n), _) => Term::Int(n),
            (None, Some((first, _))) => Term::Var(*first),
            (None, None) => {
                seen.push((v, p));
                continue;
            }
        };
        let equal = Lit::equal(&Ty::Int, Term::Var(v), value.clone());
        if let Some(evidence) = linear::equal(hyps, &equal) {
            return Some(Step::Replace { var: v, value, evidence });
        }
    }
    None
}

/// Solves `a = b` for `x`, when `x` appears once, alone, with coefficient 1 or -1.
pub(crate) fn isolate(a: &Expr, b: &Expr, x: usize) -> Option<Expr> {
    let poly = Poly::of(a)?.add_scaled(&Poly::of(b)?, -1)?;
    let with_x: Vec<_> = poly.terms().filter(|(m, _)| m.contains(&x)).collect();
    let [(m, k)] = with_x.as_slice() else { return None };
    if m.len() != 1 || k.abs() != 1 {
        return None;
    }
    let mut sum: Option<Expr> = None;
    let bin = |op, a, b| Expr::Bin(op, Box::new(a), Box::new(b));
    // Unknowns first, the constant last.
    for (m, c) in
        poly.terms().filter(|(m, _)| !m.contains(&x)).collect::<Vec<_>>().into_iter().rev()
    {
        let c = c.checked_mul(-k)?;
        let product = m.iter().map(|v| Expr::var(*v)).reduce(|a, b| bin(Arith::Mul, a, b));
        let term = match product {
            None => Expr::int(c),
            Some(p) if c == 1 => p,
            Some(p) => bin(Arith::Mul, Expr::int(c), p),
        };
        sum = Some(match sum {
            None => term,
            Some(s) => bin(Arith::Add, s, term),
        });
    }
    Some(sum.unwrap_or(Expr::int(0)))
}

/// Why a literal without holes holds, if this is immediate.
pub(crate) fn evidence(s: &Sequent, l: &Lit) -> Option<Evidence> {
    if let Some(i) = s.hyps().iter().position(|h| h == l) {
        return Some(Evidence::Hyp(i));
    }
    match l {
        Lit::Eq(a, b) if a == b => Some(Evidence::Same),
        Lit::Ne(a, b) if !unify(a, b, &mut Holes::new()) => Some(Evidence::Clash),
        Lit::Cmp(..) if l.var_set().iter().all(|v| *v < HOLE) => linear::entails(s.hyps(), l),
        _ => None,
    }
}

fn ground(t: &Term) -> bool {
    let mut vars = Default::default();
    t.vars(&mut vars);
    vars.iter().all(|v| *v < HOLE)
}

/// Makes `a` and `b` equal by filling holes only.
pub(crate) fn fill(a: &Term, b: &Term, holes: &mut Holes, is_hole: &dyn Fn(usize) -> bool) -> bool {
    match (resolve(a, holes), resolve(b, holes)) {
        (a, b) if a == b => true,
        (Term::Var(v), t) | (t, Term::Var(v)) if is_hole(v) => {
            if Term::Var(v).strictly_inside(&t) {
                return false;
            }
            holes.insert(v, t);
            true
        }
        (Term::Con(c, xs), Term::Con(d, ys)) => {
            c == d
                && xs.len() == ys.len()
                && xs.iter().zip(&ys).all(|(x, y)| fill(x, y, holes, is_hole))
        }
        _ => false,
    }
}

/// Recognises a pattern: only its holes are filled.
fn match_lit(pattern: &Lit, l: &Lit, holes: &Holes) -> Option<Holes> {
    let mut holes = holes.clone();
    let is_hole = |v: usize| v >= HOLE;
    let mut both = |a: &Term, b: &Term| fill(a, b, &mut holes, &is_hole);
    let ok = match (pattern, l) {
        (Lit::Atom(p, a), Lit::Atom(q, b)) | (Lit::Not(p, a), Lit::Not(q, b)) => {
            p == q && a.iter().zip(b).all(|(a, b)| both(a, b))
        }
        (Lit::Eq(a, b), Lit::Eq(c, d)) | (Lit::Ne(a, b), Lit::Ne(c, d)) => both(a, c) && both(b, d),
        _ => false,
    };
    ok.then_some(holes)
}

/// Do the hypotheses already contain these literals, for some value of the holes?
fn already_known(s: &Sequent, goals: &[Lit], holes: &Holes) -> bool {
    let Some((first, rest)) = goals.split_first() else { return true };
    let first = first.map(&|v| resolve(&Term::Var(v), holes));
    if evidence(s, &first).is_some() {
        return already_known(s, rest, holes);
    }
    match first {
        // Comparisons are looked at once their unknowns are found.
        Lit::Cmp(..) if first.var_set().iter().any(|v| *v >= HOLE) && !rest.is_empty() => {
            let later: Vec<Lit> = rest.iter().cloned().chain([first]).collect();
            // Nothing left to find the unknowns with.
            if later.iter().all(|l| matches!(l, Lit::Cmp(..))) {
                return false;
            }
            already_known(s, &later, holes)
        }
        Lit::Atom(..) | Lit::Not(..) => s
            .hyps()
            .iter()
            .filter_map(|h| match_lit(&first, h, holes))
            .any(|holes| already_known(s, rest, &holes)),
        _ => false,
    }
}

/// The goals, where the result of a function already met is filled in.
fn known_results(program: &Program, s: &Sequent) -> Vec<Lit> {
    let mut found = Holes::new();
    let fill_in = |l: &Lit, found: &Holes| l.map(&|v| resolve(&Term::Var(v), found));
    for g in s.goals() {
        let Lit::Atom(p, args) = fill_in(g, &found) else { continue };
        let n = program.preds[&p].inputs();
        if let Some(Term::Var(v)) = args.get(n)
            && s.var_type(*v).is_none()
        {
            let result = s.hyps().iter().find_map(|h| match h {
                Lit::Atom(q, given) if *q == p && given[..n] == args[..n] => Some(given[n].clone()),
                _ => None,
            });
            if let Some(t) = result {
                found.insert(*v, t);
            }
        }
    }
    s.goals().iter().map(|g| fill_in(g, &found)).collect()
}

/// Instances of the induction hypothesis must be about a smaller value. When the
/// goal suggests another one, try the values of the same type inside the bound.
fn smaller(
    program: &Program,
    found: Vec<Vec<Term>>,
    v: usize,
    ty: &Ty,
    bound: &Term,
) -> Vec<Vec<Term>> {
    let mut inside = Vec::new();
    let mut todo = VecDeque::from([(bound, ty.clone())]);
    while let Some((t, its_type)) = todo.pop_front() {
        if t != bound && its_type == *ty && !inside.contains(t) {
            inside.push(t.clone());
        }
        if let Term::Con(c, args) = t
            && let Some(constructors) = program.constructors(&its_type)
            && let Some((_, types)) = constructors.into_iter().find(|(name, _)| name == c)
        {
            todo.extend(args.iter().zip(types));
        }
    }
    let mut out: Vec<Vec<Term>> = Vec::new();
    for instance in found {
        let mut candidates = vec![instance.clone()];
        candidates.extend(inside.iter().map(|t| {
            let mut other = instance.clone();
            other[v] = t.clone();
            other
        }));
        for c in candidates {
            if c[v].strictly_inside(bound) && !out.contains(&c) {
                out.push(c);
            }
        }
    }
    out
}
