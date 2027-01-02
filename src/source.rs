//! A program as a set of declarations, instead of a text.
//!
//! The order of the declarations has no meaning, except that a proof can only use what is
//! proved before it, and this order can be found again from the proofs. As a set, a program
//! can be compared and merged one declaration at a time, like the rows of an `input`.
//! Changing the same rule in two ways gives two rules of the same name, which the checks
//! already refuse.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Decl;
use crate::diag::Diag;
use crate::lexer::{Tok, Token, lex, scan};
use crate::parser::{self, starts_declaration};

/// In the order in which [`join`] writes them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sort {
    Type,
    Input,
    Given,
    Fact,
    Rule,
    Action,
    Law,
    /// Of a promise. Its name is `total: exists`.
    Proof,
}

/// Only [`split`] makes one, so it contains one declaration, and its name is the right one.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Declaration {
    sort: Sort,
    name: String,
    text: String,
}

impl Declaration {
    pub fn sort(&self) -> Sort {
        self.sort
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// As it was written, with the comments above it.
    pub fn text(&self) -> &str {
        &self.text
    }
}

/// Cuts a program into its declarations. Only the syntax is checked.
pub fn split(source: &str) -> Result<BTreeSet<Declaration>, Vec<Diag>> {
    let program = parser::parse(source)?;
    let (tokens, inside) = scan(source)?;
    let lines: Vec<Vec<char>> = source.lines().map(|l| l.chars().collect()).collect();
    // Where each declaration begins, with the comments above it: just after the line where
    // the previous one ends, or at its first word when they share a line. A `###` comment is
    // never cut: one that begins on the last line of a declaration belongs to it.
    let mut starts = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        let previous = i.checked_sub(1).map(|i| &tokens[i]);
        let first = starts_declaration(&tokens, i)
            && previous.is_none_or(|p| p.tok != Tok::Keyword("admit"));
        if first {
            starts.push(match previous {
                None => (0, 0),
                Some(p) => (p.span.line..t.span.line)
                    .find(|line| !inside.contains(line))
                    .map_or((t.span.line - 1, t.span.col - 1), |line| (line, 0)),
            });
        }
    }
    assert_eq!(starts.len(), program.decls.len(), "each declaration starts with a keyword");
    let ends = starts.iter().skip(1).copied().chain([(lines.len(), 0)]);
    let mut out = BTreeSet::new();
    for ((decl, start), end) in program.decls.iter().zip(&starts).zip(ends) {
        let mut text = String::new();
        for (i, line) in lines.iter().enumerate().take(end.0 + 1).skip(start.0) {
            let from = if i == start.0 { start.1 } else { 0 };
            let to = if i == end.0 { end.1 } else { line.len() };
            text.extend(&line[from..to]);
            text.push('\n');
        }
        let (sort, name) = match decl {
            Decl::Proof(p) => (Sort::Proof, p.name()),
            Decl::Symbol(name) | Decl::Type { name, .. } => (Sort::Type, name.text.clone()),
            Decl::Input { name, .. } => (Sort::Input, name.text.clone()),
            Decl::Given { name, .. } => (Sort::Given, name.text.clone()),
            Decl::Fact { header, .. } => (Sort::Fact, header.name.text.clone()),
            Decl::Rule { header, .. } => (Sort::Rule, header.name.text.clone()),
            Decl::Action { name, .. } => (Sort::Action, name.text.clone()),
            Decl::Law { name, .. } => (Sort::Law, name.text.clone()),
        };
        let text = text.trim_matches('\n').trim_end().to_string();
        out.insert(Declaration { sort, name, text });
    }
    Ok(out)
}

/// Writes a program from its declarations, always in the same way. A proof comes after the
/// laws that it uses, and after the promises of the rules that it is about.
pub fn join<'a>(declarations: impl IntoIterator<Item = &'a Declaration>) -> String {
    let sorted: BTreeSet<&Declaration> = declarations.into_iter().collect();
    let proved = |d: &&Declaration| matches!(d.sort, Sort::Law | Sort::Proof);
    let (proofs, mut out): (Vec<_>, Vec<_>) = sorted.into_iter().partition(proved);
    let words: BTreeMap<&str, BTreeSet<String>> = (out.iter())
        .filter(|d| matches!(d.sort, Sort::Fact | Sort::Rule))
        .map(|d| (d.name(), calls(&d.text)))
        .collect();
    let mut left: Vec<Proof> = (proofs.into_iter())
        .map(|declaration| {
            // The rules that it mentions, directly or not.
            let mut about = BTreeSet::new();
            let mut todo = calls(&declaration.text);
            if declaration.sort == Sort::Proof {
                todo.extend(rule(&declaration.name).map(String::from));
            }
            while let Some(name) = todo.pop_first() {
                if let Some(called) = words.get(name.as_str())
                    && about.insert(name)
                {
                    todo.extend(called.iter().cloned());
                }
            }
            Proof { declaration, uses: used(declaration), about }
        })
        .collect();
    while !left.is_empty() {
        // The induction hypothesis is used under the name of the law itself.
        let uses = |a: &Proof, b: &Proof| {
            a.declaration != b.declaration && a.uses.contains(b.declaration.name())
        };
        let about = |a: &Proof, b: &Proof| {
            a.declaration != b.declaration
                && b.declaration.sort == Sort::Proof
                && rule(b.declaration.name()).is_some_and(|r| a.about.contains(r))
                // The promise may need this law itself, or another one.
                && !needs(b, a, &left)
        };
        let ready = |a: &Proof| !left.iter().any(|b| uses(a, b) || about(a, b));
        let only_uses = |a: &Proof| !left.iter().any(|b| uses(a, b));
        // Laws that use each other: the check of the proofs reports it.
        let next = left.iter().position(ready).or_else(|| left.iter().position(only_uses));
        out.push(left.remove(next.unwrap_or(0)).declaration);
    }
    out.iter().map(|d| format!("{}\n", d.text)).collect::<Vec<_>>().join("\n")
}

/// A law or the proof of a promise, not written yet.
struct Proof<'a> {
    declaration: &'a Declaration,
    /// The names after `use`.
    uses: BTreeSet<String>,
    about: BTreeSet<String>,
}

/// Does `a` use `b`, directly or through other laws?
fn needs(a: &Proof, b: &Proof, all: &[Proof]) -> bool {
    let (mut seen, mut todo) = (BTreeSet::new(), a.uses.clone());
    while let Some(name) = todo.pop_first() {
        if name == b.declaration.name {
            return true;
        }
        if let Some(p) = all.iter().find(|p| p.declaration.name == name)
            && seen.insert(name)
        {
            todo.extend(p.uses.iter().cloned());
        }
    }
    false
}

/// The rule of the promise `total: exists`.
fn rule(promise: &str) -> Option<&str> {
    promise.split_once(':').map(|(rule, _)| rule)
}

/// The names after `use` in the proof of a law.
fn used(law: &Declaration) -> BTreeSet<String> {
    let tokens = lex(&law.text).expect("it was read before");
    let name = |pair: &[Token]| match (&pair[0].tok, &pair[1].tok) {
        (Tok::Lower(word), Tok::Lower(name)) if word == "use" => Some(name.clone()),
        _ => None,
    };
    tokens.windows(2).filter_map(name).collect()
}

/// The names before a parenthesis.
fn calls(text: &str) -> BTreeSet<String> {
    let words = text.match_indices('(').map(|(i, _)| {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        text[..i].rsplit(|c| !word(c)).next().unwrap_or("").to_string()
    });
    words.filter(|w| !w.is_empty()).collect()
}

/// What helps to prove a statement about these relations: their declarations, and the
/// hypotheses and the laws that mention one of them, without their proofs. `text` is what is
/// known and what is left to prove, and `usable` says which laws may be used.
pub fn environment(source: &str, text: &str, usable: &dyn Fn(&str) -> bool) -> Vec<String> {
    let about = calls(text);
    let Ok(all) = split(source) else { return vec![] };
    all.iter()
        .filter_map(|d| {
            let statement = match d.text.find("\nproof") {
                Some(end) if d.sort == Sort::Law => &d.text[..end],
                _ => &d.text,
            };
            let useful = match d.sort {
                Sort::Input | Sort::Fact | Sort::Rule => about.contains(&d.name),
                Sort::Given => !calls(statement).is_disjoint(&about),
                Sort::Law => usable(&d.name) && !calls(statement).is_disjoint(&about),
                Sort::Type | Sort::Action | Sort::Proof => false,
            };
            useful.then(|| statement.trim_end().to_string())
        })
        .collect()
}
