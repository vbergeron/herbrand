//! Herbrand: a small typed logic language for business rules.

pub mod action;
pub mod ast;
pub mod core;
pub mod data;
pub mod diag;
pub mod eval;
pub mod kernel;
pub mod lexer;
pub mod linear;
pub mod lower;
pub mod parser;
pub mod prolog;
pub mod relation;
pub mod rules;
pub mod script;
pub mod search;
pub mod source;
pub mod statics;
pub mod types;
pub mod verify;

use diag::Diag;

/// Parses the source, then checks everything that needs no proof.
pub fn analyse(source: &str) -> Result<core::Program, Vec<Diag>> {
    rules::Rules::new(source).map(rules::Rules::into_core)
}

/// Checks everything, and proves the promises and the laws.
pub fn check(source: &str, mode: verify::Mode) -> Result<verify::Report, Vec<Diag>> {
    verify::verify(analyse(source)?, mode)
}

/// The Prolog program that answers a query that needs no data. The source must have passed
/// `check`. To use data, see [`rules::Rules`].
pub fn query(source: &str, query: &str, limit: usize) -> Result<String, Vec<Diag>> {
    rules::Rules::new(source)?.query(query, limit)
}
