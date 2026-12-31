//! Herbrand: a small typed logic language for business rules.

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
pub mod script;
pub mod search;
pub mod statics;
pub mod types;
pub mod verify;

use diag::Diag;

/// Parses the source, then checks everything that needs no proof.
pub fn analyse(source: &str) -> Result<core::Program, Vec<Diag>> {
    let program = parser::parse(source)?;
    let types = types::check(&program)?;
    let mut core = lower::lower(&program, &types);
    statics::check(&mut core)?;
    Ok(core)
}

/// Checks everything, and proves the promises and the laws.
pub fn check(source: &str, mode: verify::Mode) -> Result<verify::Report, Vec<Diag>> {
    verify::verify(analyse(source)?, mode)
}

/// The Prolog program that answers a query. The source must have passed `check`.
pub fn query(source: &str, query: &str, limit: usize) -> Result<String, Vec<Diag>> {
    let mut core = analyse(source)?;
    let program = parser::parse(source)?;
    let query = parser::parse_query(query)?;
    let types = types::check_query(&program, &query)?;
    let (vars, lits) = lower::lower_query(&mut core, &query, &types);
    let lits: Vec<_> = core::naturals(&vars).chain(lits).collect();
    Ok(prolog::emit_query(&core, &vars, &lits, limit))
}
