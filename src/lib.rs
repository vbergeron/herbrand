//! Herbrand: a small typed logic language for business rules.

pub mod ast;
pub mod diag;
pub mod lexer;
pub mod parser;
pub mod types;

use diag::Diag;

/// Parses and type-checks a source file. Nothing else is checked yet.
pub fn check(source: &str) -> Result<ast::Program, Vec<Diag>> {
    let program = parser::parse(source)?;
    types::check(&program)?;
    Ok(program)
}
