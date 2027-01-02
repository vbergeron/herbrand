use std::collections::BTreeSet;

use crate::diag::{Diag, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Upper(String),
    Lower(String),
    Keyword(&'static str),
    Int(i64),
    /// Between double quotes: a symbol that is not a simple name.
    Text(String),
    /// Punctuation and operators.
    Sym(&'static str),
    Eof,
}

impl Tok {
    pub fn describe(&self) -> String {
        match self {
            Tok::Upper(s) | Tok::Lower(s) => format!("`{s}`"),
            Tok::Keyword(s) => format!("the keyword `{s}`"),
            Tok::Int(n) => format!("`{n}`"),
            Tok::Text(s) => format!("the symbol {s:?}"),
            Tok::Sym(s) => format!("`{s}`"),
            Tok::Eof => "the end of the file".into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

pub const KEYWORDS: &[&str] = &[
    "symbol", "type", "fact", "input", "given", "rule", "action", "law", "admit", "proof", "not",
    "change",
];

// Longest first: the first match wins.
const SYMBOLS: &[&str] = &[
    "->", "<=", ">=", "!=", "++", "..", "(", ")", "[", "]", "{", "}", ",", ":", "|", "=", "<", ">",
    "+", "-", "*", ".", "?", "_",
];

pub fn lex(source: &str) -> Result<Vec<Token>, Vec<Diag>> {
    Ok(scan(source)?.0)
}

/// The tokens, and the lines, from 0, that begin inside a `###` comment: a source cannot be
/// cut there.
pub fn scan(source: &str) -> Result<(Vec<Token>, BTreeSet<usize>), Vec<Diag>> {
    // Where the comment that is still open begins.
    let mut comment: Option<Span> = None;
    let mut inside = BTreeSet::new();
    let mut tokens = Vec::new();
    let mut diags = Vec::new();
    let mut last = Span { line: 1, col: 1, len: 1 };
    for (i, text) in source.lines().enumerate() {
        let chars: Vec<char> = text.chars().collect();
        let mut at = 0;
        if comment.is_some() {
            inside.insert(i);
        }
        while at < chars.len() {
            let rest = &chars[at..];
            let span = |len| Span { line: i + 1, col: at + 1, len };
            match rest.iter().take_while(|c| **c == '#').count() {
                0 if comment.is_some() || rest[0].is_whitespace() => {
                    at += 1;
                    continue;
                }
                0 => {}
                3 => {
                    comment = if comment.is_none() { Some(span(3)) } else { None };
                    at += 3;
                    continue;
                }
                // Even inside a comment: it could be meant to close it.
                n @ 4.. => {
                    diags.push(
                        Diag::new(span(n), "too many `#`").help(
                            "write `#` for a comment of one line, or `###` around a longer one",
                        ),
                    );
                    at += n;
                    continue;
                }
                n if comment.is_some() => {
                    at += n;
                    continue;
                }
                _ => break,
            }
            let is_word = |c: &char| c.is_ascii_alphanumeric() || *c == '_';
            let word: String = rest.iter().copied().take_while(|c| is_word(c)).collect();
            let (tok, len) = if rest[0] == '"' {
                match text_literal(rest) {
                    Ok((s, len)) => (Tok::Text(s), len),
                    Err((message, len)) => {
                        diags.push(Diag::new(span(len), message));
                        at += len;
                        continue;
                    }
                }
            } else if rest[0].is_ascii_digit() {
                match word.parse::<i64>() {
                    Ok(n) => (Tok::Int(n), word.len()),
                    Err(_) => {
                        let d =
                            Diag::new(span(word.len()), format!("`{word}` is not a valid integer"));
                        diags.push(if word.chars().all(|c| c.is_ascii_digit()) {
                            d.help(format!(
                                "the largest integer that can be written is {}",
                                i64::MAX
                            ))
                        } else {
                            d.help("a name cannot start with a digit")
                        });
                        at += word.len();
                        continue;
                    }
                }
            } else if rest[0].is_ascii_alphabetic() {
                let tok = match KEYWORDS.iter().find(|k| **k == word) {
                    Some(k) => Tok::Keyword(k),
                    None if rest[0].is_ascii_uppercase() => Tok::Upper(word.clone()),
                    None => Tok::Lower(word.clone()),
                };
                (tok, word.len())
            } else if rest[0] == '_' && word.len() > 1 {
                diags.push(
                    Diag::new(span(word.len()), format!("`{word}` is not a valid name"))
                        .help("write `_` alone for a value you do not need"),
                );
                at += word.len();
                continue;
            } else if let Some(s) =
                SYMBOLS.iter().find(|s| rest.starts_with(&s.chars().collect::<Vec<_>>()))
            {
                (Tok::Sym(s), s.len())
            } else {
                diags.push(Diag::new(span(1), format!("unexpected character `{}`", rest[0])));
                at += 1;
                continue;
            };
            last = span(len);
            tokens.push(Token { tok, span: last });
            at += len;
        }
    }
    if let Some(start) = comment {
        diags.push(
            Diag::new(start, "this comment has no closing `###`")
                .help("for a comment of one line, write `#`"),
        );
    }
    if !diags.is_empty() {
        return Err(diags);
    }
    // The end of the file is reported just after the last token.
    let span =
        if tokens.is_empty() { last } else { Span { col: last.col + last.len, len: 1, ..last } };
    tokens.push(Token { tok: Tok::Eof, span });
    Ok((tokens, inside))
}

/// Reads what `{:?}` writes, so an answer can be used in the next query. Returns the text
/// and its length in the source.
fn text_literal(rest: &[char]) -> Result<(String, usize), (&'static str, usize)> {
    let mut out = String::new();
    let mut i = 1;
    loop {
        match rest.get(i) {
            None => return Err(("this text has no closing `\"`", rest.len())),
            Some('"') => return Ok((out, i + 1)),
            Some('\\') => {
                i += 1;
                out.push(match rest.get(i) {
                    Some(c @ ('"' | '\\' | '\'')) => *c,
                    Some('n') => '\n',
                    Some('r') => '\r',
                    Some('t') => '\t',
                    Some('0') => '\0',
                    Some('u') => {
                        let code: String =
                            rest[i + 1..].iter().take_while(|c| **c != '}').collect();
                        i += code.chars().count() + 1;
                        let hex = code.strip_prefix('{').filter(|h| !h.starts_with('+'));
                        let c = hex.and_then(|h| u32::from_str_radix(h, 16).ok());
                        c.and_then(char::from_u32)
                            .filter(|_| i < rest.len())
                            .ok_or(("expected a character code, such as `\\u{e9}`", rest.len()))?
                    }
                    _ => {
                        return Err((
                            "`\\` must be followed by `\"`, `\\`, `n`, `r`, `t`, `0` or `u{...}`",
                            i,
                        ));
                    }
                });
            }
            Some(c) => out.push(*c),
        }
        i += 1;
    }
}

/// The symbol that `{:?}` wrote this way.
pub fn unquote(quoted: &str) -> Option<String> {
    let chars: Vec<char> = quoted.chars().collect();
    let (text, len) = text_literal(&chars).ok()?;
    (len == chars.len()).then_some(text)
}

/// Can this symbol be written without quotes in a query?
pub fn is_bare_symbol(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase())
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !KEYWORDS.contains(&text)
}
