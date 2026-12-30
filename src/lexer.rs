use crate::diag::{Diag, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Upper(String),
    Lower(String),
    Keyword(&'static str),
    Int(i64),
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

pub const KEYWORDS: &[&str] =
    &["symbol", "type", "fact", "input", "given", "rule", "law", "admit", "proof", "not"];

// Longest first: the first match wins.
const SYMBOLS: &[&str] = &[
    "->", "<=", ">=", "!=", "++", "..", "(", ")", "[", "]", "{", "}", ",", ":", "|", "=", "<", ">",
    "+", "-", "*", ".", "?", "_",
];

pub fn lex(source: &str) -> Result<Vec<Token>, Vec<Diag>> {
    let mut tokens = Vec::new();
    let mut diags = Vec::new();
    let mut last = Span { line: 1, col: 1, len: 1 };
    for (i, text) in source.lines().enumerate() {
        let chars: Vec<char> = text.chars().collect();
        let mut at = 0;
        while at < chars.len() {
            let rest = &chars[at..];
            if rest[0].is_whitespace() {
                at += 1;
                continue;
            }
            if rest.starts_with(&['-', '-']) {
                break;
            }
            let is_word = |c: &char| c.is_ascii_alphanumeric() || *c == '_';
            let word: String = rest.iter().copied().take_while(|c| is_word(c)).collect();
            let span = |len| Span { line: i + 1, col: at + 1, len };
            let (tok, len) = if rest[0].is_ascii_digit() {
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
    if !diags.is_empty() {
        return Err(diags);
    }
    // The end of the file is reported just after the last token.
    let span =
        if tokens.is_empty() { last } else { Span { col: last.col + last.len, len: 1, ..last } };
    tokens.push(Token { tok: Tok::Eof, span });
    Ok(tokens)
}
