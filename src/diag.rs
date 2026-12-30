//! Error messages, with a position in the source and an optional hint.

/// A piece of one source line. Lines and columns start at 1; columns and
/// lengths count characters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub line: usize,
    pub col: usize,
    pub len: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    /// Reported, but the program can be used.
    Warning,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diag {
    pub severity: Severity,
    pub span: Span,
    pub message: String,
    pub help: Option<String>,
    /// Longer explanation, shown on request.
    pub detail: Option<String>,
}

impl Diag {
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Diag { severity: Severity::Error, span, message: message.into(), help: None, detail: None }
    }

    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help = Some(help.into());
        self
    }

    pub fn warning(mut self) -> Self {
        self.severity = Severity::Warning;
        self
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    pub fn render(&self, path: &str, source: &str) -> String {
        let Span { line, col, len } = self.span;
        let text = source.lines().nth(line - 1).unwrap_or("");
        let number = line.to_string();
        let margin = " ".repeat(number.len());
        // Tabs are kept so that the marker stays aligned.
        let padding: String =
            text.chars().take(col - 1).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
        let mut out = format!(
            "{}: {}\n{margin}--> {path}:{line}:{col}\n{margin} |\n{number} | {text}\n{margin} | {padding}{}\n",
            if self.is_error() { "error" } else { "warning" },
            self.message,
            "^".repeat(len.max(1)),
        );
        if let Some(help) = &self.help {
            out.push_str(&format!("{margin} help: {help}\n"));
        }
        out
    }
}
