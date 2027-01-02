//! Recursive descent parser. After an error it resumes at the next declaration,
//! so that one run reports as many independent errors as possible.

use crate::ast::*;
use crate::diag::{Diag, Span};
use crate::lexer::{Tok, Token, lex};

type Res<T> = Result<T, Diag>;

/// Bounds the height of expressions, because later passes are recursive.
const MAX_DEPTH: usize = 64;

/// Names with a special meaning inside a proof only.
pub const TACTICS: &[&str] =
    &["induction", "cases", "split", "use", "have", "compute", "exact", "absurd", "arith", "auto"];

pub const DECL_START: &[&str] =
    &["symbol", "type", "fact", "input", "given", "rule", "action", "law", "admit"];

pub fn parse(source: &str) -> Result<Program, Vec<Diag>> {
    let mut p = Parser { tokens: lex(source)?, pos: 0, depth: 0, query: false };
    let mut decls = Vec::new();
    let mut diags = Vec::new();
    while p.peek() != &Tok::Eof {
        let start = p.pos;
        match p.decl() {
            Ok(d) => decls.push(d),
            Err(e) => {
                diags.push(e);
                p.depth = 0;
                if p.pos == start {
                    p.pos += 1;
                }
                while !matches!(p.peek(), Tok::Eof)
                    && !matches!(p.peek(), Tok::Keyword(k) if DECL_START.contains(k))
                {
                    p.pos += 1;
                }
            }
        }
    }
    if diags.is_empty() { Ok(Program { decls }) } else { Err(diags) }
}

/// Parses a file of changes.
pub fn parse_changes(source: &str) -> Result<Vec<Change>, Vec<Diag>> {
    let mut p = Parser { tokens: lex(source)?, pos: 0, depth: 0, query: true };
    let (mut changes, mut diags) = (Vec::new(), Vec::new());
    if p.peek() == &Tok::Eof {
        return Err(vec![p.unexpected("`change`")]);
    }
    while p.peek() != &Tok::Eof {
        let start = p.pos;
        match p.change() {
            Ok(change) => changes.push(change),
            Err(e) => {
                diags.push(e);
                p.depth = 0;
                p.pos = p.pos.max(start + 1).min(p.tokens.len() - 1);
                while !matches!(p.peek(), Tok::Eof | Tok::Keyword("change")) {
                    p.pos += 1;
                }
            }
        }
    }
    if diags.is_empty() { Ok(changes) } else { Err(diags) }
}

/// Parses a query: conditions separated by commas.
pub fn parse_query(source: &str) -> Result<Vec<Literal>, Vec<Diag>> {
    let mut p = Parser { tokens: lex(source)?, pos: 0, depth: 0, query: true };
    let query = p.comma_list(Parser::literal).map_err(|d| vec![d])?;
    if p.peek() != &Tok::Eof {
        return Err(vec![p.unexpected("`,` or the end of the query")]);
    }
    Ok(query)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    /// In a query, `c42` is a symbol and `c?` a variable. A program has no symbols, so its
    /// variables need no mark.
    query: bool,
}

/// An expression with its height.
type Sized = (Expr, usize);

impl Parser {
    fn peek(&self) -> &Tok {
        &self.tokens[self.pos].tok
    }

    fn span(&self) -> Span {
        self.tokens[self.pos].span
    }

    /// Consumes the current token. The final `Eof` is never consumed.
    fn advance(&mut self) {
        if self.peek() != &Tok::Eof {
            self.pos += 1;
        }
    }

    fn eat(&mut self, s: &str) -> bool {
        let found = matches!(self.peek(), Tok::Sym(x) if *x == s);
        if found {
            self.advance();
        }
        found
    }

    fn eat_keyword(&mut self, s: &str) -> bool {
        let found = matches!(self.peek(), Tok::Keyword(x) if *x == s);
        if found {
            self.advance();
        }
        found
    }

    fn unexpected(&self, expected: &str) -> Diag {
        Diag::new(self.span(), format!("expected {expected}, found {}", self.peek().describe()))
    }

    fn expect(&mut self, s: &str) -> Res<()> {
        if self.eat(s) { Ok(()) } else { Err(self.unexpected(&format!("`{s}`"))) }
    }

    fn lower(&mut self, what: &str) -> Res<Name> {
        let span = self.span();
        match self.peek().clone() {
            Tok::Lower(text) => {
                self.advance();
                Ok(Name { text, span })
            }
            Tok::Upper(_) => Err(self
                .unexpected(what)
                .help("only types and constructors start with an uppercase letter")),
            Tok::Keyword(_) => {
                Err(self.unexpected(what).help("a keyword cannot be used as a name"))
            }
            _ => Err(self.unexpected(what)),
        }
    }

    fn upper(&mut self, what: &str) -> Res<Name> {
        let span = self.span();
        match self.peek().clone() {
            Tok::Upper(text) => {
                self.advance();
                Ok(Name { text, span })
            }
            Tok::Lower(_) => Err(self
                .unexpected(what)
                .help("types and constructors start with an uppercase letter")),
            _ => Err(self.unexpected(what)),
        }
    }

    /// One or more items separated by commas.
    fn comma_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.eat(",") {
            items.push(item(self)?);
        }
        Ok(items)
    }

    // --- Declarations ---

    fn decl(&mut self) -> Res<Decl> {
        let Tok::Keyword(keyword) = *self.peek() else {
            return Err(self.unexpected("a declaration").help(
                "a declaration starts with symbol, type, fact, input, given, rule, action, law or admit \
                 law",
            ));
        };
        match keyword {
            "symbol" => {
                self.advance();
                let name = self.upper("a type name")?;
                if matches!(self.peek(), Tok::Sym("=")) {
                    return Err(Diag::new(
                        self.span(),
                        format!("the symbol `{}` cannot have a definition", name.text),
                    )
                    .help(format!("write `type {} = ...` to list its values", name.text)));
                }
                Ok(Decl::Symbol(name))
            }
            "type" => {
                self.advance();
                let name = self.upper("a type name")?;
                if !self.eat("=") {
                    return Err(Diag::new(
                        name.span,
                        format!("the type `{}` has no definition", name.text),
                    )
                    .help(format!(
                        "write `symbol {}` for identifiers that come from outside",
                        name.text
                    )));
                }
                let def = if matches!(self.peek(), Tok::Sym("{")) {
                    TypeDef::Record(self.record()?)
                } else {
                    let mut variants = vec![self.variant()?];
                    while self.eat("|") {
                        variants.push(self.variant()?);
                    }
                    TypeDef::Variants(variants)
                };
                Ok(Decl::Type { name, def })
            }
            "input" => {
                self.advance();
                let name = self.lower("an input name")?;
                let params = self.params()?;
                if matches!(self.peek(), Tok::Sym(":")) {
                    return Err(Diag::new(
                        self.span(),
                        format!("the input `{}` cannot promise a result", name.text),
                    )
                    .help(
                        "add the value as a parameter, and state its uniqueness with a `given`",
                    ));
                }
                Ok(Decl::Input { name, params })
            }
            "fact" => {
                self.advance();
                let header = self.header()?;
                let mut cases = Vec::new();
                while self.eat("|") {
                    cases.push(self.literal()?);
                    if matches!(self.peek(), Tok::Sym(":" | "->" | ",")) {
                        return Err(self.unexpected("`|` or a new declaration").help(
                            "a fact case has no name and no premise; use a `rule` for those",
                        ));
                    }
                }
                Ok(Decl::Fact { header, cases })
            }
            "rule" => {
                self.advance();
                let header = self.header()?;
                let mut cases = Vec::new();
                while self.eat("|") {
                    let name = self.lower("a case name")?;
                    if !self.eat(":") {
                        return Err(self.unexpected("`:` after the case name").help(
                            "each case of a rule is named: `| name: premises -> conclusion`",
                        ));
                    }
                    cases.push(Case { name, clause: self.clause()? });
                }
                Ok(Decl::Rule { header, cases })
            }
            "given" => {
                self.advance();
                let (name, vars, clause) = self.statement()?;
                self.no_proof("a `given` is a hypothesis: it has no proof")?;
                Ok(Decl::Given { name, vars, clause })
            }
            "law" => {
                self.advance();
                if let Some((rule, half)) = self.promise()? {
                    let proof = self.proof()?;
                    return Ok(Decl::Promise { rule, half, proof });
                }
                let (name, vars, clause) = self.statement()?;
                let proof = self.proof()?;
                Ok(Decl::Law { name, vars, clause, proof })
            }
            "admit" => {
                self.advance();
                if !self.eat_keyword("law") {
                    return Err(self.unexpected("`law` after `admit`"));
                }
                if let Some((rule, half)) = self.promise()? {
                    self.no_proof("an admitted law has no proof")?;
                    return Ok(Decl::Promise { rule, half, proof: LawProof::Admitted });
                }
                let (name, vars, clause) = self.statement()?;
                self.no_proof("an admitted law has no proof")?;
                Ok(Decl::Law { name, vars, clause, proof: LawProof::Admitted })
            }
            "action" => {
                self.advance();
                let name = self.lower("a name")?;
                let params = self.params()?;
                if matches!(self.peek(), Tok::Sym(":")) {
                    let message = format!("the action `{}` cannot promise a result", name.text);
                    return Err(Diag::new(self.span(), message)
                        .help("an action changes the data; use a `rule` to compute something"));
                }
                let mut cases = Vec::new();
                while self.eat("|") {
                    cases.push(self.action_case()?);
                }
                if cases.is_empty() {
                    return Err(self.unexpected("`|` and a case of the action"));
                }
                Ok(Decl::Action { name, params, cases })
            }
            "change" => Err(self
                .unexpected("a declaration")
                .help("a change is not a part of the program: write it in a file of its own")),
            _ => Err(self.unexpected("a declaration")),
        }
    }

    fn action_case(&mut self) -> Res<ActionCase> {
        let name = self.lower("a case name")?;
        if !self.eat(":") {
            return Err(self
                .unexpected("`:` after the case name")
                .help("each case of an action is named: `| name: conditions -> + row, - row`"));
        }
        let mut premises = Vec::new();
        if !self.at_effect() {
            premises = self.comma_list(Self::literal)?;
            self.expect("->")?;
        }
        let effects = self.comma_list(Self::effect)?;
        Ok(ActionCase { name, premises, effects })
    }

    /// Otherwise, `-` starts a negative number.
    fn at_effect(&self) -> bool {
        matches!(self.peek(), Tok::Sym("+" | "-"))
            && matches!(self.tokens[self.pos + 1].tok, Tok::Lower(_))
    }

    fn effect(&mut self) -> Res<Effect> {
        let add = self.eat("+");
        if !add && !self.eat("-") {
            return Err(self.unexpected("`+` or `-`").help(
                "an effect adds a row, `+ client(c, Vip)`, or removes one, `- client(c, Vip)`",
            ));
        }
        Ok(Effect { add, atom: self.atom("an `input`")? })
    }

    fn atom(&mut self, what: &str) -> Res<Atom> {
        let name = self.lower(what)?;
        Ok(Atom { name, args: self.args()?.0 })
    }

    fn change(&mut self) -> Res<Change> {
        if !self.eat_keyword("change") {
            return Err(self
                .unexpected("`change`")
                .help("this file contains changes: `change \"name\"`, then one effect per line"));
        }
        let span = self.span();
        let Tok::Text(name) = self.peek().clone() else {
            return Err(self
                .unexpected("the name of the change")
                .help("say what happened, between double quotes"));
        };
        self.advance();
        let mut items = Vec::new();
        while !matches!(self.peek(), Tok::Eof | Tok::Keyword("change")) {
            if self.tokens[self.pos - 1].span.line == self.span().line {
                return Err(self
                    .unexpected("the end of the line")
                    .help("write one effect per line"));
            }
            items.push(match self.peek() {
                Tok::Lower(_) => Item::Call(self.atom("an action")?),
                Tok::Sym("+" | "-") => Item::Effect(self.effect()?),
                _ => return Err(self.unexpected("`+`, `-` or an action")),
            });
        }
        if items.is_empty() {
            return Err(Diag::new(span, "this change does nothing")
                .help("write its effects below, one per line: `+ row`, `- row` or an action"));
        }
        Ok(Change { name, span, items })
    }

    /// `total is unique`, or nothing when this is the name of an ordinary law.
    fn promise(&mut self) -> Res<Option<(Name, Half)>> {
        if !matches!(&self.tokens[self.pos + 1..], [t, ..] if t.tok == Tok::Lower("is".into())) {
            return Ok(None);
        }
        let rule = self.lower("the name of a rule")?;
        self.advance();
        let half = match self.peek() {
            Tok::Lower(w) if w == Half::Defined.word() => Half::Defined,
            Tok::Lower(w) if w == Half::Unique.word() => Half::Unique,
            _ => {
                return Err(self.unexpected("`defined` or `unique`").help(
                    "a rule `: B` promises that its result is `defined` and `unique`; \
                     a rule `: B?` only that it is `unique`",
                ));
            }
        };
        self.advance();
        Ok(Some((rule, half)))
    }

    fn proof(&mut self) -> Res<LawProof> {
        Ok(match self.eat_keyword("proof") {
            true => LawProof::Script(self.script(0)?),
            false => LawProof::Missing,
        })
    }

    fn no_proof(&self, message: &str) -> Res<()> {
        if matches!(self.peek(), Tok::Keyword("proof")) {
            return Err(Diag::new(self.span(), message).help("remove `proof`, or declare a `law`"));
        }
        Ok(())
    }

    /// `None`, or `Rate(Percent)`.
    fn variant(&mut self) -> Res<Variant> {
        let name = self.upper("a constructor")?;
        let value = self.constructor_value(&name, Self::type_expr)?;
        Ok(Variant { name, value })
    }

    /// What is between parentheses after a constructor: one thing, or nothing at all.
    fn constructor_value<T>(
        &mut self,
        name: &Name,
        value: fn(&mut Self) -> Res<T>,
    ) -> Res<Option<T>> {
        if !self.eat("(") {
            return Ok(None);
        }
        let found = if matches!(self.peek(), Tok::Sym(")")) { None } else { Some(value(self)?) };
        if found.is_none() || matches!(self.peek(), Tok::Sym(",")) {
            let message = format!("the constructor `{}` takes one value between `()`", name.text);
            return Err(Diag::new(name.span, message).help(
                "without a value, leave the `()` out; for several ones, declare a record: `type T = { field: Type }`",
            ));
        }
        self.expect(")")?;
        Ok(found)
    }

    fn header(&mut self) -> Res<Header> {
        let name = self.lower("a name")?;
        let params = self.params()?;
        let result = if self.eat(":") {
            let at_record = matches!(self.peek(), Tok::Sym("{"));
            let record = if at_record { Some(self.record()?) } else { None };
            let ty = match record {
                Some(_) => {
                    let text = crate::core::result_type(&name.text);
                    TypeExpr::Named(Name { text, span: name.span })
                }
                None => self.type_expr()?,
            };
            Some(ResultType { ty, record, partial: self.eat("?") })
        } else {
            None
        };
        Ok(Header { name, params, result })
    }

    fn params(&mut self) -> Res<Vec<Param>> {
        self.expect("(")?;
        let params = self.comma_list(Self::param)?;
        self.expect(")")?;
        Ok(params)
    }

    /// `{ price: Nat, rebate: Nat, valid: rebate <= price }`. A type follows the name of a
    /// field, and a condition that of a proof.
    fn record(&mut self) -> Res<Record> {
        let start = self.span();
        self.expect("{")?;
        let (mut fields, mut proofs) = (Vec::new(), Vec::new());
        self.comma_list(|p| {
            let name = p.lower("a name")?;
            p.expect(":")?;
            let word = matches!(p.peek(), Tok::Lower(_));
            let alone =
                matches!(p.tokens.get(p.pos + 1).map(|t| &t.tok), Some(Tok::Sym("," | "}")));
            if matches!(p.peek(), Tok::Upper(_) | Tok::Sym("[")) || word && alone {
                let ty = p.type_expr()?;
                if p.cmp_op().is_some() {
                    return Err(p
                        .unexpected("`,` or `}`")
                        .help("a condition starts with the name of a field, such as `s != Vip`"));
                }
                fields.push(Param { name, ty });
            } else {
                let condition = p.literal()?;
                proofs.push(ProofMember { name, condition, left: fields.len() });
            }
            Ok(())
        })?;
        self.expect("}")?;
        if fields.is_empty() {
            return Err(Diag::new(start, "a record needs at least one field"));
        }
        Ok(Record { fields, proofs })
    }

    fn param(&mut self) -> Res<Param> {
        let name = self.lower("a name")?;
        self.expect(":")?;
        Ok(Param { name, ty: self.type_expr()? })
    }

    fn type_expr(&mut self) -> Res<TypeExpr> {
        if matches!(self.peek(), Tok::Sym("[")) {
            return self.nested(|p| {
                p.advance();
                let item = p.type_expr()?;
                p.expect("]")?;
                Ok(TypeExpr::List(Box::new(item)))
            });
        }
        Ok(TypeExpr::Named(self.upper("a type")?))
    }

    fn statement(&mut self) -> Res<(Name, Vec<Name>, Clause)> {
        let name = self.lower("a name")?;
        self.expect("(")?;
        let vars = self.comma_list(|p| p.lower("a variable"))?;
        self.expect(")")?;
        self.expect(":")?;
        Ok((name, vars, self.clause()?))
    }

    // --- Proofs ---

    /// The tactics written to the right of the column `left`. Branches that
    /// start in the same column belong together.
    fn script(&mut self, left: usize) -> Res<Script> {
        self.nested(|p| p.script_inside(left))
    }

    fn script_inside(&mut self, left: usize) -> Res<Script> {
        let mut script = Script { tactics: vec![self.tactic()?], branches: vec![] };
        while !matches!(self.peek(), Tok::Eof | Tok::Keyword(_) | Tok::Sym("|")) {
            if self.tokens[self.pos - 1].span.line == self.span().line {
                return Err(self
                    .unexpected("the end of the line")
                    .help("write one tactic per line"));
            }
            if self.span().col <= left {
                return Err(Diag::new(self.span(), "this tactic is not inside its branch")
                    .help("write it to the right of the `|` that starts the branch"));
            }
            script.tactics.push(self.tactic()?);
        }
        let column = self.span().col;
        let makes_cases = matches!(
            script.tactics[script.tactics.len() - 1].kind,
            TacticKind::Induction(_) | TacticKind::Cases(_) | TacticKind::Split(_)
        );
        if matches!(self.peek(), Tok::Sym("|")) && column > left && !makes_cases {
            return Err(Diag::new(
                self.span(),
                "the tactic before this branch does not make cases",
            )
            .help("align the `|` with those of the same `induction`, `cases` or `split`"));
        }
        while matches!(self.peek(), Tok::Sym("|")) && self.span().col > left {
            if self.span().col != column {
                return Err(Diag::new(self.span(), "this branch is not aligned with the others")
                    .help("write the `|` of the branches of one tactic in the same column"));
            }
            script.branches.push(self.branch()?);
        }
        Ok(script)
    }

    fn branch(&mut self) -> Res<Branch> {
        let column = self.span().col;
        self.advance();
        let span = self.span();
        let mut renamed = Vec::new();
        let label = if let Tok::Lower(name) = self.peek().clone() {
            self.advance();
            if matches!(self.peek(), Tok::Lower(w) if w == "with") {
                self.advance();
                renamed = self.comma_list(|p| {
                    let old = p.lower("a variable of the rule")?;
                    p.expect("=")?;
                    Ok((old, p.lower("a new name")?))
                })?;
            }
            Label::Case(name)
        } else {
            let (shape, _) = self.primary()?;
            if !is_shape(&shape) {
                return Err(Diag::new(span, "this is not the name of a branch").help(
                    "a branch is a case, `yes`, `no`, or a shape such as `Vip`, `Rate(r)`, `[]`, `[x, ..r]`",
                ));
            }
            Label::Shape(shape)
        };
        self.expect(":")?;
        Ok(Branch { label, span, renamed, script: self.script(column)? })
    }

    fn tactic(&mut self) -> Res<Tactic> {
        let expected = "a tactic";
        let help = format!("the tactics are {} and `?`", TACTICS.join(", "));
        let span = self.span();
        let Tok::Lower(word) = self.peek().clone() else {
            if self.eat("?") {
                return Ok(Tactic { span, kind: TacticKind::Hole });
            }
            return Err(self.unexpected(expected).help(help));
        };
        let unknown = self.unexpected(expected).help(help);
        self.advance();
        let kind = match word.as_str() {
            "induction" => TacticKind::Induction(self.expr()?.0),
            "cases" => TacticKind::Cases(self.expr()?.0),
            "split" => TacticKind::Split(self.literal()?),
            "have" => TacticKind::Have(self.literal()?),
            "use" => {
                let name = self.lower("a law, a `given` or a rule")?;
                let case = if self.eat(".") { Some(self.lower("a case name")?) } else { None };
                match case {
                    Some(proof) if !matches!(self.peek(), Tok::Sym("(")) => {
                        TacticKind::Member(name, proof)
                    }
                    case => TacticKind::Use { name, case, args: self.args()?.0 },
                }
            }
            "compute" => TacticKind::Compute,
            "exact" => TacticKind::Exact,
            "absurd" => TacticKind::Absurd,
            "arith" => TacticKind::Arith,
            "auto" => TacticKind::Auto,
            _ => return Err(unknown),
        };
        Ok(Tactic { span, kind })
    }

    // --- Clauses ---

    fn clause(&mut self) -> Res<Clause> {
        let mut literals = self.comma_list(Self::literal)?;
        if self.eat("->") {
            let conclusion = self.literal()?;
            if matches!(self.peek(), Tok::Sym("," | "->")) {
                return Err(self
                    .unexpected("the end of the clause")
                    .help("a clause has exactly one conclusion"));
            }
            return Ok(Clause { premises: literals, conclusion });
        }
        if literals.len() > 1 {
            return Err(self.unexpected("`->` and a conclusion"));
        }
        Ok(Clause { premises: Vec::new(), conclusion: literals.remove(0) })
    }

    fn literal(&mut self) -> Res<Literal> {
        if self.eat_keyword("not") {
            let (e, _) = self.expr()?;
            if self.cmp_op().is_some() {
                return Err(Diag::new(self.span(), "`not` cannot be applied to a comparison")
                    .help("use the opposite comparison, for example `!=` or `<`"));
            }
            return match e.kind {
                ExprKind::Call(atom) => Ok(Literal::Not(atom)),
                _ => Err(Diag::new(e.span, "`not` must be followed by a relation")),
            };
        }
        let (left, _) = self.expr()?;
        if let Some(op) = self.cmp_op() {
            let op_span = self.span();
            self.advance();
            let (right, _) = self.expr()?;
            if self.cmp_op().is_some() {
                return Err(Diag::new(self.span(), "comparisons cannot be chained")
                    .help("write two conditions separated by a comma"));
            }
            return Ok(Literal::Compare { op, op_span, left, right });
        }
        match left.kind {
            ExprKind::Call(atom) => Ok(Literal::Atom(atom)),
            _ => Err(self
                .unexpected("a comparison")
                .help("a condition is a relation such as `client(c, Vip)`, or a comparison")),
        }
    }

    fn cmp_op(&self) -> Option<CmpOp> {
        match self.peek() {
            Tok::Sym("=") => Some(CmpOp::Eq),
            Tok::Sym("!=") => Some(CmpOp::Ne),
            Tok::Sym("<") => Some(CmpOp::Lt),
            Tok::Sym("<=") => Some(CmpOp::Le),
            Tok::Sym(">") => Some(CmpOp::Gt),
            Tok::Sym(">=") => Some(CmpOp::Ge),
            _ => None,
        }
    }

    // --- Expressions, loosest operator first: `++`, then `+ -`, then `*` ---

    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        self.depth += 1;
        self.fits(self.depth)?;
        let result = f(self)?;
        self.depth -= 1;
        Ok(result)
    }

    fn fits(&self, depth: usize) -> Res<()> {
        if depth > MAX_DEPTH {
            return Err(Diag::new(self.span(), "this expression is too deeply nested")
                .help("split it with intermediate variables or rules"));
        }
        Ok(())
    }

    fn expr(&mut self) -> Res<Sized> {
        self.nested(|p| p.binary(0))
    }

    fn binary(&mut self, level: usize) -> Res<Sized> {
        const LEVELS: [&[(&str, BinOp)]; 3] = [
            &[("++", BinOp::Concat)],
            &[("+", BinOp::Add), ("-", BinOp::Sub)],
            &[("*", BinOp::Mul)],
        ];
        if level == LEVELS.len() {
            return self.postfix();
        }
        let (mut left, mut height) = self.binary(level + 1)?;
        loop {
            let span = self.span();
            let Some((_, op)) = LEVELS[level].iter().find(|(s, _)| self.eat(s)) else {
                return Ok((left, height));
            };
            let (right, h) = self.binary(level + 1)?;
            height = 1 + height.max(h);
            self.fits(height)?;
            let kind = ExprKind::Binary(*op, Box::new(left), Box::new(right));
            left = Expr { kind, span };
        }
    }

    fn postfix(&mut self) -> Res<Sized> {
        let (mut e, mut height) = self.primary()?;
        while self.eat(".") {
            let field = self.lower("a field name")?;
            height += 1;
            self.fits(height)?;
            let span = field.span;
            e = Expr { kind: ExprKind::Field(Box::new(e), field), span };
        }
        Ok((e, height))
    }

    fn args(&mut self) -> Res<(Vec<Expr>, usize)> {
        self.expect("(")?;
        let args = self.comma_list(Self::expr)?;
        self.expect(")")?;
        let height = args.iter().map(|a| a.1).max().unwrap_or(0);
        Ok((args.into_iter().map(|a| a.0).collect(), height))
    }

    fn primary(&mut self) -> Res<Sized> {
        let span = self.span();
        let mut height = 0;
        let kind = match self.peek().clone() {
            Tok::Int(n) => {
                self.advance();
                ExprKind::Int(n)
            }
            Tok::Text(_) if !self.query => {
                return Err(Diag::new(span, "a program cannot name a value of a `symbol`").help(
                    "these values come from the data; use a `type` for values that the rules know",
                ));
            }
            Tok::Text(text) => {
                self.advance();
                ExprKind::Symbol(text)
            }
            Tok::Sym("-") => {
                self.advance();
                let Tok::Int(n) = *self.peek() else {
                    return Err(self
                        .unexpected("an integer after `-`")
                        .help("write `0 - x` for the opposite of x"));
                };
                self.advance();
                ExprKind::Int(-n)
            }
            Tok::Sym("_") => {
                self.advance();
                ExprKind::Wildcard
            }
            Tok::Upper(text) => {
                self.advance();
                let name = Name { text, span };
                let value = self.constructor_value(&name, Self::expr)?.map(|(e, h)| {
                    height = h;
                    Box::new(e)
                });
                ExprKind::Constructor(name.text, value)
            }
            Tok::Lower(text) => {
                self.advance();
                if matches!(self.peek(), Tok::Sym("(")) {
                    let (args, h) = self.args()?;
                    height = h;
                    ExprKind::Call(Atom { name: Name { text, span }, args })
                } else if !self.query || self.eat("?") {
                    ExprKind::Var(text)
                } else if matches!(self.peek(), Tok::Sym(".")) {
                    return Err(Diag::new(span, format!("the symbol `{text}` has no field"))
                        .help(format!("write `{text}?` for a variable")));
                } else {
                    ExprKind::Symbol(text)
                }
            }
            Tok::Sym("(") => {
                self.advance();
                let inner = self.expr()?;
                self.expect(")")?;
                return Ok(inner);
            }
            Tok::Sym("[") => {
                self.advance();
                let mut items = Vec::new();
                let mut rest = None;
                if !self.eat("]") {
                    loop {
                        if self.eat("..") {
                            let (e, h) = self.expr()?;
                            height = height.max(h);
                            rest = Some(Box::new(e));
                            if matches!(self.peek(), Tok::Sym(",")) {
                                return Err(self
                                    .unexpected("`]`")
                                    .help("`..` stands for the end of the list: it comes last"));
                            }
                            break;
                        }
                        let (e, h) = self.expr()?;
                        height = height.max(h);
                        items.push(e);
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect("]")?;
                }
                if items.is_empty() && rest.is_some() {
                    return Err(Diag::new(span, "this list has no element before `..`")
                        .help("write the variable alone, without brackets"));
                }
                ExprKind::List(items, rest)
            }
            Tok::Sym("{") => {
                self.advance();
                let fields = self.comma_list(|p| {
                    let name = p.lower("a field name")?;
                    p.expect(":")?;
                    let (e, h) = p.expr()?;
                    height = height.max(h);
                    Ok((name, e))
                })?;
                self.expect("}")?;
                ExprKind::Record(fields)
            }
            _ => return Err(self.unexpected("an expression")),
        };
        Ok((Expr { kind, span }, height + 1))
    }
}

/// One constructor, applied to names only.
fn is_shape(e: &Expr) -> bool {
    let name = |e: &Expr| matches!(e.kind, ExprKind::Var(_) | ExprKind::Wildcard);
    match &e.kind {
        ExprKind::Constructor(_, value) => value.as_deref().is_none_or(name),
        ExprKind::List(items, None) => items.is_empty(),
        ExprKind::List(items, Some(rest)) => items.len() == 1 && name(&items[0]) && name(rest),
        ExprKind::Record(fields) => fields.iter().all(|(_, e)| name(e)),
        _ => false,
    }
}
