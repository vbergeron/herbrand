//! Values that come from outside the program, whatever their source.
//!
//! A source only knows [`Raw`] values: numbers, texts, lists and records. The program
//! knows types. [`Schema`] is the only way from one to the other, so a [`Row`] always
//! has the types of its `input`:
//!
//! ```
//! # let source = "symbol Person\ntype Segment = Vip | Standard\ninput client(id: Person, segment: Segment)";
//! use herbrand::data::Schema;
//!
//! let program = herbrand::analyse(source).unwrap();
//! let client = Schema::new(&program).table("client").unwrap();
//!
//! let row = client.row([("id", "c42".into()), ("segment", "Vip".into())]).unwrap();
//! assert_eq!(row.to_string(), "client(c42, Vip)");
//!
//! let problems = client.row([("id", 42.into())]).unwrap_err();
//! assert_eq!(problems[0].to_string(), "id: expected a Person, written as a text, found 42");
//! assert_eq!(problems[1].to_string(), "segment: missing");
//! ```
//!
//! Nothing here reads a file or a database, or knows where a value comes from.

use std::fmt;

use crate::core::{CONS, Kind, NIL, Program, Record, Term, Ty, TypeDef, Var, show_symbol};
use crate::lexer::unquote;

/// What a source gives, before anyone looks at the program.
///
/// A text is a symbol or a constructor: only the expected type can tell. There is no
/// `null`, no decimal number and no boolean, because the language has none: the source
/// decides what they mean.
#[derive(Debug, Clone, PartialEq)]
pub enum Raw {
    Int(i128),
    Text(String),
    List(Vec<Raw>),
    Record(Vec<(String, Raw)>),
}

impl Raw {
    pub fn record<'a>(fields: impl IntoIterator<Item = (&'a str, Raw)>) -> Raw {
        Raw::Record(fields.into_iter().map(|(name, value)| (name.into(), value)).collect())
    }
}

macro_rules! raw_from_integers {
    ($($t:ty)*) => { $(impl From<$t> for Raw {
        fn from(n: $t) -> Raw { Raw::Int(n.into()) }
    })* };
}
raw_from_integers!(i32 i64 i128 u8 u16 u32 u64);

impl From<&str> for Raw {
    fn from(text: &str) -> Raw {
        Raw::Text(text.into())
    }
}

impl From<String> for Raw {
    fn from(text: String) -> Raw {
        Raw::Text(text)
    }
}

impl<T: Into<Raw>> From<Vec<T>> for Raw {
    fn from(items: Vec<T>) -> Raw {
        Raw::List(items.into_iter().map(Into::into).collect())
    }
}

/// A value of the language, without any unknown.
///
/// Equal values are written in one way only, and they are ordered: this is what a set of
/// rows, a comparison of two versions, or a hash needs.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value {
    Int(i128),
    /// An identifier from outside. `Symbol("Vip")` is not `Choice("Vip")`.
    Symbol(String),
    /// A constructor of a `type`.
    Choice(String, Option<Box<Value>>),
    /// The name of the type, and all its fields, in the order of the declaration.
    Record(String, Vec<(String, Value)>),
    List(Vec<Value>),
}

impl Value {
    /// The tag tells what follows, so no value is the start of another one.
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            Value::Int(n) => {
                out.push(b'i');
                // The sign goes last, so that small negative numbers are short too.
                number(out, ((n << 1) ^ (n >> 127)) as u128);
            }
            Value::Symbol(s) => {
                out.push(b's');
                text(out, s);
            }
            Value::Choice(c, None) => {
                out.push(b'c');
                text(out, c);
            }
            Value::Choice(c, Some(v)) => {
                out.push(b'v');
                text(out, c);
                v.write(out);
            }
            Value::Record(name, fields) => {
                out.push(b'r');
                text(out, name);
                number(out, fields.len() as u128);
                for (field, v) in fields {
                    text(out, field);
                    v.write(out);
                }
            }
            Value::List(items) => {
                out.push(b'l');
                number(out, items.len() as u128);
                items.iter().for_each(|v| v.write(out));
            }
        }
    }

    /// Takes one value from the start. `None` for bytes that `write` cannot give. `depth` is
    /// how many more values can be inside each other.
    fn read(bytes: &mut &[u8], depth: usize) -> Option<Value> {
        let depth = depth.checked_sub(1)?;
        let (tag, rest) = bytes.split_first()?;
        *bytes = rest;
        Some(match tag {
            b'i' => {
                let n = read_number(bytes)?;
                Value::Int((n >> 1) as i128 ^ -((n & 1) as i128))
            }
            b's' => Value::Symbol(read_text(bytes)?),
            b'c' => Value::Choice(read_text(bytes)?, None),
            b'v' => {
                let name = read_text(bytes)?;
                Value::Choice(name, Some(Box::new(Value::read(bytes, depth)?)))
            }
            b'r' => {
                let name = read_text(bytes)?;
                let count = read_number(bytes)?;
                let field = |_| Some((read_text(bytes)?, Value::read(bytes, depth)?));
                Value::Record(name, (0..count).map(field).collect::<Option<_>>()?)
            }
            b'l' => {
                let count = read_number(bytes)?;
                Value::List((0..count).map(|_| Value::read(bytes, depth)).collect::<Option<_>>()?)
            }
            _ => return None,
        })
    }

    /// The term that the evaluator and the emitter use. A symbol keeps its quotes, so it
    /// cannot be confused with a constructor of the same name.
    pub fn term(&self) -> Term {
        match self {
            Value::Int(n) => Term::Int(*n),
            Value::Symbol(s) => Term::Con(format!("{s:?}"), vec![]),
            Value::Choice(c, v) => Term::Con(c.clone(), v.iter().map(|v| v.term()).collect()),
            Value::Record(name, fields) => {
                Term::Con(name.clone(), fields.iter().map(|(_, v)| v.term()).collect())
            }
            Value::List(items) => {
                items.iter().rev().fold(Term::Con(NIL.into(), vec![]), |rest, item| {
                    Term::Con(CONS.into(), vec![item.term(), rest])
                })
            }
        }
    }
}

/// Seven bits in each byte, the smallest first. The high bit says that more follows.
fn number(out: &mut Vec<u8>, mut n: u128) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn read_number(bytes: &mut &[u8]) -> Option<u128> {
    let mut n = 0;
    for shift in (0..128).step_by(7) {
        let (byte, rest) = bytes.split_first()?;
        *bytes = rest;
        let part = u128::from(byte & 127);
        n |= part << shift;
        if byte & 128 == 0 {
            // Each number is written in one way only: no bits lost, no useless byte.
            return (n >> shift == part && (part > 0 || shift == 0)).then_some(n);
        }
    }
    None
}

/// The length, then the text.
fn text(out: &mut Vec<u8>, text: &str) {
    number(out, text.len() as u128);
    out.extend(text.as_bytes());
}

fn read_text(bytes: &mut &[u8]) -> Option<String> {
    let len = usize::try_from(read_number(bytes)?).ok()?;
    let (text, rest) = bytes.split_at_checked(len)?;
    *bytes = rest;
    String::from_utf8(text.to_vec()).ok()
}

/// Writes a value as in a query.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{n}"),
            Value::Symbol(s) => write!(f, "{}", show_symbol(&format!("{s:?}"))),
            Value::Choice(c, None) => write!(f, "{c}"),
            Value::Choice(c, Some(v)) => write!(f, "{c}({v})"),
            Value::Record(_, fields) => {
                write!(f, "{{ ")?;
                for (i, (name, value)) in fields.iter().enumerate() {
                    write!(f, "{}{name}: {value}", if i > 0 { ", " } else { "" })?;
                }
                write!(f, " }}")
            }
            Value::List(items) => {
                write!(f, "[")?;
                separated(f, items)?;
                write!(f, "]")
            }
        }
    }
}

fn separated(f: &mut fmt::Formatter<'_>, values: &[Value]) -> fmt::Result {
    for (i, value) in values.iter().enumerate() {
        write!(f, "{}{value}", if i > 0 { ", " } else { "" })?;
    }
    Ok(())
}

/// One row of an `input`. [`Table::row`] makes one: its values have the right types.
/// Whether it satisfies each `given` depends on the other rows, and is not known here.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Row {
    input: String,
    values: Vec<Value>,
}

impl Row {
    pub fn input(&self) -> &str {
        &self.input
    }

    /// In the order of the declaration.
    pub fn values(&self) -> &[Value] {
        &self.values
    }

    pub fn terms(&self) -> Vec<Term> {
        self.values.iter().map(Value::term).collect()
    }

    /// The same bytes for equal rows of a table, and only for them. The name of the table is
    /// not there. They must not change: they are on disks, and digests come from them.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.values.iter().for_each(|v| v.write(&mut out));
        out
    }

    /// The row that has these bytes, in the table of this `input`. `None` if there is none.
    ///
    /// The bytes tell the values without the program, so old rows can always be read. But
    /// they can have the wrong types for a newer program: [`crate::rules::Rules::world`]
    /// refuses these.
    pub fn read(input: &str, mut bytes: &[u8]) -> Option<Row> {
        let mut values = Vec::new();
        while !bytes.is_empty() {
            values.push(Value::read(&mut bytes, 100)?);
        }
        Some(Row { input: input.into(), values })
    }
}

impl fmt::Display for Row {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.input)?;
        separated(f, &self.values)?;
        write!(f, ")")
    }
}

/// Why a raw value is refused. The source knows the file and the line, and adds them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    /// Where in the row, such as `lines[2].price`.
    pub path: String,
    pub message: String,
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.message)
    }
}

/// What a program expects from outside.
#[derive(Clone, Copy)]
pub struct Schema<'a> {
    program: &'a Program,
}

impl<'a> Schema<'a> {
    pub fn new(program: &'a Program) -> Schema<'a> {
        Schema { program }
    }

    /// Every `input` of the program: a source must say something about each.
    pub fn tables(self) -> impl Iterator<Item = Table<'a>> {
        let inputs = self.program.preds.iter().filter(|(_, p)| p.kind == Kind::Input);
        inputs.map(move |(name, p)| Table { schema: self, name, columns: &p.params })
    }

    /// `None` when the program has no `input` of this name.
    pub fn table(self, name: &str) -> Option<Table<'a>> {
        self.tables().find(|t| t.name == name)
    }

    /// `None` when there is a problem: they are all added to `problems`.
    fn value(self, ty: &Ty, raw: &Raw, path: &str, problems: &mut Vec<Problem>) -> Option<Value> {
        let mut refuse = |expected: String| {
            let message = format!("expected {expected}, found {}", describe(raw));
            problems.push(Problem { path: path.into(), message });
            None
        };
        match (ty, raw) {
            (Ty::Int, Raw::Int(n)) => Some(Value::Int(*n)),
            (Ty::Nat, Raw::Int(n)) if *n >= 0 => Some(Value::Int(*n)),
            (Ty::Int, _) => refuse("an integer".into()),
            (Ty::Nat, _) => refuse("an integer from 0".into()),
            (Ty::List(item), Raw::List(items)) => {
                let items: Vec<_> = (items.iter().enumerate())
                    .map(|(i, raw)| self.value(item, raw, &format!("{path}[{i}]"), problems))
                    .collect();
                items.into_iter().collect::<Option<_>>().map(Value::List)
            }
            (Ty::List(_), _) => refuse("a list".into()),
            (Ty::Named(name), _) => match (&self.program.types[name], raw) {
                (TypeDef::Symbol, Raw::Text(s)) => Some(Value::Symbol(s.clone())),
                (TypeDef::Symbol, _) => refuse(format!("a {name}, written as a text")),
                (TypeDef::Enum(cs), Raw::Text(s)) if cs.contains(&(s.clone(), None)) => {
                    Some(Value::Choice(s.clone(), None))
                }
                (TypeDef::Enum(cs), _) => {
                    // `{"Rate": value}`
                    let mut with_value = cs.iter().filter_map(|(c, ty)| Some((c, ty.as_ref()?)));
                    if let Raw::Record(fields) = raw
                        && let [(name, raw)] = &fields[..]
                        && let Some((_, ty)) = with_value.find(|(c, _)| *c == name)
                    {
                        let path =
                            if path.is_empty() { name.clone() } else { format!("{path}.{name}") };
                        let value = self.value(ty, raw, &path, problems)?;
                        return Some(Value::Choice(name.clone(), Some(Box::new(value))));
                    }
                    let written = cs.iter().map(|(c, ty)| match ty {
                        None => c.clone(),
                        Some(ty) => format!("{{ {c}: {ty} }}"),
                    });
                    refuse(written.collect::<Vec<_>>().join(" or "))
                }
                (TypeDef::Record(Record { fields: types, .. }), Raw::Record(fields)) => {
                    let types = types.iter().map(|(name, ty)| (name.as_str(), ty));
                    let values = self.fields(types, fields, path, problems)?;
                    let args: Vec<Term> = values.iter().map(|(_, v)| v.term()).collect();
                    if let Some(c) = self.program.broken(name, &args) {
                        let shown = self.program.show_lit(&c.lit, &|v| values[v].0.clone());
                        let message = format!("the condition `{}` is false: {shown}", c.name);
                        problems.push(Problem { path: path.into(), message });
                        return None;
                    }
                    Some(Value::Record(name.clone(), values))
                }
                (TypeDef::Record(_), _) => refuse(format!("a record {name}")),
            },
            (Ty::Unknown(_), _) => unreachable!("types are known after the type checker"),
        }
    }

    /// The opposite of [`Value::term`]. A term alone does not tell its type.
    fn value_of(self, term: &Term, ty: &Ty) -> Option<Value> {
        match (ty, term) {
            (Ty::Int, Term::Int(n)) => Some(Value::Int(*n)),
            (Ty::Nat, Term::Int(n)) => (*n >= 0).then_some(Value::Int(*n)),
            (Ty::List(item), _) => {
                let (mut items, mut rest) = (Vec::new(), term);
                while let Term::Con(name, args) = rest {
                    match args.as_slice() {
                        [] if name == NIL => return Some(Value::List(items)),
                        [first, next] if name == CONS => {
                            items.push(self.value_of(first, item)?);
                            rest = next;
                        }
                        _ => return None,
                    }
                }
                None
            }
            (Ty::Named(ty), Term::Con(name, args)) => match &self.program.types[ty] {
                TypeDef::Symbol => unquote(name).map(Value::Symbol),
                TypeDef::Enum(cs) => {
                    let value = match (&cs.iter().find(|(c, _)| c == name)?.1, args.as_slice()) {
                        (None, []) => None,
                        (Some(ty), [t]) => Some(Box::new(self.value_of(t, ty)?)),
                        _ => return None,
                    };
                    Some(Value::Choice(name.clone(), value))
                }
                TypeDef::Record(Record { fields, .. })
                    if name == ty
                        && args.len() == fields.len()
                        && self.program.broken(name, args).is_none() =>
                {
                    let values = fields.iter().zip(args);
                    let values =
                        values.map(|((f, ty), t)| Some((f.clone(), self.value_of(t, ty)?)));
                    Some(Value::Record(name.clone(), values.collect::<Option<_>>()?))
                }
                TypeDef::Record(_) => None,
            },
            _ => None,
        }
    }

    /// Each field exactly once, in the order of the declaration.
    fn fields<'t>(
        self,
        types: impl Iterator<Item = (&'t str, &'t Ty)>,
        fields: &[(String, Raw)],
        path: &str,
        problems: &mut Vec<Problem>,
    ) -> Option<Vec<(String, Value)>> {
        let at = |name: &str| if path.is_empty() { name.into() } else { format!("{path}.{name}") };
        let problem = |problems: &mut Vec<Problem>, name: &str, message: &str| {
            problems.push(Problem { path: at(name), message: message.into() });
        };
        let mut known = Vec::new();
        let mut values = Vec::new();
        for (name, ty) in types {
            known.push(name);
            let mut found = fields.iter().filter(|(n, _)| n == name);
            let value = found.next().map(|(_, raw)| self.value(ty, raw, &at(name), problems));
            if value.is_none() {
                problem(problems, name, "missing");
            }
            if found.next().is_some() {
                problem(problems, name, "given twice");
            }
            values.push(value.flatten().map(|v| (name.to_string(), v)));
        }
        for (name, _) in fields.iter().filter(|(n, _)| !known.contains(&n.as_str())) {
            problem(problems, name, "not declared in the program");
        }
        values.into_iter().collect()
    }
}

/// One `input` of the program.
#[derive(Clone, Copy)]
pub struct Table<'a> {
    schema: Schema<'a>,
    name: &'a str,
    columns: &'a [Var],
}

impl<'a> Table<'a> {
    pub fn name(self) -> &'a str {
        self.name
    }

    pub fn columns(self) -> impl Iterator<Item = (&'a str, &'a Ty)> {
        self.columns.iter().map(|v| (v.name.as_str(), &v.ty))
    }

    /// Checks a row, whose columns are named and come in any order. All the problems are
    /// reported, not only the first one.
    pub fn row<N: Into<String>>(
        self,
        columns: impl IntoIterator<Item = (N, Raw)>,
    ) -> Result<Row, Vec<Problem>> {
        let columns: Vec<_> = columns.into_iter().map(|(n, raw)| (n.into(), raw)).collect();
        let mut problems = Vec::new();
        let values = self.schema.fields(self.columns(), &columns, "", &mut problems);
        match values {
            Some(values) if problems.is_empty() => Ok(Row {
                input: self.name.into(),
                values: values.into_iter().map(|(_, v)| v).collect(),
            }),
            _ => Err(problems),
        }
    }

    /// The row whose terms are these, or `None` if one has a wrong type. The opposite of
    /// [`Row::terms`].
    pub(crate) fn row_of(self, terms: &[Term]) -> Option<Row> {
        if terms.len() != self.columns.len() {
            return None;
        }
        let values = terms.iter().zip(self.columns).map(|(t, c)| self.schema.value_of(t, &c.ty));
        Some(Row { input: self.name.into(), values: values.collect::<Option<_>>()? })
    }
}

fn describe(raw: &Raw) -> String {
    match raw {
        Raw::Int(n) => n.to_string(),
        Raw::Text(s) => format!("{s:?}"),
        Raw::List(_) => "a list".into(),
        Raw::Record(_) => "a record".into(),
    }
}
