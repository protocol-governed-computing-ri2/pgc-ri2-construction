//! The condition language: a small subset of the Common Expression Language (CEL), and the runner
//! that applies the conditions constitutions define. It matches `tools/condition_language.py` in
//! `pgc-ri2-transformation`, and `doc/CONDITION_LANGUAGE.md` there defines it.
//!
//! A constitution's `conditions` field states each rule that spans artifacts as data. A finding
//! arises for each subject, and each item of `each`, where `check` is false. `&&` and `||` evaluate
//! left to right and stop early. Any other error stops construction as a fault: an error never
//! passes a rule.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::fields::{is_identity, Finding, Index};
use crate::value::{repr_str, Value};

/// A value an expression works on. Lists and mappings are shared, so reading a field copies nothing.
#[derive(Clone, Debug)]
pub enum V {
    Null,
    Bool(bool),
    Int(i64),
    Str(Rc<str>),
    List(Rc<Vec<V>>),
    Map(Rc<Vec<(String, V)>>),
}

impl PartialEq for V {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (V::Null, V::Null) => true,
            (V::Bool(a), V::Bool(b)) => a == b,
            (V::Int(a), V::Int(b)) => a == b,
            (V::Str(a), V::Str(b)) => a == b,
            (V::List(a), V::List(b)) => a == b,
            (V::Map(a), V::Map(b)) => a.len() == b.len() && a.iter().all(|(k, v)| field(b, k) == Some(v)),
            _ => false,
        }
    }
}

fn field<'a>(m: &'a [(String, V)], key: &str) -> Option<&'a V> {
    m.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

pub fn from_value(v: &Value) -> V {
    match v {
        Value::Str(s) => V::Str(s.as_str().into()),
        Value::Int(i) => V::Int(*i),
        Value::Bool(b) => V::Bool(*b),
        Value::List(l) => V::List(Rc::new(l.iter().map(from_value).collect())),
        Value::Map(m) => V::Map(Rc::new(m.0.iter().map(|(k, v)| (k.clone(), from_value(v))).collect())),
    }
}

fn s(x: &str) -> V {
    V::Str(x.into())
}

/// The value as Python's `repr` prints it, inside a list or a mapping.
fn py_repr(v: &V) -> String {
    match v {
        V::Null => "None".into(),
        V::Bool(b) => if *b { "True".into() } else { "False".into() },
        V::Int(i) => i.to_string(),
        V::Str(x) => repr_str(x),
        V::List(l) => format!("[{}]", l.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        V::Map(m) => format!("{{{}}}", m.iter().map(|(k, v)| format!("{}: {}", repr_str(k), py_repr(v))).collect::<Vec<_>>().join(", ")),
    }
}

/// The value as a message shows it: words bare, `None`, `true` and `false`, the rest as `repr`.
pub fn text_of(v: &V) -> String {
    match v {
        V::Null => "None".into(),
        V::Bool(b) => if *b { "true".into() } else { "false".into() },
        V::Int(i) => i.to_string(),
        V::Str(x) => x.to_string(),
        other => py_repr(other),
    }
}

fn short(v: &V, n: usize) -> String {
    text_of(v).chars().take(n).collect()
}

// ---------- reading an expression ----------

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Num(i64),
    Str(String),
    Name(String),
    Op(&'static str),
    End,
}

const OPS: [&str; 25] = ["&&", "||", "==", "!=", "<=", ">=", "-", "+", "*", "/", "%", "<", ">", "!", "?", ":", ".", ",", "(", ")", "[", "]", "{", "}", "\u{0}"];

fn tokens(text: &str) -> Result<Vec<Tok>, String> {
    let c: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if ch.is_whitespace() {
            i += 1;
        } else if ch.is_ascii_digit() {
            let start = i;
            while i < c.len() && c[i].is_ascii_digit() {
                i += 1;
            }
            let n: String = c[start..i].iter().collect();
            out.push(Tok::Num(n.parse().map_err(|_| format!("cannot read {n}"))?));
        } else if ch == '"' || ch == '\'' {
            let mut v = String::new();
            i += 1;
            loop {
                let Some(&x) = c.get(i) else { return Err("a string is never closed".into()) };
                if x == ch {
                    i += 1;
                    break;
                }
                if x == '\\' {
                    let e = *c.get(i + 1).ok_or("a string ends inside an escape")?;
                    v.push(match e { 'n' => '\n', 't' => '\t', 'r' => '\r', other => other });
                    i += 2;
                } else {
                    v.push(x);
                    i += 1;
                }
            }
            out.push(Tok::Str(v));
        } else if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == '_') {
                i += 1;
            }
            out.push(Tok::Name(c[start..i].iter().collect()));
        } else {
            let two: String = c[i..(i + 2).min(c.len())].iter().collect();
            let op = OPS.iter().find(|o| o.len() == 2 && **o == two).or_else(|| OPS.iter().find(|o| o.len() == 1 && o.starts_with(ch)));
            match op {
                Some(o) if *o != "\u{0}" => {
                    out.push(Tok::Op(o));
                    i += o.len();
                }
                _ => return Err(format!("cannot read {:?}", c[i..(i + 20).min(c.len())].iter().collect::<String>())),
            }
        }
    }
    out.push(Tok::End);
    Ok(out)
}

#[derive(Debug)]
enum Node {
    Lit(V),
    Var(String),
    List(Vec<Node>),
    Map(Vec<(Node, Node)>),
    Get(Box<Node>, String),
    Index(Box<Node>, Box<Node>),
    Cond(Box<Node>, Box<Node>, Box<Node>),
    Not(Box<Node>),
    Neg(Box<Node>),
    Bin(&'static str, Box<Node>, Box<Node>),
    Call(String, Vec<Node>),
}

fn level(op: &str) -> Option<u8> {
    Some(match op {
        "||" => 1,
        "&&" => 2,
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "in" => 3,
        "+" | "-" => 4,
        "*" | "/" | "%" => 5,
        _ => return None,
    })
}

struct Parser {
    t: Vec<Tok>,
    i: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.t[self.i]
    }
    fn next(&mut self) -> Tok {
        self.i += 1;
        self.t[self.i - 1].clone()
    }
    fn expect(&mut self, op: &str) -> Result<(), String> {
        match self.next() {
            Tok::Op(o) if o == op => Ok(()),
            other => Err(format!("expected {op}, found {other:?}")),
        }
    }
    fn is(&self, op: &str) -> bool {
        matches!(self.peek(), Tok::Op(o) if *o == op)
    }
    fn ternary(&mut self) -> Result<Node, String> {
        let cond = self.binary(1)?;
        if self.is("?") {
            self.next();
            let a = self.ternary()?;
            self.expect(":")?;
            let b = self.ternary()?;
            return Ok(Node::Cond(Box::new(cond), Box::new(a), Box::new(b)));
        }
        Ok(cond)
    }
    fn binary(&mut self, min: u8) -> Result<Node, String> {
        let mut left = self.unary()?;
        loop {
            let op: &'static str = match self.peek() {
                Tok::Op(o) => o,
                Tok::Name(n) if n == "in" => "in",
                _ => return Ok(left),
            };
            match level(op) {
                Some(l) if l >= min => {
                    self.next();
                    let right = self.binary(l + 1)?;
                    left = Node::Bin(op, Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }
    fn unary(&mut self) -> Result<Node, String> {
        if self.is("!") {
            self.next();
            return Ok(Node::Not(Box::new(self.unary()?)));
        }
        if self.is("-") {
            self.next();
            return Ok(Node::Neg(Box::new(self.unary()?)));
        }
        let p = self.primary()?;
        self.postfix(p)
    }
    fn args(&mut self) -> Result<Vec<Node>, String> {
        self.expect("(")?;
        let mut out = Vec::new();
        while !self.is(")") {
            out.push(self.ternary()?);
            if self.is(",") {
                self.next();
            }
        }
        self.expect(")")?;
        Ok(out)
    }
    fn postfix(&mut self, mut node: Node) -> Result<Node, String> {
        loop {
            if self.is(".") {
                self.next();
                let Tok::Name(name) = self.next() else { return Err("expected a name after .".into()) };
                node = if self.is("(") {
                    let mut a = vec![node];
                    a.extend(self.args()?);
                    Node::Call(name, a)
                } else {
                    Node::Get(Box::new(node), name)
                };
            } else if self.is("[") {
                self.next();
                let key = self.ternary()?;
                self.expect("]")?;
                node = Node::Index(Box::new(node), Box::new(key));
            } else {
                return Ok(node);
            }
        }
    }
    fn primary(&mut self) -> Result<Node, String> {
        match self.next() {
            Tok::Num(n) => Ok(Node::Lit(V::Int(n))),
            Tok::Str(x) => Ok(Node::Lit(s(&x))),
            Tok::Name(n) => Ok(match n.as_str() {
                "true" => Node::Lit(V::Bool(true)),
                "false" => Node::Lit(V::Bool(false)),
                "null" => Node::Lit(V::Null),
                _ if self.is("(") => Node::Call(n, self.args()?),
                _ => Node::Var(n),
            }),
            Tok::Op("(") => {
                let n = self.ternary()?;
                self.expect(")")?;
                Ok(n)
            }
            Tok::Op("[") => {
                let mut items = Vec::new();
                while !self.is("]") {
                    items.push(self.ternary()?);
                    if self.is(",") {
                        self.next();
                    }
                }
                self.expect("]")?;
                Ok(Node::List(items))
            }
            Tok::Op("{") => {
                let mut pairs = Vec::new();
                while !self.is("}") {
                    let k = self.ternary()?;
                    self.expect(":")?;
                    pairs.push((k, self.ternary()?));
                    if self.is(",") {
                        self.next();
                    }
                }
                self.expect("}")?;
                Ok(Node::Map(pairs))
            }
            other => Err(format!("unexpected {other:?}")),
        }
    }
}

fn parse(text: &str) -> Result<Node, String> {
    let mut p = Parser { t: tokens(text)?, i: 0 };
    let n = p.ternary()?;
    match p.peek() {
        Tok::End => Ok(n),
        other => Err(format!("unexpected {other:?} after the expression")),
    }
}

// ---------- evaluating an expression ----------

/// What a condition can read, besides its own names.
pub struct Ctx {
    admitted: V,
    globals: Vec<(String, V)>,
    by_kind: RefCell<HashMap<String, V>>,
}

/// The names an expression has bound, newest first. Binding a name shares the rest of the list.
enum Env {
    Nil,
    Bind(String, V, Rc<Env>),
}

fn bind(env: &Rc<Env>, name: &str, value: V) -> Rc<Env> {
    Rc::new(Env::Bind(name.to_string(), value, env.clone()))
}

fn look(env: &Rc<Env>, ctx: &Ctx, name: &str) -> Option<V> {
    let mut at: &Env = env;
    while let Env::Bind(n, v, rest) = at {
        if n == name {
            return Some(v.clone());
        }
        at = rest;
    }
    ctx.globals.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone())
}

fn truth(v: V) -> Result<bool, String> {
    match v {
        V::Bool(b) => Ok(b),
        other => Err(format!("expected true or false, found {}", short(&other, 40))),
    }
}

fn get_path(v: &V, path: &str) -> V {
    let mut at = v.clone();
    for step in path.split('.') {
        at = match &at {
            V::Map(m) => match field(m, step) {
                Some(x) => x.clone(),
                None => return V::Null,
            },
            _ => return V::Null,
        };
    }
    at
}

fn list(v: &V, what: &str) -> Result<Rc<Vec<V>>, String> {
    match v {
        V::List(l) => Ok(l.clone()),
        other => Err(format!("{what} needs a list, found {}", short(other, 40))),
    }
}

fn st(v: &V, what: &str) -> Result<Rc<str>, String> {
    match v {
        V::Str(x) => Ok(x.clone()),
        other => Err(format!("{what} needs a string, found {}", short(other, 40))),
    }
}

fn sorted_by_text(mut items: Vec<V>) -> Vec<V> {
    items.sort_by_key(text_of);
    items
}

fn references(decl: &V, skip: &V) -> Vec<V> {
    let skip: Vec<String> = match skip {
        V::List(l) => l.iter().map(text_of).collect(),
        _ => Vec::new(),
    };
    let mut found: Vec<String> = Vec::new();
    fn walk(v: &V, found: &mut Vec<String>) {
        match v {
            V::Str(x) if is_identity(x) => {
                if !found.iter().any(|f| f.as_str() == &**x) {
                    found.push(x.to_string());
                }
            }
            V::List(l) => l.iter().for_each(|x| walk(x, found)),
            V::Map(m) => m.iter().for_each(|(_, x)| walk(x, found)),
            _ => {}
        }
    }
    match decl {
        V::Map(m) => m.iter().filter(|(k, _)| !skip.contains(k)).for_each(|(_, x)| walk(x, &mut found)),
        other => walk(other, &mut found),
    }
    found.sort();
    found.into_iter().map(|x| s(&x)).collect()
}

fn call(name: &str, a: &[V], ctx: &Ctx) -> Result<V, String> {
    let arg = |i: usize| a.get(i).cloned().ok_or_else(|| format!("{name}() takes more arguments"));
    Ok(match name {
        "size" => V::Int(match &arg(0)? {
            V::List(l) => l.len(),
            V::Map(m) => m.len(),
            V::Str(x) => x.chars().count(),
            other => return Err(format!("size() cannot measure {}", short(other, 40))),
        } as i64),
        "string" => s(&text_of(&arg(0)?)),
        "get" => get_path(&arg(0)?, &st(&arg(1)?, "get()")?),
        "lookup" => {
            let (items, key, value, f) = (arg(0)?, st(&arg(1)?, "lookup()")?, arg(2)?, st(&arg(3)?, "lookup()")?);
            let mut found = V::Null;
            if let V::List(l) = items {
                for e in l.iter() {
                    if let V::Map(m) = e {
                        if field(m, &key).cloned().unwrap_or(V::Null) == value {
                            found = field(m, &f).cloned().unwrap_or(V::Null);
                        }
                    }
                }
            }
            found
        }
        "keys" => V::List(Rc::new(match &arg(0)? { V::Map(m) => m.iter().map(|(k, _)| s(k)).collect(), _ => Vec::new() })),
        "values" => V::List(Rc::new(match &arg(0)? { V::Map(m) => m.iter().map(|(_, v)| v.clone()).collect(), _ => Vec::new() })),
        "as_list" => match arg(0)? { l @ V::List(_) => l, _ => V::List(Rc::new(Vec::new())) },
        "join" => {
            let sep = st(&arg(1)?, "join()")?;
            s(&list(&arg(0)?, "join()")?.iter().map(text_of).collect::<Vec<_>>().join(&sep))
        }
        "sorted" => V::List(Rc::new(sorted_by_text(list(&arg(0)?, "sorted()")?.to_vec()))),
        "distinct" => {
            let mut out: Vec<V> = Vec::new();
            for x in list(&arg(0)?, "distinct()")?.iter() {
                if !out.contains(x) {
                    out.push(x.clone());
                }
            }
            V::List(Rc::new(out))
        }
        "duplicates" => {
            let items = list(&arg(0)?, "duplicates()")?;
            let mut out: Vec<V> = Vec::new();
            for x in items.iter() {
                if items.iter().filter(|y| *y == x).count() > 1 && !out.contains(x) {
                    out.push(x.clone());
                }
            }
            V::List(Rc::new(sorted_by_text(out)))
        }
        "count" => {
            let v = arg(1)?;
            V::Int(list(&arg(0)?, "count()")?.iter().filter(|x| **x == v).count() as i64)
        }
        "flatten" => V::List(Rc::new(list(&arg(0)?, "flatten()")?.iter().flat_map(|x| match x {
            V::List(l) => l.to_vec(),
            other => vec![other.clone()],
        }).collect())),
        "upper" => s(&st(&arg(0)?, "upper()")?.to_uppercase()),
        "starts_with" => V::Bool(match (&arg(0)?, &arg(1)?) {
            (V::Str(x), V::Str(p)) => x.starts_with(&**p),
            (V::Str(_), other) => return Err(format!("starts_with() needs a string prefix, found {}", short(other, 40))),
            _ => false,
        }),
        "identity_name" => {
            let i = st(&arg(0)?, "identity_name()")?;
            let after = i.split_once("::").map(|(_, n)| n).ok_or("identity_name() needs an identity")?;
            let rest = after.split_once('_').map(|(_, r)| r).ok_or("identity_name() needs a code")?;
            let cut = rest.rfind("_V").filter(|&p| p + 2 < rest.len() && rest[p + 2..].chars().all(|c| c.is_ascii_digit()));
            s(match cut { Some(p) => &rest[..p], None => rest })
        }
        "references" => V::List(Rc::new(references(&arg(0)?, &arg(1)?))),
        "artifacts" => {
            let kind = st(&arg(0)?, "artifacts()")?;
            if let Some(v) = ctx.by_kind.borrow().get(&*kind) {
                return Ok(v.clone());
            }
            let found = match &ctx.admitted {
                V::Map(m) => m.iter().filter(|(_, b)| get_path(b, "envelope.kind") == s(&kind)).map(|(_, b)| b.clone()).collect(),
                _ => Vec::new(),
            };
            let v = V::List(Rc::new(found));
            ctx.by_kind.borrow_mut().insert(kind.to_string(), v.clone());
            v
        }
        other => return Err(format!("unknown function {other}")),
    })
}

fn eval(n: &Node, sc: &Rc<Env>, ctx: &Ctx) -> Result<V, String> {
    Ok(match n {
        Node::Lit(v) => v.clone(),
        Node::Var(x) => look(sc, ctx, x).ok_or_else(|| format!("unknown name {x}"))?,
        Node::List(items) => V::List(Rc::new(items.iter().map(|x| eval(x, sc, ctx)).collect::<Result<_, _>>()?)),
        Node::Map(pairs) => {
            let mut m = Vec::new();
            for (k, v) in pairs {
                let key = text_of(&eval(k, sc, ctx)?);
                m.push((key, eval(v, sc, ctx)?));
            }
            V::Map(Rc::new(m))
        }
        Node::Get(base, f) => match eval(base, sc, ctx)? {
            V::Map(m) => field(&m, f).cloned().ok_or_else(|| format!("no field {f} in {}", short(&V::Map(m.clone()), 60)))?,
            other => return Err(format!("no field {f} in {}", short(&other, 60))),
        },
        Node::Index(base, key) => {
            let (b, k) = (eval(base, sc, ctx)?, eval(key, sc, ctx)?);
            match (&b, &k) {
                (V::List(l), V::Int(i)) if *i >= 0 && (*i as usize) < l.len() => l[*i as usize].clone(),
                (V::Map(m), V::Str(x)) if field(m, x).is_some() => field(m, x).unwrap().clone(),
                _ => return Err(format!("no entry {}", text_of(&k))),
            }
        }
        Node::Cond(c, a, b) => {
            if truth(eval(c, sc, ctx)?)? { eval(a, sc, ctx)? } else { eval(b, sc, ctx)? }
        }
        Node::Not(x) => V::Bool(!truth(eval(x, sc, ctx)?)?),
        Node::Neg(x) => match eval(x, sc, ctx)? {
            V::Int(i) => V::Int(-i),
            other => return Err(format!("- cannot negate {}", short(&other, 30))),
        },
        Node::Bin("&&", a, b) => V::Bool(truth(eval(a, sc, ctx)?)? && truth(eval(b, sc, ctx)?)?),
        Node::Bin("||", a, b) => V::Bool(truth(eval(a, sc, ctx)?)? || truth(eval(b, sc, ctx)?)?),
        Node::Bin(op, a, b) => {
            let (x, y) = (eval(a, sc, ctx)?, eval(b, sc, ctx)?);
            match (*op, &x, &y) {
                ("==", _, _) => V::Bool(x == y),
                ("!=", _, _) => V::Bool(x != y),
                ("in", _, V::List(l)) => V::Bool(l.contains(&x)),
                ("in", V::Str(k), V::Map(m)) => V::Bool(field(m, k).is_some()),
                ("in", _, V::Map(_)) => V::Bool(false),
                ("in", _, other) => return Err(format!("in needs a list or a map, found {}", short(other, 40))),
                ("+", V::Int(p), V::Int(q)) => V::Int(p + q),
                ("+", V::Str(p), V::Str(q)) => s(&format!("{p}{q}")),
                ("+", V::List(p), V::List(q)) => V::List(Rc::new(p.iter().chain(q.iter()).cloned().collect())),
                ("-", V::Int(p), V::Int(q)) => V::Int(p - q),
                ("*", V::Int(p), V::Int(q)) => V::Int(p * q),
                ("/", V::Int(p), V::Int(q)) if *q != 0 => V::Int(p.div_euclid(*q)),
                ("%", V::Int(p), V::Int(q)) if *q != 0 => V::Int(p.rem_euclid(*q)),
                ("<", V::Int(p), V::Int(q)) => V::Bool(p < q),
                ("<=", V::Int(p), V::Int(q)) => V::Bool(p <= q),
                (">", V::Int(p), V::Int(q)) => V::Bool(p > q),
                (">=", V::Int(p), V::Int(q)) => V::Bool(p >= q),
                ("<", V::Str(p), V::Str(q)) => V::Bool(p < q),
                ("<=", V::Str(p), V::Str(q)) => V::Bool(p <= q),
                (">", V::Str(p), V::Str(q)) => V::Bool(p > q),
                (">=", V::Str(p), V::Str(q)) => V::Bool(p >= q),
                _ => return Err(format!("{op} cannot combine {} and {}", short(&x, 30), short(&y, 30))),
            }
        }
        Node::Call(name, args) => {
            if name == "has" {
                let Some(Node::Get(base, f)) = args.first() else { return Err("has() takes a field selection".into()) };
                return Ok(V::Bool(matches!(eval(base, sc, ctx)?, V::Map(m) if field(&m, f).is_some())));
            }
            if ["all", "exists", "filter", "map"].contains(&name.as_str()) && args.len() == 3 {
                let items = list(&eval(&args[0], sc, ctx)?, &format!("{name}()"))?;
                let Node::Var(var) = &args[1] else { return Err(format!("{name}() needs a variable name")) };
                let mut results = Vec::with_capacity(items.len());
                for item in items.iter() {
                    results.push((item.clone(), eval(&args[2], &bind(sc, var, item.clone()), ctx)?));
                }
                return Ok(match name.as_str() {
                    "all" => {
                        let mut ok = true;
                        for (_, r) in results {
                            ok &= truth(r)?;
                        }
                        V::Bool(ok)
                    }
                    "exists" => {
                        let mut ok = false;
                        for (_, r) in results {
                            ok |= truth(r)?;
                        }
                        V::Bool(ok)
                    }
                    "filter" => {
                        let mut out = Vec::new();
                        for (item, r) in results {
                            if truth(r)? {
                                out.push(item);
                            }
                        }
                        V::List(Rc::new(out))
                    }
                    _ => V::List(Rc::new(results.into_iter().map(|(_, r)| r).collect())),
                });
            }
            let values = args.iter().map(|x| eval(x, sc, ctx)).collect::<Result<Vec<_>, _>>()?;
            call(name, &values, ctx).map_err(|e| if e.starts_with("unknown function") { e } else { format!("{name}(): {e}") })?
        }
    })
}

// ---------- applying the conditions ----------

pub struct Rule {
    condition: String,
    kind: Option<String>,
    lets: Vec<(String, Node)>,
    when: Option<Node>,
    each: Option<Node>,
    check: Node,
    blame: Option<Node>,
    at: String,
    says: Node,
}

fn text(v: &Value, key: &str) -> Option<String> {
    v.get(key).and_then(Value::as_str).map(String::from)
}

/// Every condition the admitted constitutions define for the point `over`, in admission order.
pub fn conditions_in(admitted: &Index, over: &str) -> Result<Vec<Rule>, String> {
    let mut out = Vec::new();
    for (_, b) in admitted.iter() {
        if b.at(&["envelope", "kind"]).and_then(Value::as_str) != Some("platform_constitution") {
            continue;
        }
        for c in b.at(&["declaration", "conditions"]).map(Value::list).unwrap_or(&[]) {
            if text(c, "over").as_deref() != Some(over) {
                continue;
            }
            let name = text(c, "condition").unwrap_or_default();
            let expr = |key: &str| -> Result<Option<Node>, String> {
                text(c, key).map(|t| parse(&t).map_err(|e| format!("condition {name}: {key}: {e}"))).transpose()
            };
            let mut lets = Vec::new();
            for l in c.get("let").map(Value::list).unwrap_or(&[]) {
                let n = text(l, "name").unwrap_or_default();
                lets.push((n.clone(), parse(&text(l, "value").unwrap_or_default()).map_err(|e| format!("condition {name}: let {n}: {e}"))?));
            }
            out.push(Rule {
                kind: text(c, "kind"),
                lets,
                when: expr("when")?,
                each: expr("each")?,
                check: expr("check")?.ok_or(format!("condition {name} has no check"))?,
                blame: expr("blame")?,
                at: text(c, "at").unwrap_or_default(),
                says: expr("says")?.ok_or(format!("condition {name} says nothing"))?,
                condition: name,
            });
        }
    }
    Ok(out)
}

/// The names a condition reads, besides `x` and `it`.
/// The conditions this construction's own code reports: the field language's, and those of its own
/// steps. Every other condition is data in a constitution. Conditions read the list as `built_in`.
const BUILT_IN: [&str; 17] = [
    "block_part_missing_or_unlisted", "candidate_declares_no_identity", "candidate_differs_from_proposal",
    "candidate_has_no_block_or_more_than_one", "declaration_field_not_defined_by_kind",
    "declaration_value_misfits_contract", "envelope_field_missing_or_unlisted", "envelope_value_misfits_definition",
    "identity_kept_while_canonical_form_changed", "kind_absent_or_unregistered", "proposal_carries_policy_artifact",
    "reference_has_no_exact_match_in_index", "reference_to_superseded_identity", "transform_reaches_an_effecting_capability",
    "two_candidates_declare_one_identity", "version_raised_without_semantic_change", "vocabulary_not_named_by_profile",
];

pub fn context(admitted: &Index, vocabulary: &str, profile: &str, proposed: &[Value]) -> Ctx {
    let all = V::Map(Rc::new(admitted.iter().map(|(i, b)| (i.clone(), from_value(b))).collect()));
    let vocab = admitted.get(vocabulary).and_then(|v| v.get("declaration")).map(from_value).unwrap_or(V::Null);
    Ctx {
        globals: vec![
            ("admitted".into(), all.clone()),
            ("vocab".into(), vocab),
            ("vocabulary_id".into(), s(vocabulary)),
            ("profile_id".into(), s(profile)),
            ("proposed".into(), V::List(Rc::new(proposed.iter().map(from_value).collect()))),
            ("built_in".into(), V::List(Rc::new(BUILT_IN.iter().map(|c| s(c)).collect()))),
        ],
        admitted: all,
        by_kind: RefCell::new(HashMap::new()),
    }
}

/// Run each rule over the subjects. Return (blamed identity, finding) pairs. A rule blames its
/// subject unless it says otherwise. A rule that cannot be evaluated is a fault.
pub fn apply(rules: &[Rule], subjects: &[&Value], ctx: &Ctx) -> Result<Vec<(String, Finding)>, String> {
    let mut out = Vec::new();
    for rule in rules {
        for subject in subjects {
            if let Some(k) = &rule.kind {
                if subject.at(&["envelope", "kind"]).and_then(Value::as_str) != Some(k.as_str()) {
                    continue;
                }
            }
            let x = from_value(subject);
            let fault = |e: String| format!("condition {} on {}: {e}", rule.condition, text_of(&get_path(&x, "envelope.identity")));
            let mut env = bind(&Rc::new(Env::Nil), "x", x.clone());
            for (n, node) in &rule.lets {
                let v = eval(node, &env, ctx).map_err(fault)?;
                env = bind(&env, n, v);
            }
            if let Some(w) = &rule.when {
                if !truth(eval(w, &env, ctx).map_err(fault)?).map_err(fault)? {
                    continue;
                }
            }
            let items: Vec<V> = match &rule.each {
                Some(e) => list(&eval(e, &env, ctx).map_err(fault)?, "each").map_err(fault)?.to_vec(),
                None => vec![V::Null],
            };
            for it in items {
                let inner = bind(&env, "it", it);
                if truth(eval(&rule.check, &inner, ctx).map_err(fault)?).map_err(fault)? {
                    continue;
                }
                let says = text_of(&eval(&rule.says, &inner, ctx).map_err(fault)?);
                let blamed: Vec<String> = match &rule.blame {
                    Some(b) => list(&eval(b, &inner, ctx).map_err(fault)?, "blame").map_err(fault)?.iter().map(text_of).collect(),
                    None => vec![text_of(&get_path(&x, "envelope.identity"))],
                };
                for who in blamed {
                    out.push((who, (rule.condition.clone(), rule.at.clone(), says.clone())));
                }
            }
        }
    }
    Ok(out)
}
