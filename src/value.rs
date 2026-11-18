//! The value model comes from `pgc-ri2-snapshot-format`. This module adds the printing the reference
//! checker uses, so both readers write the same report.

use std::fmt::Write;

pub use pgc_ri2_snapshot_format::{Map, Value};

/// The value as the reference checker prints it with `repr`, so both reports read the same.
pub fn repr(v: &Value) -> String {
    match v {
        Value::Str(s) => repr_str(s),
        Value::Int(i) => i.to_string(),
        Value::Bool(b) => if *b { "True".into() } else { "False".into() },
        Value::List(l) => format!("[{}]", l.iter().map(repr).collect::<Vec<_>>().join(", ")),
        Value::Map(m) => format!(
            "{{{}}}",
            m.0.iter().map(|(k, v)| format!("{}: {}", repr_str(k), repr(v))).collect::<Vec<_>>().join(", ")
        ),
    }
}

pub fn repr_str(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::new();
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// The value as the reference checker prints it inside a sentence: words bare, the rest as `repr`.
pub fn show(v: Option<&Value>) -> String {
    match v {
        None => "None".into(),
        Some(Value::Str(s)) => s.clone(),
        Some(other) => repr(other),
    }
}
