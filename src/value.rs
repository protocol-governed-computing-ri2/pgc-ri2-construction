//! The value model comes from `pgc-ri2-snapshot-format`. This module adds the printing the reference
//! checker uses, so both readers write the same report.


pub use pgc_ri2_conditions::repr_str;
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


/// The value as the reference checker prints it inside a sentence: words bare, the rest as `repr`.
pub fn show(v: Option<&Value>) -> String {
    match v {
        None => "None".into(),
        Some(Value::Str(s)) => s.clone(),
        Some(other) => repr(other),
    }
}
