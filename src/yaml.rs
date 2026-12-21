//! The YAML subset the lane artifacts use, and nothing more. Anything outside it is refused.
//! The subset is the one `tools/lanes/check_lanes.py` in `pgc-ri2-transformation` reads.

use crate::value::{Map, Value};

fn split_flow(s: &str) -> Vec<String> {
    let (mut parts, mut depth, mut cur, mut quote) = (Vec::new(), 0i32, String::new(), None::<char>);
    for ch in s.chars() {
        if let Some(q) = quote {
            cur.push(ch);
            if ch == q {
                quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => quote = Some(ch),
            '[' | '{' => depth += 1,
            ']' | '}' => depth -= 1,
            _ => {}
        }
        if ch == ',' && depth == 0 {
            parts.push(cur.trim().to_string());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur.trim().to_string());
    }
    parts
}

fn is_int(s: &str) -> bool {
    let d = s.strip_prefix('-').unwrap_or(s);
    !d.is_empty() && d.chars().all(|c| c.is_ascii_digit())
}

pub fn scalar(s: &str) -> Result<Value, String> {
    let s = s.trim();
    if s.starts_with('[') && s.ends_with(']') && s.len() >= 2 {
        return split_flow(&s[1..s.len() - 1]).iter().map(|p| scalar(p)).collect::<Result<_, _>>().map(Value::List);
    }
    if s.starts_with('{') && s.ends_with('}') && s.len() >= 2 {
        let mut out = Map::default();
        for p in split_flow(&s[1..s.len() - 1]) {
            let (k, v) = p.split_once(':').ok_or_else(|| format!("a flow mapping entry has no key: {p:?}"))?;
            out.insert(k.trim().to_string(), scalar(v)?);
        }
        return Ok(Value::Map(out));
    }
    let b = s.as_bytes();
    if b.len() >= 2 && b[0] == b[b.len() - 1] && (b[0] == b'"' || b[0] == b'\'') {
        return Ok(Value::Str(s[1..s.len() - 1].to_string()));
    }
    if s == "true" || s == "false" {
        return Ok(Value::Bool(s == "true"));
    }
    // a whole number: ASCII digits within the range the canonical form keeps exactly, as the
    // checker reads one; anything else stays text (H15)
    if is_int(s) {
        if let Ok(i) = s.parse::<i64>() {
            if i.unsigned_abs() <= (1u64 << 53) - 1 {
                return Ok(Value::Int(i));
            }
        }
    }
    Ok(Value::Str(s.to_string()))
}

fn indent_of(line: &str) -> usize {
    line.len() - line.trim_start_matches(' ').len()
}

/// `key:` then a space or the end of the line, where the key starts with a letter or underscore.
fn starts_with_key(rest: &str) -> bool {
    let mut chars = rest.char_indices();
    match chars.next() {
        Some((_, c)) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    for (i, c) in chars {
        if c == ':' {
            let after = &rest[i + 1..];
            return after.is_empty() || after.starts_with(' ');
        }
        if !(c.is_ascii_alphanumeric() || c == '_' || c == '.') {
            return false;
        }
    }
    false
}

fn parse(lines: &mut Vec<String>, mut i: usize, indent: usize) -> Result<(Value, usize), String> {
    let dash = format!("{}- ", " ".repeat(indent));
    if i < lines.len() && lines[i].starts_with(&dash) {
        let mut out = Vec::new();
        while i < lines.len() && lines[i].starts_with(&dash) {
            let rest = lines[i][indent + 2..].to_string();
            if starts_with_key(&rest) {
                // A block mapping as a list item: read it as a mapping indented past the dash.
                lines[i] = format!("{}{}", " ".repeat(indent + 2), rest);
                let (item, next) = parse(lines, i, indent + 2)?;
                out.push(item);
                i = next;
            } else {
                out.push(scalar(&rest)?);
                i += 1;
            }
        }
        return Ok((Value::List(out), i));
    }
    let mut out = Map::default();
    while i < lines.len() {
        let line = lines[i].clone();
        let ind = indent_of(&line);
        if ind < indent {
            break;
        }
        if ind > indent {
            return Err(format!("bad indent: {}", crate::value::repr_str(&line)));
        }
        let stripped = line.trim();
        let (key, rest) = stripped.split_once(':').unwrap_or((stripped, ""));
        if out.contains(key) {
            return Err(format!("duplicate key {key}"));
        }
        if !rest.trim().is_empty() {
            out.insert(key.to_string(), scalar(rest)?);
            i += 1;
        } else {
            let nind = lines.get(i + 1).map(|l| indent_of(l)).unwrap_or(0);
            let (v, next) = parse(lines, i + 1, if nind > indent { nind } else { indent + 2 })?;
            out.insert(key.to_string(), v);
            i = next;
        }
    }
    Ok((Value::Map(out), i))
}

/// Read a document of the subset. Blank lines are skipped; with `comments`, so are `#` lines.
pub fn read(text: &str, comments: bool) -> Result<Value, String> {
    let mut lines: Vec<String> = text
        .lines()
        .filter(|l| !l.trim().is_empty() && !(comments && l.trim_start().starts_with('#')))
        .map(String::from)
        .collect();
    Ok(parse(&mut lines, 0, 0)?.0)
}

/// Every fenced `yaml` block in a lane artifact.
pub fn blocks_in(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur: Option<String> = None;
    for line in text.split_inclusive('\n') {
        match &mut cur {
            None if line == "```yaml\n" => cur = Some(String::new()),
            Some(body) if line.starts_with("```") => {
                out.push(std::mem::take(body));
                cur = None;
            }
            Some(body) => body.push_str(line),
            None => {}
        }
    }
    out
}

#[cfg(test)]
mod shared_fixtures {
    /// Construction reads each shared fixture as the checker does (H15).
    #[test]
    fn both_readers_read_the_fixtures_alike() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../pgc-ri2-transformation/tools/tests/YAML_FIXTURES.json");
        let bytes = std::fs::read(path).unwrap();
        let cases = pgc_ri2_snapshot_format::from_canonical(&bytes).unwrap();
        for c in cases.list() {
            let yaml = c.str_at(&["yaml"]).unwrap();
            let got = pgc_ri2_snapshot_format::canonical_value(&super::read(yaml, false).unwrap()).unwrap();
            assert_eq!(String::from_utf8(got).unwrap(), c.str_at(&["reads"]).unwrap(), "{yaml:?}");
        }
    }
}
