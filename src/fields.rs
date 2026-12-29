//! The field language: how a kind definition says what each field may hold (`PPKD_KIND_DEFINITION`).

use std::collections::{HashMap, HashSet};

use crate::definitions::{follow, holds_field};
use crate::value::{repr, show, Map, Value};

/// One way a value misfits its definition: (finding kind, path, detail).
pub type Finding = (String, String, String);

pub struct Run<'a> {
    pub artifacts: &'a Index,
    pub candidates: &'a HashSet<String>,
    pub kinds: &'a HashSet<String>,
    /// The declaration being checked, for `listed_in`.
    pub root: Value,
    /// The namespace of the artifact being checked, for `crosses`.
    pub own: String,
    /// What each value type needs beside `holds`, from the definition language.
    pub needs: HashMap<String, Vec<String>>,
    /// The field that names each type of fragment, by kind and type.
    pub named_by: HashMap<(String, String), String>,
}

/// Admitted artifacts by identity, in admission order.
#[derive(Clone, Default)]
pub struct Index {
    pub order: Vec<String>,
    pub blocks: std::collections::HashMap<String, Value>,
}

impl Index {
    pub fn get(&self, id: &str) -> Option<&Value> {
        self.blocks.get(id)
    }
    pub fn contains(&self, id: &str) -> bool {
        self.blocks.contains_key(id)
    }
    pub fn insert(&mut self, id: String, b: Value) {
        if !self.blocks.contains_key(&id) {
            self.order.push(id.clone());
        }
        self.blocks.insert(id, b);
    }
    pub fn remove(&mut self, id: &str) {
        self.order.retain(|i| i != id);
        self.blocks.remove(id);
    }
    pub fn len(&self) -> usize {
        self.order.len()
    }
    pub fn iter(&self) -> impl Iterator<Item = (&String, &Value)> {
        self.order.iter().map(|i| (i, &self.blocks[i]))
    }
}

pub fn is_identity(s: &str) -> bool {
    match s.split_once("::") {
        Some((ns, name)) => {
            !ns.is_empty()
                && ns.chars().all(|c| c.is_ascii_lowercase() || c == '_')
                && !name.is_empty()
                && name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
        }
        None => false,
    }
}

/// A requirement of the standard, such as `ID-14`, or a rule of the model, such as
/// `one_owner_per_transition`.
fn is_requirement(s: &str) -> bool {
    let (letters, rest) = match s.split_once('-') {
        Some(p) => p,
        None => return s.contains('_') && s.split('_').all(|w| !w.is_empty() && w.chars().all(|c| c.is_ascii_lowercase())),
    };
    if !(2..=3).contains(&letters.len()) || !letters.chars().all(|c| c.is_ascii_uppercase()) {
        return false;
    }
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    let tail = &rest[digits.len()..];
    !digits.is_empty() && (tail.is_empty() || (tail.len() == 1 && tail.chars().all(|c| c.is_ascii_lowercase())))
}

fn is_word(s: &str) -> bool {
    !s.is_empty() && !s.chars().any(char::is_whitespace)
}

fn is_digest(s: &str) -> bool {
    s.len() == 64 && s.chars().all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
}

/// Law O1: the definitions of one `fields` mapping hold positions 1 to n, each once, at every level.
fn positions(defs: &Map, path: &str, found: &mut Vec<Finding>) {
    let mut keys: Vec<&String> = defs.0.iter().map(|(k, _)| k).collect();
    keys.sort();
    let (mut nums, mut shown, mut whole) = (Vec::new(), Vec::new(), true);
    for k in &keys {
        match defs.get(k).and_then(|x| x.get("position")) {
            Some(Value::Int(n)) => {
                nums.push(*n);
                shown.push(n.to_string());
            }
            None => {
                whole = false;
                shown.push("none".to_string());
            }
            Some(_) => {
                whole = false;
                shown.push("other".to_string());
            }
        }
    }
    nums.sort();
    let n = keys.len() as i64;
    if !whole || nums != (1..=n).collect::<Vec<i64>>() {
        push(found, "misfit", path, format!("O1: the positions here are {}, and {n} fields take each number from 1 to {n} once", shown.join(", ")));
    }
    for k in &keys {
        let Some(x) = defs.get(k) else { continue };
        let mut subs = vec![x];
        if let Some(Value::List(opts)) = x.get("options") {
            subs.extend(opts.iter().filter(|o| o.as_map().is_some()));
        }
        for sub in subs {
            if let Some(Value::Map(f)) = sub.get("fields") {
                positions(f, &format!("{path}.{k}.fields"), found);
            }
        }
    }
}

/// Each definition names a value type of the language, and gives everything that type needs. So every
/// reference says which kind it points at and how many sources may reach one target.
fn complete(defs: &Map, path: &str, run: &Run, found: &mut Vec<Finding>) {
    let mut keys: Vec<&str> = defs.keys().collect();
    keys.sort();
    for k in keys {
        let Some(d) = defs.get(k) else { continue };
        let at = format!("{path}.{k}");
        for sub in std::iter::once(d).chain(d.get("options").map(Value::list).unwrap_or(&[]).iter().filter(|o| o.as_map().is_some())) {
            let mut held = vec![sub.get("holds")];
            if sub.str_at(&["holds"]) == Some("list") {
                held.push(sub.get("of"));
            }
            for h in held {
                let Some(needs) = h.and_then(Value::as_str).and_then(|h| run.needs.get(h)) else {
                    push(found, "misfit", &at, format!("the definition uses an unknown holds {}", h.map(repr).unwrap_or_else(|| "None".into())));
                    continue;
                };
                for n in needs.iter().filter(|n| sub.get(n).is_none()) {
                    push(found, "misfit", &at, format!("a {} needs {n}, and the definition leaves it out", show(h)));
                }
            }
            if let Some(Value::Map(f)) = sub.get("fields") {
                complete(f, &format!("{at}.fields"), run, found);
            }
        }
    }
}

fn push(found: &mut Vec<Finding>, kind: &str, path: &str, detail: String) {
    found.push((kind.into(), path.into(), detail));
}

/// The admitted artifact `id` names, when it is of a kind `d` allows. Otherwise a finding says why, except
/// for a target another member holds, which the federation's manifest resolves.
fn resolve<'a>(id: &str, d: &Value, path: &str, run: &'a Run, found: &mut Vec<Finding>) -> Option<&'a Value> {
    let want: Vec<String> = match d.get("to_kind") {
        Some(Value::List(l)) => l.iter().map(|v| show(Some(v))).collect(),
        Some(v) => vec![show(Some(v))],
        None => vec!["any".into()],
    };
    let ns = id.split("::").next().unwrap_or("");
    let Some(target) = run.artifacts.get(id) else {
        if truthy(d.get("crosses")) && ns != run.own && ns != "platform" {
            return None;
        }
        push(found, "unresolved", path, if run.candidates.contains(id) { format!("{id} was refused, so the index leaves it out") } else { format!("{id} matches no identity") });
        return None;
    };
    let tk = target.str_at(&["envelope", "kind"]).unwrap_or("");
    if want.iter().any(|w| w == "any" || w == tk) {
        return Some(target);
    }
    push(found, "misfit", path, format!("{id} is a {tk}, not a {}", want.join(" or ")));
    None
}

pub fn fits(value: &Value, d: &Value, path: &str, run: &Run, found: &mut Vec<Finding>) {
    let h = d.get("holds").and_then(Value::as_str).unwrap_or("None");
    let ok = match h {
        "word" => value.as_str().is_some_and(is_word),
        "text" => value.as_str().is_some_and(|s| !s.trim().is_empty() && !s.contains('\n')),
        "number" => matches!(value, Value::Int(_)),
        "yes_no" => matches!(value, Value::Bool(_)),
        "identity" => value.as_str().is_some_and(is_identity),
        "kind" => value.as_str().is_some_and(|s| run.kinds.contains(s)),
        "digest" => value.as_str().is_some_and(is_digest),
        "requirement_id" => value.as_str().is_some_and(is_requirement),
        "reference" => {
            let id = value.as_str().filter(|s| is_identity(s));
            if let Some(id) = id {
                resolve(id, d, path, run, found);
            }
            id.is_some()
        }
        // a fragment's address: the identity of the artifact that holds it, `#`, its type, `/` and its name
        "fragment" => {
            let typed = d.str_at(&["fragment"]).unwrap_or("");
            let address = value.as_str().and_then(|s| s.split_once('#')).and_then(|(id, rest)| Some((id, rest.strip_prefix(typed)?.strip_prefix('/')?)))
                .filter(|(id, name)| is_identity(id) && is_word(name) && !name.contains(['#', '/']));
            if let Some((id, name)) = address {
                if let Some(target) = resolve(id, d, path, run, found) {
                    let kind = target.str_at(&["envelope", "kind"]).unwrap_or("").to_string();
                    let at = run.named_by.get(&(kind, typed.to_string())).map_or("", String::as_str);
                    if !target.get("declaration").map(|v| follow(v, at)).unwrap_or_default().iter().any(|n| n == name) {
                        push(found, "unresolved", path, format!("{id} holds no {typed} {name}"));
                    }
                }
            }
            address.is_some()
        }
        "field_path" => value.as_str().is_some_and(|p| run.root.get("fields").and_then(Value::as_map).is_some_and(|f| holds_field(f, p))),
        "one_of" => d.get("values").is_some_and(|vs| vs.list().contains(value)),
        "fixed" => d.get("value") == Some(value),
        "list" => {
            let ok = value.as_list().is_some_and(|l| {
                let min = match d.get("min_items") { Some(Value::Int(n)) => *n, _ => 0 };
                l.len() as i64 >= min
            });
            if ok {
                let mut item = Map::default();
                for (k, v) in &d.map().0 {
                    if !["holds", "of", "min_items", "required", "unique"].contains(&k.as_str()) {
                        item.insert(k.clone(), v.clone());
                    }
                }
                item.insert("holds".into(), d.get("of").cloned().unwrap_or(Value::Str("None".into())));
                let item = Value::Map(item);
                for (n, v) in value.list().iter().enumerate() {
                    fits(v, &item, &format!("{path}[{n}]"), run, found);
                }
            }
            ok
        }
        "mapping" => {
            let ok = value.as_map().is_some();
            if ok {
                fits_mapping(value, d.get("fields").map(Value::map).unwrap_or(&Map::default()), path, run, found);
            }
            ok
        }
        "either" => {
            // An option matches when the value has its shape. An unresolved reference inside a
            // matching option is still a resolution finding, so it passes through.
            let mut matched = Vec::new();
            for opt in d.get("options").map(Value::list).unwrap_or(&[]) {
                let mut sub = Vec::new();
                fits(value, opt, path, run, &mut sub);
                if sub.iter().all(|x| x.0 == "unresolved") {
                    matched.push(sub);
                }
            }
            let ok = matched.len() == 1;
            if ok {
                found.extend(matched.pop().unwrap());
            }
            ok
        }
        "field_definitions" => {
            let ok = value.as_map().is_some_and(|m| m.0.iter().all(|(_, x)| x.as_map().is_some_and(|xm| xm.contains("holds"))));
            if ok && matches!(d.get("positioned"), Some(Value::Bool(true))) {
                positions(value.map(), path, found);
                complete(value.map(), path, run, found);
            }
            ok
        }
        "kind_declaration" => true,
        other => {
            let shown = if other == "None" { "None".to_string() } else { crate::value::repr_str(other) };
            push(found, "misfit", path, format!("the definition uses an unknown holds {shown}"));
            return;
        }
    };
    if !ok {
        push(found, "misfit", path, format!("{} does not fit {h}", repr(value)));
        return;
    }
    if h == "list" {
        if let Some(Value::Str(key)) = d.get("unique") {
            let seen: Vec<Option<&Value>> = value.list().iter().filter(|v| v.as_map().is_some()).map(|v| v.get(key)).collect();
            let mut dup: Vec<String> = Vec::new();
            for v in &seen {
                if seen.iter().filter(|w| *w == v).count() > 1 {
                    let s = v.map(repr).unwrap_or_else(|| "None".into());
                    if !dup.contains(&s) {
                        dup.push(s);
                    }
                }
            }
            dup.sort();
            for s in dup {
                push(found, "misfit", path, format!("{key} {s} appears more than once"));
            }
        }
    }
    if h != "list" {
        if let Some(Value::Str(target_path)) = d.get("listed_in") {
            let mut target = Some(&run.root);
            for part in target_path.split('.') {
                target = target.and_then(|t| t.get(part));
            }
            let listed = match target {
                Some(Value::Map(m)) => value.as_str().is_some_and(|s| m.contains(s)),
                Some(Value::List(l)) => l.contains(value),
                _ => false,
            };
            if !listed {
                push(found, "misfit", path, format!("{} is not listed in {target_path}", repr(value)));
            }
        }
    }
}

pub fn fits_mapping(value: &Value, fields: &Map, path: &str, run: &Run, found: &mut Vec<Finding>) {
    for k in value.map().keys() {
        if !fields.contains(k) {
            push(found, "unowned", &format!("{path}.{k}"), "no definition owns this field".into());
        }
    }
    for (k, d) in &fields.0 {
        match value.get(k) {
            Some(v) => fits(v, d, &format!("{path}.{k}"), run, found),
            None if truthy(d.get("required")) => push(found, "missing", &format!("{path}.{k}"), "required field missing".into()),
            None => {}
        }
    }
}

pub fn truthy(v: Option<&Value>) -> bool {
    match v {
        None => false,
        Some(Value::Bool(b)) => *b,
        Some(Value::Int(i)) => *i != 0,
        Some(Value::Str(s)) => !s.is_empty(),
        Some(Value::List(l)) => !l.is_empty(),
        Some(Value::Map(m)) => !m.0.is_empty(),
    }
}
