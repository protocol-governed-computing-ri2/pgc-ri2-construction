//! Read kind definitions (`PPKD`) and the kind vocabulary (`PPKV`). The Python checker reads them the
//! same way (`tools/lib/definitions.py` in `pgc-ri2-transformation`), and the parity check compares the two.
//!
//! **A definition may serve one concept on several roads.** A field, or an option of an `either`, that
//! names `roads` belongs to those roads alone. `shaped` gives the fields one road's kind holds. An
//! `either` with one option left on a road is that option.
//!
//! **A trust decision has one shape.** The definition of kind definitions declares it, and `shaped` puts
//! it in place of each `trust_decision`.
//!
//! **A reference says how many sources may reach one target,** in `reached_by`. `miscounts` compares the
//! counts with the artifacts of one composition, with what stands beside what in the fragments of each
//! artifact, and with the members each aggregate declares.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::fields::{truthy, Index};
use crate::value::{show, Map, Value};

/// The order in which a governed unit's parts seal. A proposal is judged on the relations whose source
/// sits in its own track or an earlier one: a component gets its realization only in the binding part.
pub const WHOLE: usize = 2;
const NO_TRACK: usize = 9;

pub fn rank(entry: Option<&Value>) -> usize {
    match entry.and_then(|e| e.str_at(&["track"])) {
        Some("policy") => 0,
        Some("behavior") => 1,
        Some("binding") => WHOLE,
        _ => NO_TRACK,
    }
}

/// A kind's road and track in one word, such as `domain_behavior`. A kind that runs produce has no
/// track, and gives an empty word.
pub fn lane(entry: &Value) -> String {
    match (entry.str_at(&["road"]), entry.str_at(&["track"])) {
        (Some(road), Some(track)) => format!("{road}_{track}"),
        _ => String::new(),
    }
}

/// Each kind the vocabulary lists, with its entry.
pub fn entries(vocab: &Value) -> BTreeMap<String, Value> {
    vocab.get("vocabulary").map(Value::list).unwrap_or(&[]).iter().map(|e| (show(e.get("kind")), e.clone())).collect()
}

/// Each kind the registry lists, with the identity of its definition.
pub fn registry(vocab: &Value) -> HashMap<String, String> {
    vocab.get("registry").map(Value::list).unwrap_or(&[]).iter().map(|e| (show(e.get("kind")), show(e.get("definition")))).collect()
}

/// One definition as `road` holds it, or None when it belongs to other roads.
fn shape(d: &Value, road: &str, trust: &Value) -> Option<Value> {
    let Some(m) = d.as_map() else { return Some(d.clone()) };
    if m.get("roads").is_some_and(|r| !r.strs().contains(&road)) {
        return None;
    }
    let mut out = Map(m.0.iter().filter(|(k, _)| k != "roads").cloned().collect());
    for key in ["holds", "of"] {
        if out.get(key).and_then(Value::as_str) == Some("trust_decision") {
            out.insert(key.into(), Value::Str("mapping".into()));
            out.insert("fields".into(), trust.clone());
        }
    }
    if let Some(Value::Map(f)) = out.get("fields") {
        let f = shaped(f, road, trust);
        out.insert("fields".into(), Value::Map(f));
    }
    if let Some(Value::List(options)) = out.get("options") {
        let options: Vec<Value> = options.iter().filter_map(|o| shape(o, road, trust)).collect();
        if let (Some("either"), [Value::Map(only)]) = (out.get("holds").and_then(Value::as_str), options.as_slice()) {
            let mut one = Map(out.0.iter().filter(|(k, _)| k != "holds" && k != "options").cloned().collect());
            for (k, v) in &only.0 {
                one.insert(k.clone(), v.clone());
            }
            return Some(Value::Map(one));
        }
        out.insert("options".into(), Value::List(options));
    }
    Some(Value::Map(out))
}

/// The fields one road's kind holds, each as that road holds it.
pub fn shaped(fields: &Map, road: &str, trust: &Value) -> Map {
    Map(fields.0.iter().filter_map(|(k, d)| shape(d, road, trust).map(|s| (k.clone(), s))).collect())
}

/// The declaration of the definition that defines kind definitions: the field language, the
/// categories, what each track admits and the shape of a trust decision. Empty when it is missing.
pub fn language_of(vocab: &Value, admitted: &Index) -> Value {
    registry(vocab).get("kind_definition").and_then(|i| admitted.get(i)).and_then(|b| b.get("declaration")).cloned().unwrap_or(Value::Map(Map::default()))
}

/// Each reference field in a definition's fields, as (path, definition). A list adds nothing to the
/// path, so `ST.contract` names what each step calls.
fn references(fields: &Map, path: &str) -> Vec<(String, Value)> {
    fields.0.iter().flat_map(|(k, d)| refs(d, &if path.is_empty() { k.clone() } else { format!("{path}.{k}") })).collect()
}

fn refs(d: &Value, path: &str) -> Vec<(String, Value)> {
    let holds = d.str_at(&["holds"]);
    match if holds == Some("list") { d.str_at(&["of"]) } else { holds } {
        Some("reference") => vec![(path.to_string(), d.clone())],
        Some("mapping") => d.get("fields").and_then(Value::as_map).map(|f| references(f, path)).unwrap_or_default(),
        Some("either") => d.get("options").map(Value::list).unwrap_or(&[]).iter().flat_map(|o| refs(o, path)).collect(),
        _ => Vec::new(),
    }
}

/// Every text a declaration holds at `path`, through every list on the way.
pub fn follow(value: &Value, path: &str) -> Vec<String> {
    match value {
        Value::List(l) => l.iter().flat_map(|v| follow(v, path)).collect(),
        Value::Str(t) if path.is_empty() => vec![t.clone()],
        Value::Map(m) if !path.is_empty() => {
            let (head, rest) = path.split_once('.').unwrap_or((path, ""));
            m.get(head).map(|v| follow(v, rest)).unwrap_or_default()
        }
        _ => Vec::new(),
    }
}

fn wrong(n: usize, limit: &str) -> bool {
    let (low, high) = match limit {
        "one" | "exactly_one" => (1, Some(1)),
        "at_most_one" => (0, Some(1)),
        "one_or_more" => (1, None),
        "two_or_more" => (2, None),
        _ => (0, None),
    };
    n < low || high.is_some_and(|h| n > h)
}

fn words(limit: &str) -> String {
    limit.replace('_', " ")
}

fn kinds_named(d: &Value) -> Vec<String> {
    match d.get("to_kind") {
        Some(Value::List(l)) => l.iter().map(|v| show(Some(v))).collect(),
        Some(v) => vec![show(Some(v))],
        None => Vec::new(),
    }
}

/// Each artifact that the wrong number of others reach, each whose fragments stand in the wrong number,
/// and each aggregate with the wrong number of members, as (identity, detail). `judged` is the rank of the
/// last track in the composition.
pub fn miscounts(admitted: &Index, vocab: &Value, judged: usize) -> Vec<(String, String)> {
    let (entries, defined) = (entries(vocab), registry(vocab));
    let mut of_kind: BTreeMap<&str, Vec<&String>> = BTreeMap::new();
    let mut ids: Vec<&String> = admitted.order.iter().collect();
    ids.sort();
    for i in ids {
        of_kind.entry(admitted.get(i).and_then(|b| b.str_at(&["envelope", "kind"])).unwrap_or("")).or_default().push(i);
    }
    let held = |k: &str| of_kind.get(k).cloned().unwrap_or_default();
    let mut out = Vec::new();
    for (kind, entry) in &entries {
        let Some(fields) = defined.get(kind).and_then(|i| admitted.get(i)).and_then(|b| b.at(&["declaration", "fields"])).and_then(Value::as_map) else { continue };
        if rank(Some(entry)) > judged {
            continue;
        }
        for (path, d) in references(&shaped(fields, entry.str_at(&["road"]).unwrap_or(""), &Value::Map(Map::default())), "") {
            let limit = d.str_at(&["reached_by"]).unwrap_or("any");
            if limit == "any" {
                continue;
            }
            let mut sources: HashMap<String, Vec<&String>> = HashMap::new();
            for s in held(kind) {
                let named: BTreeSet<String> = admitted.get(s).and_then(|b| b.get("declaration")).map(|v| follow(v, &path)).unwrap_or_default().into_iter().collect();
                for t in named {
                    sources.entry(t).or_default().push(s);
                }
            }
            let mut targets: Vec<&String> = kinds_named(&d).iter().flat_map(|k| held(k)).collect();
            targets.sort();
            for t in targets {
                let got = sources.get(t).cloned().unwrap_or_default();
                if wrong(got.len(), limit) {
                    let names = if got.is_empty() { String::new() } else { format!(": {}", got.iter().map(|g| g.as_str()).collect::<Vec<_>>().join(", ")) };
                    out.push((t.clone(), format!("{} {kind} artifacts name it in {path}, and the kind definition asks for {}{names}", got.len(), words(limit))));
                }
            }
        }
        let table = defined.get(kind).and_then(|i| admitted.get(i)).and_then(|b| b.at(&["declaration", "fragments"])).map(Value::list).unwrap_or(&[]);
        for f in table {
            let (code, count) = (show(f.get("fragment")), show(f.get("count")));
            let Some(beside) = f.str_at(&["for_each"]).and_then(|c| table.iter().find(|t| t.str_at(&["fragment"]) == Some(c))) else { continue };
            for i in held(kind) {
                let names = |t: &Value| follow(admitted.get(i).and_then(|b| b.get("declaration")).unwrap_or(&Value::Int(0)),
                    &format!("{}.{}", show(t.get("fragment")), t.str_at(&["named_by"]).unwrap_or("")));
                let (mine, theirs, other) = (names(f), names(beside), show(beside.get("fragment")));
                let mut alone: Vec<String> = mine.iter().filter(|n| !theirs.contains(n)).map(|n| format!("{code}/{n} and no {other}/{n}")).collect();
                if count == "exactly_one" {
                    alone.extend(theirs.iter().filter(|n| !mine.contains(n)).map(|n| format!("{other}/{n} and no {code}/{n}")));
                }
                if !alone.is_empty() {
                    out.push((i.clone(), format!("it holds {}, and the kind definition asks for {} {code} for each {other}", alone.join(", "), words(&count))));
                }
            }
        }
    }
    for a in vocab.get("aggregates").map(Value::list).unwrap_or(&[]) {
        let root_kind = show(a.get("root"));
        if entries.get(&root_kind).is_none_or(|e| e.get("track").is_none()) {
            continue;
        }
        for root in held(&root_kind) {
            let unit = format!("{}::", root.split("::").next().unwrap_or(""));
            for m in a.get("members").map(Value::list).unwrap_or(&[]) {
                let kind = show(m.get("kind"));
                if m.get("through").is_some() || rank(entries.get(&kind)) > judged {
                    continue;
                }
                let n = held(&kind).iter().filter(|i| i.starts_with(&unit)).count();
                let count = show(m.get("count"));
                if wrong(n, &count) {
                    out.push((root.clone(), format!("its {} holds {n} {kind} artifacts, and the vocabulary asks for {}", words(&show(a.get("aggregate"))), words(&count))));
                }
            }
        }
    }
    out
}

/// Each member of an aggregate that no relation carries as the vocabulary says: `through` names a field
/// that is missing, or a reference whose own count differs. Each comes as one detail.
pub fn loose_members(vocab: &Value, admitted: &Index) -> Vec<String> {
    let (entries, defined) = (entries(vocab), registry(vocab));
    let empty = Map::default();
    let mut out = Vec::new();
    for a in vocab.get("aggregates").map(Value::list).unwrap_or(&[]) {
        let (aggregate, root) = (show(a.get("aggregate")), show(a.get("root")));
        for m in a.get("members").map(Value::list).unwrap_or(&[]) {
            let (kind, count) = (show(m.get("kind")), show(m.get("count")));
            if !entries.contains_key(&root) || !entries.contains_key(&kind) {
                out.push(format!("{aggregate} names {root} and {kind}, and the vocabulary lists only one of them or neither"));
                continue;
            }
            let Some(through) = m.str_at(&["through"]) else { continue };
            let (holder, path) = through.split_once('.').unwrap_or((through, ""));
            let fields = defined.get(holder).and_then(|i| admitted.get(i)).and_then(|b| b.at(&["declaration", "fields"])).and_then(Value::as_map).unwrap_or(&empty);
            let Some((_, found)) = references(fields, "").into_iter().rfind(|(p, _)| p == path) else {
                if !holds_field(fields, path) {
                    out.push(format!("{aggregate} reaches {kind} through {through}, which no kind definition declares"));
                }
                continue;
            };
            // a relation that joins the member and the root says the count itself: the root takes one
            // target or several, or `reached_by` counts the members that name one root. A field inside a
            // list, or inside a field that may be missing, occurs any number of times
            let to = kinds_named(&found);
            let reached = found.get("reached_by").map(|v| show(Some(v))).unwrap_or_else(|| "None".into());
            let says = if holder == root && to.contains(&kind) {
                let one = always(fields, path) && (truthy(found.get("required")) || (found.str_at(&["holds"]) == Some("list") && reached == "exactly_one"));
                if one { "one".to_string() } else { "any".to_string() }
            } else if holder == kind && to.contains(&root) {
                if reached == "exactly_one" { "one".to_string() } else { reached }
            } else {
                continue;
            };
            if says != count {
                out.push(format!("{aggregate} says {} {kind} through {through}, and the kind definition says {}", words(&count), words(&says)));
            }
        }
    }
    out
}

/// Whether each field on the way to `path` is there once: a required mapping, and no list.
fn always(fields: &Map, path: &str) -> bool {
    let Some((head, rest)) = path.split_once('.') else { return true };
    fields.get(head).is_some_and(|d| d.str_at(&["holds"]) == Some("mapping") && truthy(d.get("required"))
        && d.get("fields").and_then(Value::as_map).is_some_and(|f| always(f, rest)))
}

/// Whether a definition declares a field at `path`, a reference or not.
pub fn holds_field(fields: &Map, path: &str) -> bool {
    let (head, rest) = path.split_once('.').unwrap_or((path, ""));
    let Some(d) = fields.get(head).filter(|d| d.as_map().is_some()) else { return false };
    if rest.is_empty() {
        return true;
    }
    std::iter::once(d).chain(d.get("options").map(Value::list).unwrap_or(&[]))
        .any(|sub| sub.get("fields").and_then(Value::as_map).is_some_and(|f| holds_field(f, rest)))
}
