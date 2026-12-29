//! The tokenized snapshot (D21): the `addresses` and `execution_plan` projections, as
//! `platform::PPDV_ADDRESSES` and `platform::PPDV_EXECUTION_PLAN` define them.
//!
//! Each admitted identity that nothing supersedes gets an address from 1, in sorted order. Each word
//! the plan uses gets an address from `WORDS`, in sorted order. The plan writes every name as its
//! address, keeps component digests as written, and writes `0` for none. The builder runs twice: once
//! to collect the words, once to write the plan with their addresses.
//!
//! Each workflow is one operation, which lists the actors declared in its namespace, for the interaction
//! boundary. A side effect's import links to the one platform capability that declares it `serves` that import. The
//! plan names the debug log and how many lines it keeps, so the runtime finds it without a scan.

use std::collections::{BTreeMap, BTreeSet};

use crate::fields::Index;
use crate::value::{Map, Value};

/// The first word address. Identities take the addresses below it.
const WORDS: i64 = 100_001;

fn map(pairs: Vec<(&str, Value)>) -> Value {
    Value::Map(Map(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect()))
}

fn s(x: &str) -> Value {
    Value::Str(x.to_string())
}

struct Names {
    ids: BTreeMap<String, i64>,
    words: BTreeMap<String, i64>,
    seen: BTreeSet<String>,
    collecting: bool,
}

impl Names {
    fn id(&self, identity: &str) -> Result<Value, String> {
        self.ids.get(identity).map(|a| Value::Int(*a)).ok_or_else(|| format!("the execution plan names {identity}, which the snapshot does not hold in force"))
    }
    fn word(&mut self, w: &str) -> Value {
        if self.collecting {
            self.seen.insert(w.to_string());
            Value::Int(0)
        } else {
            Value::Int(self.words[w])
        }
    }
}

fn kind(b: &Value) -> &str {
    b.at(&["envelope", "kind"]).and_then(Value::as_str).unwrap_or("")
}

fn decl<'a>(b: &'a Value, path: &[&str]) -> Option<&'a Value> {
    let mut full = vec!["declaration"];
    full.extend_from_slice(path);
    b.at(&full)
}

fn text<'a>(b: &'a Value, path: &[&str]) -> &'a str {
    decl(b, path).and_then(Value::as_str).unwrap_or("")
}

/// The outcomes one route of a step takes: one, or several that lead to one place.
pub fn outcomes_of(route: &Value) -> Vec<&str> {
    match route.get("outcome") {
        Some(Value::List(_)) => route.get("outcome").map(Value::strs).unwrap_or_default(),
        one => one.and_then(Value::as_str).into_iter().collect(),
    }
}

/// Build the plan once. `live` holds the artifacts in force, by identity.
fn build(live: &BTreeMap<&String, &Value>, n: &mut Names) -> Result<Value, String> {
    let of_kind = |k: &str| live.iter().filter(move |(_, b)| kind(b) == k).map(|(i, b)| (*i, *b)).collect::<Vec<_>>();
    let one = |k: &str, field: &[&str], value: &str| -> Result<Option<(&String, &Value)>, String> {
        let found: Vec<_> = of_kind(k).into_iter().filter(|(_, b)| text(b, field) == value).collect();
        match found.len() {
            0 => Ok(None),
            1 => Ok(Some(found[0])),
            _ => Err(format!("{} {k} artifacts have {} {value}; the execution plan needs one", found.len(), field.join("."))),
        }
    };
    // the actors the platform can identify: none before the domain's binding seals
    let known: BTreeSet<String> = of_kind("domain_identification").iter().map(|(_, b)| text(b, &["identifies"]).to_string()).collect();
    let mut operations = Vec::new();
    for (workflow_id, workflow) in of_kind("atomic_workflow") {
        let ns = workflow_id.split("::").next().unwrap_or("");
        let own: Vec<&String> = of_kind("actor").into_iter().map(|(i, _)| i).filter(|i| i.starts_with(&format!("{ns}::"))).collect();
        // the workflow's own start paths admit a run. Until the binding identifies every actor of the
        // domain, the plan names nothing that admits one, and execution starts no run
        let bound = !own.is_empty() && own.iter().all(|i| known.contains(*i));
        operations.push(map(vec![
            ("operation", n.word(text(workflow, &["operation_identity"]))),
            ("workflow", n.id(workflow_id)?),
            ("security", if bound { n.id(workflow_id)? } else { Value::Int(0) }),
            ("actors", Value::List(own.iter().map(|i| n.id(i)).collect::<Result<_, _>>()?)),
        ]));
    }
    let mut workflows = Vec::new();
    for (workflow_id, workflow) in of_kind("atomic_workflow") {
        let operation = text(workflow, &["intent", "operation"]).to_string();
        let ns = workflow_id.split("::").next().unwrap_or("");
        // the intent's inputs in sorted order, as its canonical leaf holds them, so a plan derived
        // again from the leaves at acceptance gives the same bytes (PJ-8)
        let entries: Vec<String> = decl(workflow, &["intent", "inputs"]).and_then(Value::as_map).map(|m| { let mut k = m.keys().map(String::from).collect::<Vec<_>>(); k.sort(); k }).unwrap_or_default();
        let inputs: Vec<Value> = entries.iter().map(|i| n.word(i)).collect();
        let steps_in = decl(workflow, &["steps"]).map(Value::list).unwrap_or(&[]);
        let mut steps = Vec::new();
        for step in steps_in {
            // a step names a component contract, the condition evaluator or a state operation (D104), and
            // its own identity, a word, which is its address: `next` routes to it and an input names it (S6)
            let step_word = n.word(step.str_at(&["step"]).ok_or_else(|| format!("a step of {workflow_id} names no step identity"))?);
            let state_id = step.str_at(&["state"]);
            let ask_id = step.str_at(&["ask"]);
            let checks = step.str_at(&["check"]);
            let contract_id = step.str_at(&["contract"]).or(checks).or(state_id).unwrap_or("");
            let step_inputs: Vec<Value> = step.get("inputs").map(Value::list).unwrap_or(&[]).iter().map(|i| -> Result<Value, String> {
                let from = i.str_at(&["from"]).unwrap_or("");
                Ok(map(vec![
                    ("input", n.word(i.str_at(&["input"]).unwrap_or(""))),
                    ("from", if from == "request" { Value::Int(0) } else { n.word(from) }),
                    ("field", n.word(i.str_at(&["field"]).unwrap_or(""))),
                ]))
            }).collect::<Result<_, _>>()?;
            // a check reads the whole request, so its step names no inputs and the plan lists each one
            let step_inputs = if checks.is_some() {
                entries.iter().map(|i| map(vec![("input", n.word(i)), ("from", Value::Int(0)), ("field", n.word(i))])).collect()
            } else {
                step_inputs
            };
            // a route may list several outcomes that lead to one place; the plan gives each its own row
            let mut on: Vec<Value> = Vec::new();
            for o in step.get("on").map(Value::list).unwrap_or(&[]) {
                for outcome in outcomes_of(o) {
                    let outcome = n.word(outcome);
                    on.push(match o.get("next") {
                        Some(Value::Str(next)) => map(vec![("outcome", outcome), ("next", n.word(next))]),
                        other => map(vec![("outcome", outcome), ("end", n.word(other.and_then(|v| v.str_at(&["end"])).unwrap_or("")))]),
                    });
                }
            }
            // an ask step names another member's interactive service, which this snapshot does not
            // hold: the plan keeps its identity as text, and the reply fields the run uses (S11)
            if let Some(ask) = ask_id {
                let gives: Vec<Value> = step.get("gives").and_then(Value::as_map).map(|m| { let mut k = m.keys().map(String::from).collect::<Vec<_>>(); k.sort(); k }).unwrap_or_default()
                    .iter().map(|g| n.word(g)).collect();
                steps.push(map(vec![("step", step_word), ("contract", Value::Int(0)), ("inputs", Value::List(step_inputs)), ("on", Value::List(on)),
                    ("handler", map(vec![("ask", s(ask)), ("gives", Value::List(gives))]))]));
                continue;
            }
            let contract = live.get(&contract_id.to_string()).ok_or_else(|| format!("{workflow_id} names {contract_id}, which the snapshot does not hold in force"))?;
            let handler = if state_id.is_some() {
                let record_type = step.str_at(&["record_type"]).unwrap_or("");
                let guard: Vec<Value> = step.get("guard").map(Value::list).unwrap_or(&[]).iter().map(|g| -> Result<Value, String> {
                    let mut alt = Vec::new();
                    if let Some(c) = g.str_at(&["caller_is"]) { alt.push(("caller_is", s(c))); }
                    if let Some(f) = g.str_at(&["field"]) { alt.push(("field", n.word(f))); }
                    if let Some(e) = g.str_at(&["equals"]) { alt.push(("equals", n.word(e))); }
                    if let Some(states) = g.get("in_state") { alt.push(("in_state", Value::List(states.strs().into_iter().map(|x| n.word(x)).collect()))); }
                    Ok(map(alt))
                }).collect::<Result<_, _>>()?;
                let erases: Vec<Value> = step.get("erases").map(Value::strs).unwrap_or_default().into_iter().map(|f| n.word(f)).collect();
                map(vec![
                    ("state", n.word(text(contract, &["verb"]))),
                    ("record_type", n.id(record_type)?),
                    ("guard", Value::List(guard)),
                    ("erases", Value::List(erases)),
                    ("visible", Value::List(step.get("visible").map(Value::strs).unwrap_or_default().into_iter().map(|f| n.word(f)).collect())),
                    ("at_most", Value::Int(match step.get("at_most") { Some(Value::Int(k)) => *k, _ => 0 })),
                    ("answers", step.str_at(&["answers"]).map(|w| n.word(w)).unwrap_or(Value::Int(0))),
                    ("states", Value::List(step.get("states").map(Value::strs).unwrap_or_default().into_iter().map(|f| n.word(f)).collect())),
                    ("when_none", step.str_at(&["when_none"]).map(|w| n.word(w)).unwrap_or(Value::Int(0))),
                ])
            } else if checks.is_some() {
                let mut rules = Vec::new();
                for (c_id, c) in of_kind("domain_constitution").into_iter().filter(|(i, _)| i.starts_with(&format!("{ns}::"))) {
                    for cond in decl(c, &["conditions"]).map(Value::list).unwrap_or(&[]) {
                        if cond.str_at(&["over"]) == Some("request") && cond.str_at(&["operation"]) == Some(operation.as_str()) {
                            rules.push(map(vec![("constitution", n.id(c_id)?), ("condition", n.word(cond.str_at(&["condition"]).unwrap_or("")))]));
                        }
                    }
                }
                map(vec![("check", Value::List(rules))])
            } else {
                let realizing: Vec<_> = ["transform", "side_effect"].iter()
                    .flat_map(|k| of_kind(k)).filter(|(_, b)| text(b, &["realizes"]) == contract_id).collect();
                if realizing.len() > 1 {
                    return Err(format!("{} components realize {contract_id}; the execution plan needs one", realizing.len()));
                }
                match realizing.first() {
                    None => map(vec![("component", Value::Int(0))]),
                    Some((component_id, component)) => {
                        let binding = one("domain_realization_binding", &["capability"], component_id)?;
                        let digest = binding.map(|(_, b)| text(b, &["component", "digest"]).to_string()).unwrap_or_default();
                        // the fuel each run of the component earns (B1); a step without its binding yet earns none
                        let cost = |k: &str| binding.and_then(|(_, b)| decl(b, &[k]).cloned()).unwrap_or(Value::Int(0));
                        let mut h = vec![
                            ("component", n.id(component_id)?),
                            ("binding", match binding { Some((b, _)) => n.id(b)?, None => Value::Int(0) }),
                            ("module", s(&digest)),
                            ("base", cost("base")),
                            ("per_record", cost("per_record")),
                            ("per_byte", cost("per_byte")),
                        ];
                        if kind(component) == "side_effect" {
                            let uses = decl(component, &["uses"]).map(Value::strs).unwrap_or_default();
                            let [door] = uses.as_slice() else {
                                return Err(format!("{component_id} uses {} doors; the execution plan links one", uses.len()));
                            };
                            let platform_binding = one("platform_realization_binding", &["capability"], door)?
                                .ok_or_else(|| format!("{component_id} uses {door}, and no platform realization binding names its component"))?;
                            h.push(("effect", map(vec![("capability", n.id(door)?), ("module", s(text(platform_binding.1, &["component", "digest"])))])));
                            h.push(("place", match binding { Some((_, b)) => n.word(text(b, &["place"])), None => Value::Int(0) }));
                        }
                        map(h)
                    }
                }
            };
            steps.push(map(vec![("step", step_word), ("contract", n.id(contract_id)?), ("inputs", Value::List(step_inputs)), ("on", Value::List(on)), ("handler", handler)]));
        }
        let first = steps_in.first().and_then(|s| s.str_at(&["step"])).ok_or_else(|| format!("{workflow_id} has no step"))?;
        let classes: Vec<Value> = decl(workflow, &["outcomes"]).map(Value::list).unwrap_or(&[]).iter()
            .map(|c| map(vec![("outcome", n.word(c.str_at(&["outcome"]).unwrap_or(""))), ("class", n.word(c.str_at(&["result_class"]).unwrap_or("")))])).collect();
        workflows.push(map(vec![
            ("workflow", n.id(workflow_id)?),
            ("inputs", Value::List(inputs)),
            ("first", n.word(first)),
            ("steps", Value::List(steps)),
            ("classes", Value::List(classes)),
        ]));
    }
    let debug_log = match of_kind("debug_log").as_slice() {
        [] => Value::Int(0),
        [(log_id, log)] => {
            let keeps = match decl(log, &["kept", "keeps_lines"]) {
                Some(Value::Int(k)) if *k > 0 => *k,
                _ => return Err(format!("{log_id} keeps no positive number of lines")),
            };
            map(vec![("log", n.id(log_id)?), ("keeps", Value::Int(keeps))])
        }
        more => return Err(format!("{} debug logs are in force; the execution plan names one", more.len())),
    };
    Ok(map(vec![("debug_log", debug_log), ("operations", Value::List(operations)), ("workflows", Value::List(workflows))]))
}

/// The `addresses` and `execution_plan` projections of the artifacts in force.
pub fn projections(all: &Index, in_force: &BTreeSet<String>) -> Result<(Value, Value), String> {
    let live: BTreeMap<&String, &Value> = all.iter().filter(|(i, _)| in_force.contains(*i)).collect();
    if live.len() as i64 >= WORDS {
        return Err("the snapshot holds so many identities that they reach the word range".into());
    }
    let ids: BTreeMap<String, i64> = live.keys().enumerate().map(|(k, i)| ((*i).clone(), k as i64 + 1)).collect();
    let mut names = Names { ids, words: BTreeMap::new(), seen: BTreeSet::new(), collecting: true };
    build(&live, &mut names)?;
    names.words = names.seen.iter().enumerate().map(|(k, w)| (w.clone(), WORDS + k as i64)).collect();
    names.collecting = false;
    let plan = build(&live, &mut names)?;
    let mut rows: Vec<Value> = names.ids.iter().map(|(i, a)| map(vec![("address", Value::Int(*a)), ("name", s(i)), ("range", s("identity"))])).collect();
    rows.sort_by_key(|r| if let Some(Value::Int(a)) = r.get("address") { *a } else { 0 });
    rows.extend(names.words.iter().map(|(w, a)| map(vec![("address", Value::Int(*a)), ("name", s(w)), ("range", s("word"))])));
    Ok((Value::List(rows), plan))
}
