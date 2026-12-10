//! The runner that applies the conditions constitutions define. The condition language itself lives
//! in `pgc-ri2-conditions` (`pgc-ri2-snapshot/crates/conditions`), which construction and the
//! runtime share.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

pub use pgc_ri2_conditions::*;

use crate::fields::{Finding, Index};
use crate::value::Value;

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

/// Every condition the admitted constitutions and kind contracts define for the point `over`, in
/// admission order. A kind contract's condition ranges over the kind the contract is for.
pub fn conditions_in(admitted: &Index, over: &str) -> Result<Vec<Rule>, String> {
    let mut out = Vec::new();
    for (_, b) in admitted.iter() {
        let holder = b.at(&["envelope", "kind"]).and_then(Value::as_str);
        if holder != Some("platform_constitution") && holder != Some("kind_contract") {
            continue;
        }
        let contract_for = if holder == Some("kind_contract") { b.at(&["declaration", "contract_for"]).and_then(Value::as_str).map(String::from) } else { None };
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
                kind: contract_for.clone().or_else(|| text(c, "kind")),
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
const BUILT_IN: [&str; 15] = [
    "block_part_missing_or_unlisted", "candidate_declares_no_identity", "candidate_differs_from_proposal",
    "candidate_has_no_block_or_more_than_one", "declaration_field_not_defined_by_kind",
    "declaration_value_misfits_contract", "envelope_field_missing_or_unlisted", "envelope_value_misfits_definition",
    "kind_absent_or_unregistered", "proposal_carries_policy_artifact",
    "reference_has_no_exact_match_in_index", "reference_to_superseded_identity", "transform_reaches_an_effecting_capability",
    "two_candidates_declare_one_identity", "vocabulary_not_named_by_profile",
];

pub fn context(admitted: &Index, vocabulary: &str, profile: &str, proposed: &[Value], proposer: Option<&str>) -> Ctx {
    let all = V::Map(Rc::new(admitted.iter().map(|(i, b)| (i.clone(), from_value(b))).collect()));
    let vocab = admitted.get(vocabulary).and_then(|v| v.get("declaration")).map(from_value).unwrap_or(V::Null);
    Ctx {
        globals: vec![
            ("admitted".into(), all.clone()),
            ("vocab".into(), vocab),
            ("vocabulary_id".into(), s(vocabulary)),
            ("profile_id".into(), s(profile)),
            ("proposed".into(), V::List(Rc::new(proposed.iter().map(from_value).collect()))),
            ("proposer".into(), proposer.map(s).unwrap_or(V::Null)),
            ("built_in".into(), V::List(Rc::new(BUILT_IN.iter().map(|c| s(c)).collect()))),
        ],
        admitted: all,
        by_kind: RefCell::new(HashMap::new()),
        steps: Cell::new(0),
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
            ctx.steps.set(0);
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Run the shared cases in `tests/cel_cases.txt`. `tools/tests/cel_cases.py` in
    /// `pgc-ri2-transformation` runs the same file through the Python reader.
    #[test]
    fn shared_cases() {
        let mut failed = Vec::new();
        for line in include_str!("../tests/cel_cases.txt").lines() {
            if line.trim().is_empty() || line.starts_with('#') {
                continue;
            }
            let mut parts = line.splitn(3, '\t');
            let (want, expr, bindings) = (parts.next().unwrap(), parts.next().unwrap(), parts.next().unwrap());
            let globals = match crate::yaml::scalar(bindings).map(|v| from_value(&v)) {
                Ok(V::Map(m)) => m.iter().cloned().collect(),
                other => panic!("bindings {bindings} do not read as a mapping: {other:?}"),
            };
            let ctx = Ctx { steps: Cell::new(0), admitted: V::Map(Rc::new(vec![])), globals, by_kind: RefCell::new(HashMap::new()) };
            let got = match parse(expr).and_then(|n| eval(&n, &Rc::new(Env::Nil), &ctx)).and_then(truth) {
                Ok(true) => "true",
                Ok(false) => "false",
                Err(_) => "fault",
            };
            if got != want {
                failed.push(format!("{expr}: expected {want}, got {got}"));
            }
        }
        assert!(failed.is_empty(), "{} failed:\n{}", failed.len(), failed.join("\n"));
    }
}
