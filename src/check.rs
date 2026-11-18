//! Construction's admission: read a proposal, establish its closure, then judge its candidates.
//! The rules live in the artifacts. This code finds each condition, and the invariant whose
//! `refuses_when` names it is the rule that refuses.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

use crate::fields::{fits_mapping, is_identity, Finding, Index, Run};
use crate::record::Determination;
use crate::value::{repr, repr_str, show, Map, Value};
use crate::yaml;

const PROPOSAL_FIELDS: [&str; 5] = ["proposal", "baseline", "proposed_by", "closure", "candidates"];
const CLOSURE_FIELDS: [&str; 2] = ["claimed_profile", "policy"];
const ENTRY_FIELDS: [&str; 3] = ["identity", "file", "sha256"];
const POLICY_LANES: [&str; 2] = ["platform_policy", "domain_policy"];

type Findings = HashMap<PathBuf, Vec<Finding>>;

fn f3(c: &str, p: &str, d: impl Into<String>) -> Finding {
    (c.into(), p.into(), d.into())
}

fn name(f: &Path) -> String {
    f.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn ident(b: Option<&Value>) -> Option<&str> {
    b.and_then(|b| b.str_at(&["envelope", "identity"]))
}

fn kind_of(b: &Value) -> &str {
    b.str_at(&["envelope", "kind"]).unwrap_or("")
}

fn same_keys(m: &Map, want: &[&str]) -> bool {
    let mut a: Vec<&str> = m.keys().collect();
    let mut b = want.to_vec();
    a.sort();
    b.sort();
    a == b
}

pub fn read_proposal(path: &Path) -> Result<Value, String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let prop = yaml::read(&text, true)?;
    if !prop.as_map().is_some_and(|m| same_keys(m, &PROPOSAL_FIELDS)) {
        return Err(format!("a proposal holds exactly {}", PROPOSAL_FIELDS.join(", ")));
    }
    if !prop.get("closure").and_then(Value::as_map).is_some_and(|m| same_keys(m, &CLOSURE_FIELDS)) {
        return Err(format!("a closure holds exactly {}", CLOSURE_FIELDS.join(", ")));
    }
    let entries: Vec<&Value> = prop.at(&["closure", "policy"]).map(Value::list).unwrap_or(&[]).iter()
        .chain(prop.get("candidates").map(Value::list).unwrap_or(&[]).iter())
        .collect();
    for c in &entries {
        if !c.as_map().is_some_and(|m| same_keys(m, &ENTRY_FIELDS)) {
            return Err(format!("each entry holds exactly {}: {}", ENTRY_FIELDS.join(", "), repr(c)));
        }
    }
    let files: Vec<String> = entries.iter().map(|c| show(c.get("file"))).collect();
    if files.iter().collect::<HashSet<_>>().len() != files.len() {
        return Err("the proposal lists one file twice".into());
    }
    Ok(prop)
}

/// Read each listed file, checking it against its entry. Return the files in listed order.
fn load(entries: &[Value], base: &Path, blocks: &mut HashMap<PathBuf, Value>, early: &mut Findings) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for c in entries {
        let rel = show(c.get("file"));
        let f = base.join(&rel);
        files.push(f.clone());
        let e = early.entry(f.clone()).or_default();
        let Ok(bytes) = std::fs::read(&f) else {
            e.push(f3("candidate_differs_from_proposal", "file", format!("{rel} does not exist")));
            continue;
        };
        let actual = sha256_hex(&bytes);
        let listed = show(c.get("sha256"));
        if actual != listed {
            let short: String = listed.chars().take(12).collect();
            e.push(f3("candidate_differs_from_proposal", "file", format!("the proposal lists sha256 {short}…, the file has {}…", &actual[..12])));
            continue;
        }
        let text = String::from_utf8_lossy(&bytes).replace("\r\n", "\n");
        let found = yaml::blocks_in(&text);
        if found.len() != 1 {
            e.push(f3("candidate_has_no_block_or_more_than_one", "file", format!("{} machine blocks", found.len())));
            continue;
        }
        let b = yaml::read(&found[0], false).map_err(|err| format!("{rel} has an unreadable machine block: {err}"))?;
        let declared = ident(Some(&b)).map(String::from);
        let id = show(c.get("identity"));
        if let Some(d) = declared.filter(|d| *d != id) {
            e.push(f3("candidate_differs_from_proposal", "block.envelope.identity", format!("the proposal lists {id}, the block declares {d}")));
        }
        blocks.insert(f, b);
    }
    Ok(files)
}

fn condition(kind: &str, path: &str) -> &'static str {
    if kind == "unresolved" {
        return "reference_has_no_exact_match_in_index";
    }
    if path == "block.envelope.identity" && (kind == "missing" || kind == "misfit") {
        return "candidate_declares_no_identity";
    }
    if path == "block.envelope.kind" {
        return "kind_absent_or_unregistered";
    }
    if path.starts_with("block.envelope") {
        if (kind == "missing" || kind == "unowned") && path.matches('.').count() == 2 {
            return "envelope_field_missing_or_unlisted";
        }
        return "envelope_value_misfits_definition";
    }
    if path.starts_with("declaration") {
        if kind == "unowned" {
            return "declaration_field_not_defined_by_kind";
        }
        return "declaration_value_misfits_contract";
    }
    "block_part_missing_or_unlisted"
}

fn identities_in(v: &Value, out: &mut Vec<String>) {
    match v {
        Value::Str(s) if crate::fields::is_identity(s) => {
            if !out.contains(s) {
                out.push(s.clone());
            }
        }
        Value::List(l) => l.iter().for_each(|x| identities_in(x, out)),
        Value::Map(m) => m.0.iter().for_each(|(_, x)| identities_in(x, out)),
        _ => {}
    }
}

pub struct Anchors {
    pub machine_block: String,
    pub vocabulary: String,
}

/// Check every block against the admitted set. Return each file's refusals, or None when the
/// machine-block definition or the vocabulary is itself missing from the admitted set.
fn check_round(group: &[(PathBuf, Value)], admitted: &Index, candidates: &HashSet<String>, policy_allowed: bool, a: &Anchors) -> Option<Findings> {
    let vocab = admitted.get(&a.vocabulary)?.get("declaration")?.clone();
    let machine_block = admitted.get(&a.machine_block)?.at(&["declaration", "defines", "machine_block"])?.clone();
    let entries = vocab.get("vocabulary").map(Value::list).unwrap_or(&[]);
    let field = |e: &Value, k: &str| show(e.get(k));
    let kinds: HashSet<String> = entries.iter().map(|e| field(e, "kind")).collect();
    let lane_of: HashMap<String, String> = entries.iter().map(|e| (field(e, "kind"), field(e, "lane"))).collect();
    let assertion_of: HashMap<String, String> = entries.iter().map(|e| (field(e, "kind"), field(e, "governance_assertion"))).collect();
    let category_of: HashMap<String, String> = entries.iter().map(|e| (field(e, "kind"), field(e, "category"))).collect();
    let category_rule: HashMap<String, Value> = vocab.get("categories").map(Value::list).unwrap_or(&[]).iter().map(|c| (field(c, "category"), c.clone())).collect();
    let registry: HashMap<String, String> = vocab.get("registry").map(Value::list).unwrap_or(&[]).iter().map(|e| (field(e, "kind"), field(e, "contract"))).collect();
    let mut run = Run { artifacts: admitted, candidates, kinds: &kinds, root: Value::Map(Map::default()) };
    let mut refusals = Findings::new();
    for (f, b) in group {
        let mut rs: Vec<Finding> = Vec::new();
        let mut found: Vec<Finding> = Vec::new();
        fits_mapping(b, machine_block.get("fields").map(Value::map).unwrap_or(&Map::default()), "block", &run, &mut found);
        let kind_v = b.at(&["envelope", "kind"]);
        let kind = show(kind_v);
        let gov = b.at(&["envelope", "governance"]);
        if !policy_allowed && lane_of.get(&kind).is_some_and(|l| POLICY_LANES.contains(&l.as_str())) {
            rs.push(f3("proposal_carries_policy_artifact", "block.envelope.kind", format!("{kind} belongs to the {} lane, which judges the proposal", lane_of[&kind])));
        }
        if assertion_of.get(&kind).map(String::as_str) == Some("required") && gov.and_then(|g| g.str_at(&["governed_by"])) == Some("genesis") {
            rs.push(f3("governance_assertion_missing_where_kind_requires", "block.envelope.governance.governed_by", format!("{kind} must name what governs it, and may not write genesis")));
        }
        if let Some(auth) = gov.and_then(|g| g.str_at(&["authority"])).and_then(|id| admitted.get(id)) {
            if kind_of(auth) == "authority" && !auth.at(&["declaration", "jurisdiction", "subjects"]).map(|s| s.strs()).unwrap_or_default().contains(&kind.as_str()) {
                rs.push(f3("authority_lacks_jurisdiction_over_subject", "block.envelope.governance.authority", format!("{} does not govern {kind}", show(auth.at(&["envelope", "identity"])))));
            }
        }
        let contract_id = registry.get(&kind).cloned().unwrap_or_else(|| "unlisted".into());
        if kinds.contains(&kind) && !admitted.contains(&contract_id) {
            found.push(f3("kind", "block.envelope.kind", format!("{kind} has no admitted contract ({contract_id})")));
        } else if kinds.contains(&kind) && b.get("declaration").is_some() {
            let contract = admitted.get(&contract_id).and_then(|c| c.get("declaration")).cloned().unwrap_or(Value::Map(Map::default()));
            let trace: Vec<&str> = contract.get("trace_fields").map(|t| t.strs()).unwrap_or_default();
            // The category contract: references reach only allowed categories, and only normative
            // elements govern (GO-5, GO-6 to GO-8).
            let own = category_of.get(&kind).and_then(|c| category_rule.get(c));
            let mut kept = Map::default();
            for (k, v) in &b.get("declaration").unwrap().map().0 {
                if !trace.contains(&k.as_str()) {
                    kept.insert(k.clone(), v.clone());
                }
            }
            let mut refs = Vec::new();
            identities_in(&Value::Map(kept), &mut refs);
            refs.sort();
            for r in refs {
                if let (Some(t), Some(own)) = (admitted.get(&r), own) {
                    let tcat = category_of.get(kind_of(t)).cloned();
                    let may: Vec<&str> = own.get("may_reference").map(|m| m.strs()).unwrap_or_default();
                    if !tcat.as_deref().is_some_and(|c| may.contains(&c)) {
                        rs.push(f3("reference_outside_category_contract", "declaration", format!("{} {kind} refers to {r}, which is {}", show_opt(category_of.get(&kind)), show_opt(tcat.as_ref()))));
                    }
                }
            }
            if let Some(Value::List(gb)) = gov.and_then(|g| g.get("governed_by")) {
                for r in gb.iter().map(|v| show(Some(v))) {
                    if let Some(t) = admitted.get(&r) {
                        let tcat = category_of.get(kind_of(t)).cloned();
                        let grants = tcat.as_ref().and_then(|c| category_rule.get(c)).and_then(|c| c.get("grants_authority")).and_then(Value::as_str);
                        if grants != Some("grants_authority") {
                            rs.push(f3("governed_by_names_an_element_without_authority", "block.envelope.governance.governed_by", format!("{r} is {}, and only normative elements govern", show_opt(tcat.as_ref()))));
                        }
                    }
                }
            }
            let traced: Vec<String> = trace.iter().map(|t| format!("declaration.{t}")).collect();
            let mut sub = Vec::new();
            run.root = b.get("declaration").unwrap().clone();
            fits_mapping(b.get("declaration").unwrap(), contract.get("fields").map(Value::map).unwrap_or(&Map::default()), "declaration", &run, &mut sub);
            found.extend(sub.into_iter().filter(|x| !(x.0 == "unresolved" && traced.iter().any(|t| x.1.starts_with(t.as_str())))));
        }
        // A transform's `calls` points only at transforms, so a misfit there is a transform that
        // reaches an effect (CP-7).
        let pure = kind == "platform_capability_transform";
        for (k, path, detail) in found {
            let c = if pure && k == "misfit" && path.starts_with("declaration.calls[") { "transform_reaches_an_effecting_capability" } else { condition(&k, &path) };
            rs.push((c.into(), path, detail));
        }
        refusals.insert(f.clone(), rs);
    }
    Some(refusals)
}

fn show_opt(s: Option<&String>) -> String {
    s.cloned().unwrap_or_else(|| "None".into())
}

pub enum Settled {
    Admitted(Index, Findings),
    AnchorsMissing(Vec<String>),
}

/// Check one group of files against an index that starts from `base`. Construction's index holds
/// admitted artifacts only, so refusing one artifact can refuse the artifacts that refer to it.
/// Check again until a round refuses nothing new.
fn settle(files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, early: &mut Findings, base: &Index, policy_allowed: bool, a: &Anchors, against_baseline: bool) -> Settled {
    let mut owners: Vec<(String, Vec<PathBuf>)> = Vec::new();
    for f in files {
        if let Some(id) = ident(blocks.get(f)) {
            match owners.iter_mut().find(|(i, _)| i == id) {
                Some((_, fs)) => fs.push(f.clone()),
                None => owners.push((id.to_string(), vec![f.clone()])),
            }
        }
    }
    for (id, fs) in &owners {
        if fs.len() > 1 || base.contains(id) {
            for f in fs {
                // Against a baseline, an identity kept with another canonical form is an amendment in
                // disguise (SU-11, ID-5). An identity repeated unchanged is a second arrival (ID-4).
                let changed = against_baseline && fs.len() == 1 && base.get(id).is_some_and(|b| Some(b) != blocks.get(f));
                let finding = if changed {
                    f3("identity_kept_while_canonical_form_changed", "block.envelope.identity", format!("{id} is in the baseline with another canonical form, and a change takes a new identity"))
                } else {
                    f3("two_candidates_declare_one_identity", "block.envelope.identity", id.clone())
                };
                early.entry(f.clone()).or_default().push(finding);
            }
        }
    }
    let file_of: Vec<(String, PathBuf)> = owners.iter().filter(|(i, fs)| fs.len() == 1 && !base.contains(i)).map(|(i, fs)| (i.clone(), fs[0].clone())).collect();
    let group: Vec<(PathBuf, Value)> = files.iter().filter_map(|f| blocks.get(f).map(|b| (f.clone(), b.clone()))).collect();
    let mut known: HashSet<String> = owners.iter().map(|(i, _)| i.clone()).collect();
    known.extend(base.order.iter().cloned());
    let mut admitted = base.clone();
    for (i, f) in &file_of {
        if early.get(f).is_none_or(Vec::is_empty) {
            admitted.insert(i.clone(), blocks[f].clone());
        }
    }
    let mut first: Option<Findings> = None;
    let mut last = Findings::new();
    loop {
        let Some(late) = check_round(&group, &admitted, &known, policy_allowed, a) else {
            // Name the invariant behind each reason, from the invariants admitted so far (EN-12).
            let by = invariants_by_condition(&admitted);
            let named = |c: &str| by.get(c).cloned().unwrap_or_else(|| "GAP: no admitted invariant".into());
            let mut reasons = Vec::new();
            for anchor in [&a.machine_block, &a.vocabulary] {
                match file_of.iter().find(|(i, _)| i == anchor) {
                    Some((_, f)) => {
                        let mut found: Vec<&Finding> = early.get(f).into_iter().flatten().chain(last.get(f).into_iter().flatten()).collect();
                        found.sort();
                        for (c, p, d) in found {
                            reasons.push(format!("{anchor} · {} · {c} {p}: {d}", named(c)));
                        }
                    }
                    None => reasons.push(format!("{anchor} ·  : no admitted artifact declares it")),
                }
            }
            reasons.push(String::new());
            reasons.push("The first round found these refusals, before they spread:".into());
            for f in files {
                let firsts = first.as_ref().and_then(|x| x.get(f));
                let mut found: Vec<&Finding> = early.get(f).into_iter().flatten().chain(firsts.into_iter().flatten()).collect();
                found.sort();
                for (c, p, d) in found {
                    reasons.push(format!("  {} · {} · {c} {p}: {d}", name(f), named(c)));
                }
            }
            return Settled::AnchorsMissing(reasons);
        };
        if first.is_none() {
            first = Some(late.clone());
        }
        last = late.clone();
        let mut still = base.clone();
        for (i, b) in admitted.iter() {
            if let Some((_, f)) = file_of.iter().find(|(x, _)| x == i) {
                if late.get(f).is_none_or(Vec::is_empty) && early.get(f).is_none_or(Vec::is_empty) {
                    still.insert(i.clone(), b.clone());
                }
            }
        }
        if still.len() == admitted.len() {
            break;
        }
        admitted = still;
    }
    let result = files.iter().map(|f| {
        let mut all = early.get(f).cloned().unwrap_or_default();
        all.extend(last.get(f).cloned().unwrap_or_default());
        (f.clone(), all)
    }).collect();
    Settled::Admitted(admitted, result)
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// How many times `word` appears in `text` with no word character on either side.
fn count_word(text: &str, word: &str) -> usize {
    let mut n = 0;
    let mut start = 0;
    while let Some(pos) = text[start..].find(word) {
        let at = start + pos;
        let end = at + word.len();
        let before = text[..at].chars().next_back().is_some_and(is_word_char);
        let after = text[end..].chars().next().is_some_and(is_word_char);
        if !before && !after {
            n += 1;
        }
        start = end;
    }
    n
}

/// Where X supersedes Y, nothing in the composition names Y except X's `supersedes` field, in the
/// machine block or in the prose (SU-5, SU-6). The check reads prose only to refuse.
fn referential_closure(files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, early: &mut Findings) {
    let mut successor_of: Vec<(String, PathBuf)> = Vec::new();
    let mut owner: HashMap<String, PathBuf> = HashMap::new();
    for f in files {
        let Some(b) = blocks.get(f) else { continue };
        if let Some(id) = ident(Some(b)) {
            owner.insert(id.into(), f.clone());
        }
        if let Some(pred) = b.str_at(&["envelope", "governance", "supersedes"]) {
            match successor_of.iter_mut().find(|(p, _)| p == pred) {
                Some(slot) => slot.1 = f.clone(),
                None => successor_of.push((pred.into(), f.clone())),
            }
        }
    }
    for (pred, succ) in &successor_of {
        let word = pred.rsplit("::").next().unwrap_or(pred);
        for f in files {
            if owner.get(pred) == Some(f) {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(f) else { continue };
            let allowed = if f == succ { 1 } else { 0 };
            if count_word(&text, word) > allowed {
                early.entry(f.clone()).or_default().push(f3("reference_to_superseded_identity", "file", format!("names {pred}, which {} supersedes", name(succ))));
            }
        }
    }
}

/// Find the vocabulary through the claimed profile (KV-1), and the machine-block definition through
/// the one constitution that defines it. Refuse every vocabulary the profile does not name.
fn find_anchors(profile: &str, policy_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, early: &mut Findings) -> Option<Anchors> {
    let mut by_id: Vec<(Option<String>, PathBuf)> = Vec::new();
    for f in policy_files {
        if let Some(b) = blocks.get(f) {
            let id = ident(Some(b)).map(String::from);
            match by_id.iter_mut().find(|(i, _)| *i == id) {
                Some(slot) => slot.1 = f.clone(),
                None => by_id.push((id, f.clone())),
            }
        }
    }
    let prof = by_id.iter().find(|(i, _)| i.as_deref() == Some(profile)).and_then(|(_, f)| blocks.get(f));
    let named = prof.and_then(|p| p.at(&["declaration", "refers_to", "kind_vocabulary"]));
    let definers: Vec<String> = by_id.iter()
        .filter(|(_, f)| blocks[f].at(&["declaration", "defines"]).and_then(Value::as_map).is_some_and(|m| m.contains("machine_block")))
        .map(|(i, _)| show(i.as_ref().map(|s| Value::Str(s.clone())).as_ref()))
        .collect();
    let named_s = named.and_then(Value::as_str).filter(|s| !s.is_empty());
    if named_s.is_none() || definers.len() != 1 {
        println!("closure failure: the claimed profile must name a kind vocabulary, and exactly one");
        let shown = named.map(repr).unwrap_or_else(|| "None".into());
        let defs = format!("[{}]", definers.iter().map(|d| repr_str(d)).collect::<Vec<_>>().join(", "));
        println!("constitution must define the machine block. Found vocabulary {shown}, definers {defs}.");
        return None;
    }
    let vocabulary = named_s.unwrap().to_string();
    for f in policy_files {
        let Some(b) = blocks.get(f) else { continue };
        if kind_of(b) == "kind_vocabulary" && ident(Some(b)) != Some(vocabulary.as_str()) {
            early.entry(f.clone()).or_default().push(f3("vocabulary_not_named_by_profile", "block.envelope.identity", format!("the profile names {vocabulary}, not {}", show(b.at(&["envelope", "identity"])))));
        }
    }
    Some(Anchors { machine_block: definers[0].clone(), vocabulary })
}

/// The vocabulary and its registry agree (KV-3, GS-2).
fn vocabulary_findings(vocab: &Value, index: &Index) -> Vec<String> {
    let prefix = |lane: &str| match lane { "platform_policy" => "PP", "platform_behavior" => "PB", "domain_policy" => "DP", "domain_behavior" => "DB", _ => "??" };
    let entries = vocab.get("vocabulary").map(Value::list).unwrap_or(&[]);
    let kinds: Vec<String> = entries.iter().map(|e| show(e.get("kind"))).collect();
    let codes: Vec<String> = entries.iter().map(|e| show(e.get("code"))).collect();
    let twice = |xs: &Vec<String>| { let mut d: Vec<String> = xs.iter().filter(|x| xs.iter().filter(|y| y == x).count() > 1).cloned().collect(); d.sort(); d.dedup(); d };
    let mut out: Vec<String> = twice(&kinds).into_iter().map(|k| format!("kind {k} listed twice")).collect();
    out.extend(twice(&codes).into_iter().map(|c| format!("code {c} listed twice")));
    for e in entries {
        let (code, lane) = (show(e.get("code")), show(e.get("lane")));
        if !code.starts_with(prefix(&lane)) {
            out.push(format!("code {code} lacks the {} prefix of {lane}", prefix(&lane)));
        }
    }
    let reg_entries = vocab.get("registry").map(Value::list).unwrap_or(&[]);
    let reg: Vec<String> = reg_entries.iter().map(|e| show(e.get("kind"))).collect();
    out.extend(reg.iter().filter(|k| !kinds.contains(k)).map(|k| format!("registry names {k}, which the vocabulary lacks")));
    let mut uniq = kinds.clone();
    uniq.sort();
    uniq.dedup();
    for k in uniq {
        let n = reg.iter().filter(|r| **r == k).count();
        if n != 1 {
            out.push(format!("registry lists {k} {n} times"));
        }
    }
    for e in reg_entries {
        let contract = show(e.get("contract"));
        if let Some(c) = index.get(&contract) {
            let cf = c.at(&["declaration", "contract_for"]);
            if show(cf) != show(e.get("kind")) {
                out.push(format!("{contract} is for {}, not {}", show(cf), show(e.get("kind"))));
            }
        }
    }
    out
}

fn report(title: &str, files: &[PathBuf], refusals: &Findings, refused_by: &HashMap<String, String>, gaps: &mut Vec<String>, blocks: &HashMap<PathBuf, Value>, det: &mut Determination) -> usize {
    println!("{title}");
    let mut refused = 0;
    for f in files {
        let mut rs = refusals.get(f).cloned().unwrap_or_default();
        rs.sort();
        println!("{}{}", if rs.is_empty() { "  ok      " } else { "  refused " }, name(f));
        refused += usize::from(!rs.is_empty());
        for (c, p, d) in rs {
            let inv = refused_by.get(&c);
            if inv.is_none() && !gaps.contains(&c) {
                gaps.push(c.clone());
            }
            if let Some(ids) = inv {
                let who = ident(blocks.get(f)).map(String::from).unwrap_or_else(|| name(f));
                for i in identities_in_text(ids) {
                    det.violations.push((i, crate::record::violation(&who, &c, &p)));
                }
            }
            println!("            {} · {c}", inv.cloned().unwrap_or_else(|| "GAP: no admitted invariant".into()));
            println!("              {p}: {d}");
        }
    }
    refused
}

/// Each condition, with every invariant that names it, sorted and joined by ", ". Several invariants
/// may name one condition, and a refusal under it violates each of them. An invariant with a title
/// shows it beside its identity.
fn invariants_by_condition(index: &Index) -> HashMap<String, String> {
    let mut by: HashMap<String, Vec<String>> = HashMap::new();
    for (i, b) in index.iter().filter(|(_, b)| kind_of(b) == "platform_invariant") {
        if let Some(c) = b.str_at(&["declaration", "refuses_when"]) {
            let shown = match b.str_at(&["declaration", "title"]) {
                Some(t) => format!("{i} ({t})"),
                None => i.clone(),
            };
            by.entry(c.to_string()).or_default().push(shown);
        }
    }
    by.into_iter().map(|(c, mut ids)| {
        ids.sort();
        (c, ids.join(", "))
    }).collect()
}

/// The identities in a shown list of invariants, leaving out their titles. A record names
/// identities only.
fn identities_in_text(shown: &str) -> Vec<String> {
    shown.split([' ', ',', '(', ')']).filter(|t| is_identity(t)).map(String::from).collect()
}

fn add(result: &mut Findings, f: &Path, c: &str, p: &str, d: String) {
    result.entry(f.to_path_buf()).or_default().push(f3(c, p, d));
}

pub fn run(proposal: &Path, snapshots: Option<&Path>, det: &mut Determination) -> (i32, Option<crate::seal::Admitted>) {
    let prop = match read_proposal(proposal) {
        Ok(p) => p,
        Err(e) => {
            println!("refused: {} is malformed: {e}", name(proposal));
            det.closure_failed = true;
            return (1, None);
        }
    };
    let digest = sha256_hex(&std::fs::read(proposal).unwrap_or_default());
    let profile = show(prop.at(&["closure", "claimed_profile"]));
    println!("proposal {} · sha256 {digest}", show(prop.get("proposal")));
    println!("claims {profile} · baseline {}\n", show(prop.get("baseline")));
    det.subject_ref = digest.clone();
    det.claimed = profile.clone();
    det.input_ref = match show(prop.get("baseline")).as_str() {
        "none" => show(prop.get("proposal")),
        b => format!("{}@{b}", show(prop.get("proposal"))),
    };

    let base = proposal.parent().unwrap_or(Path::new("."));
    let mut blocks = HashMap::new();
    let mut early = Findings::new();
    let loaded = load(prop.at(&["closure", "policy"]).map(Value::list).unwrap_or(&[]), base, &mut blocks, &mut early)
        .and_then(|p| load(prop.get("candidates").map(Value::list).unwrap_or(&[]), base, &mut blocks, &mut early).map(|c| (p, c)));
    let (policy_files, candidate_files) = match loaded {
        Ok(x) => x,
        Err(e) => {
            println!("refused: {e}");
            det.closure_failed = true;
            return (1, None);
        }
    };
    let mut gaps = Vec::new();
    let all: Vec<PathBuf> = policy_files.iter().chain(&candidate_files).cloned().collect();
    referential_closure(&all, &blocks, &mut early);
    let baseline = show(prop.get("baseline"));
    if baseline != "none" {
        return against_baseline(&prop, &profile, &baseline, snapshots, &policy_files, &candidate_files, &blocks, &mut early, gaps, det);
    }
    let Some(anchors) = find_anchors(&profile, &policy_files, &blocks, &mut early) else {
        det.closure_failed = true;
        return (1, None);
    };

    // The closure judges the proposal, so construction establishes it first (SM-4). If any part of
    // the closure is refused, construction refuses the whole proposal and judges no candidate.
    let (closure, mut result) = match settle(&policy_files, &blocks, &mut early, &Index::default(), true, &anchors, false) {
        Settled::Admitted(c, r) => (c, r),
        Settled::AnchorsMissing(reasons) => {
            println!("closure failure: the machine-block definition and the vocabulary must be admitted.");
            println!("{}", reasons.iter().map(|r| format!("  {r}")).collect::<Vec<_>>().join("\n"));
            for r in &reasons {
                let parts: Vec<&str> = r.split(" · ").collect();
                if parts.len() > 2 && !identities_in_text(parts[1]).is_empty() {
                    let mut cp = parts[2].split_whitespace();
                    let (c, p) = (cp.next().unwrap_or(""), cp.next().unwrap_or("").trim_end_matches(':'));
                    for i in identities_in_text(parts[1]) {
                        det.violations.push((i, crate::record::violation(parts[0].trim(), c, p)));
                    }
                }
            }
            det.closure_failed = true;
            return (1, None);
        }
    };
    closure_rules(&profile, &anchors, &policy_files, &candidate_files, &blocks, &closure, &mut result);
    let by_cond = invariants_by_condition(&closure);
    (det.closure, det.rules) = closure_of(&closure, &anchors);
    let refused_policy = report("closure (the policy that judges the proposal)", &policy_files, &result, &by_cond, &mut gaps, &blocks, det);
    let profile_ok = closure.get(&profile).is_some_and(|b| kind_of(b) == "platform_profile");
    if refused_policy > 0 || !profile_ok {
        let why = if refused_policy > 0 { format!("{refused_policy} closure artifacts refused") } else { format!("{profile} is not an admitted platform profile in the closure") };
        println!("\nclosure failure: {why}.");
        det.closure_failed = true;
        println!("Construction refuses the whole proposal and judges no candidate (SM-4).");
        return (1, None);
    }

    judge(&prop, &profile, &candidate_files, &blocks, &mut early, &closure, &anchors, &by_cond, policy_files.len(), gaps, det)
}

/// The rules that read the whole policy closure: projections, authorities, the vocabulary, both
/// ends of each governing relation, the evidence floor and obligation coverage.
fn closure_rules(profile: &str, anchors: &Anchors, policy_files: &[PathBuf], candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, closure: &Index, result: &mut Findings) {
    let id_of = |f: &PathBuf| ident(blocks.get(f)).map(String::from);
    let admitted_files = |kind: &str| -> Vec<(String, PathBuf)> {
        policy_files.iter().filter_map(|f| {
            let b = blocks.get(f)?;
            let i = ident(Some(b))?;
            (closure.contains(i) && kind_of(b) == kind).then(|| (i.to_string(), f.clone()))
        }).collect()
    };

    // Every projection the profile selects needs an admitted projection contract (PJ-3).
    if let Some(pb) = closure.get(profile).filter(|b| kind_of(b) == "platform_profile") {
        let contracted: Vec<String> = closure.iter().filter(|(_, b)| kind_of(b) == "projection_contract").map(|(_, b)| show(b.at(&["declaration", "projection"]))).collect();
        let missing: Vec<String> = pb.at(&["declaration", "projections"]).map(|p| p.strs()).unwrap_or_default().into_iter().filter(|x| !contracted.iter().any(|c| c == x)).map(String::from).collect();
        if !missing.is_empty() {
            if let Some(f) = policy_files.iter().find(|f| id_of(f).as_deref() == Some(profile)) {
                add(result, f, "selected_projection_has_no_contract", "declaration.projections", format!("no admitted projection contract for {}", missing.join(", ")));
            }
        }
    }
    // Each projection has one contract, named after it (PJ-3).
    let pj = admitted_files("projection_contract");
    let mut claims: Vec<(String, Vec<String>)> = Vec::new();
    for (i, f) in &pj {
        let proj = show(blocks[f].at(&["declaration", "projection"]));
        match claims.iter_mut().find(|(p, _)| *p == proj) {
            Some((_, v)) => v.push(i.clone()),
            None => claims.push((proj, vec![i.clone()])),
        }
    }
    for (i, f) in &pj {
        let proj = show(blocks[f].at(&["declaration", "projection"]));
        let local = i.split_once("::").map(|x| x.1).unwrap_or(i);
        let after = local.split_once('_').map(|x| x.1).unwrap_or(local);
        let nm = match after.rfind("_V") {
            Some(at) if after[at + 2..].chars().all(|c| c.is_ascii_digit()) && after.len() > at + 2 => &after[..at],
            _ => after,
        };
        if nm != proj.to_uppercase() {
            add(result, f, "projection_contract_misnamed_or_shared", "block.envelope.identity", format!("{i} names {nm}, but declares projection {proj}"));
        }
        let mut owners = claims.iter().find(|(p, _)| *p == proj).map(|x| x.1.clone()).unwrap_or_default();
        if owners.len() > 1 {
            owners.sort();
            add(result, f, "projection_contract_misnamed_or_shared", "declaration.projection", format!("{proj} has {} contracts: {}", owners.len(), owners.join(", ")));
        }
    }
    // A profile with no interaction boundary states how its read surface is reached (IN-15).
    for (_, f) in admitted_files("platform_profile") {
        let d = blocks[&f].get("declaration").cloned().unwrap_or(Value::Map(Map::default()));
        let facilities = d.get("facilities").map(|x| x.strs()).unwrap_or_default();
        if !facilities.contains(&"interaction_boundary") && d.str_at(&["read_surface", "reach"]) == Some("not_applicable") {
            add(result, &f, "read_surface_reach_unstated", "declaration.read_surface.reach", "facilities leave out interaction_boundary, and reach is not_applicable".into());
        }
    }
    // Each invariant's evidence fits its form (EN-5).
    for (_, f) in admitted_files("platform_invariant") {
        let d = blocks[&f].get("declaration").cloned().unwrap_or(Value::Map(Map::default()));
        let disc = d.get("discharge").cloned().unwrap_or(Value::Map(Map::default()));
        let obs = disc.get("observational").map(|o| o.map().clone()).unwrap_or_default();
        if d.str_at(&["form"]) == Some("refusal") {
            let mut lacks: Vec<&str> = ["admitted", "refused", "mutation", "attribution"].into_iter().filter(|k| !obs.contains(k)).collect();
            if d.get("refuses_when").is_none() {
                lacks.push("refuses_when");
            }
            if !lacks.is_empty() {
                add(result, &f, "invariant_form_and_evidence_disagree", "declaration.discharge", format!("a refusal lacks {}", lacks.join(", ")));
            }
        } else {
            let mut wrong: Vec<String> = Vec::new();
            if d.get("refuses_when").is_some() {
                wrong.push("names a refuses_when".into());
            }
            wrong.extend(obs.keys().filter(|k| *k != "shows").map(|k| format!("holds the refusal case {k}")));
            if !["structural", "comparative", "derivational"].iter().any(|k| disc.get(k).is_some()) {
                wrong.push("needs structural, comparative or derivational evidence".into());
            }
            if !wrong.is_empty() {
                add(result, &f, "invariant_form_and_evidence_disagree", "declaration.discharge", format!("a property {}", wrong.join("; ")));
            }
        }
    }
    // Authorities: one genesis root, none self-made, no shared decision (CA-2, CA-3); the profile's
    // authority governs no candidate (CA-4).
    let auths = admitted_files("authority");
    let roots: Vec<String> = auths.iter().filter(|(_, f)| blocks[f].str_at(&["declaration", "constituted_by"]) == Some("genesis")).map(|(i, _)| i.clone()).collect();
    for (i, f) in &auths {
        let d = &blocks[f];
        let by = d.str_at(&["declaration", "constituted_by"]);
        if by == Some(i.as_str()) {
            add(result, f, "authority_not_constituted", "declaration.constituted_by", format!("{i} constitutes itself"));
        }
        if by == Some("genesis") && roots.len() != 1 {
            add(result, f, "authority_not_constituted", "declaration.constituted_by", format!("{} genesis roots: {}", roots.len(), roots.join(", ")));
        }
        let mine: HashSet<&str> = d.at(&["declaration", "jurisdiction", "decisions"]).map(|x| x.strs()).unwrap_or_default().into_iter().collect();
        for (j, g) in &auths {
            if j != i {
                let theirs: HashSet<&str> = blocks[g].at(&["declaration", "jurisdiction", "decisions"]).map(|x| x.strs()).unwrap_or_default().into_iter().collect();
                let mut shared: Vec<&str> = mine.intersection(&theirs).copied().collect();
                if !shared.is_empty() {
                    shared.sort();
                    add(result, f, "two_authorities_claim_one_decision", "declaration.jurisdiction.decisions", format!("{} also claimed by {j}", shared.join(", ")));
                }
            }
        }
    }
    let prof_auth = closure.get(profile).and_then(|b| b.str_at(&["envelope", "governance", "authority"])).map(String::from);
    if let Some(pa) = prof_auth.filter(|s| !s.is_empty()) {
        let under: Vec<String> = candidate_files.iter().filter_map(|f| blocks.get(f)).filter(|b| b.str_at(&["envelope", "governance", "authority"]) == Some(pa.as_str())).map(|b| show(b.at(&["envelope", "identity"]))).collect();
        if !under.is_empty() {
            if let Some(pf) = policy_files.iter().find(|f| id_of(f).as_deref() == Some(profile)) {
                add(result, pf, "profile_authority_governs_its_own_subjects", "block.envelope.governance.authority", format!("{pa} also governs {}", under.join(", ")));
            }
        }
    }
    // The vocabulary and its registry agree (KV-3, GS-2).
    if let (Some(vf), Some(vb)) = (policy_files.iter().find(|f| id_of(f).as_deref() == Some(anchors.vocabulary.as_str())), closure.get(&anchors.vocabulary)) {
        for detail in vocabulary_findings(vb.get("declaration").unwrap_or(&Value::Map(Map::default())), closure) {
            add(result, vf, "vocabulary_and_registry_disagree", "declaration.registry", detail);
        }
    }
    // Both ends of a governing relation agree (GS-2).
    let mut file_of_id: HashMap<String, PathBuf> = HashMap::new();
    for f in policy_files {
        if let Some(i) = id_of(f) {
            file_of_id.insert(i, f.clone());
        }
    }
    let disagree = |result: &mut Findings, a: &str, b: &str, detail: String| {
        for id in [a, b] {
            if let Some(f) = file_of_id.get(id) {
                add(result, f, "governing_relation_ends_disagree", "declaration", detail.clone());
            }
        }
    };
    let by_kind = |k: &str| -> Vec<(String, Value)> { closure.iter().filter(|(_, b)| kind_of(b) == k).map(|(i, b)| (i.clone(), b.clone())).collect() };
    for (c, cb) in by_kind("platform_constitution") {
        for i in cb.at(&["declaration", "invariants"]).map(|x| x.strs()).unwrap_or_default() {
            let named = closure.get(i).and_then(|b| b.at(&["declaration", "constitution"]));
            if closure.contains(i) && show(named) != c {
                disagree(result, &c, i, format!("{c} lists {i}, which names {}", show(named)));
            }
        }
    }
    for (i, ib) in by_kind("platform_invariant") {
        let c = show(ib.at(&["declaration", "constitution"]));
        if let Some(cb) = closure.get(&c) {
            if !cb.at(&["declaration", "invariants"]).map(|x| x.strs()).unwrap_or_default().contains(&i.as_str()) {
                disagree(result, &c, &i, format!("{i} names {c}, which does not list it"));
            }
        }
    }
    for (e, eb) in by_kind("environment_profile") {
        let served = show(eb.at(&["declaration", "serves"]));
        if let Some(sb) = closure.get(&served) {
            let back = sb.at(&["declaration", "refers_to", "environment_profile"]);
            if show(back) != e {
                disagree(result, &e, &served, format!("{e} serves {served}, which refers to {}", show(back)));
            }
        }
    }
    for (pr, pb) in by_kind("platform_profile") {
        let env = show(pb.at(&["declaration", "refers_to", "environment_profile"]));
        if let Some(eb) = closure.get(&env) {
            let serves = show(eb.at(&["declaration", "serves"]));
            if serves != pr {
                disagree(result, &pr, &env, format!("{pr} refers to {env}, which serves {serves}"));
            }
        }
    }
    if let Some(vb) = closure.get(&anchors.vocabulary) {
        let reg: HashMap<String, String> = vb.at(&["declaration", "registry"]).map(Value::list).unwrap_or(&[]).iter().map(|e| (show(e.get("kind")), show(e.get("contract")))).collect();
        let assertion: HashMap<String, String> = vb.at(&["declaration", "vocabulary"]).map(Value::list).unwrap_or(&[]).iter().map(|e| (show(e.get("kind")), show(e.get("governance_assertion")))).collect();
        for (k, kb) in by_kind("kind_contract") {
            let kind = show(kb.at(&["declaration", "contract_for"]));
            if reg.get(&kind) != Some(&k) {
                disagree(result, &k, &anchors.vocabulary, format!("{k} is for {kind}, but the registry names {}", show_opt(reg.get(&kind))));
            }
            let ga = show(kb.at(&["declaration", "governance_assertion"]));
            if assertion.get(&kind) != Some(&ga) {
                disagree(result, &k, &anchors.vocabulary, format!("{k} says {ga} for {kind}, the vocabulary says {}", show_opt(assertion.get(&kind))));
            }
        }
    }
    // The record field classification meets the evidence floor a constitution defines (EV-1, EV-5).
    let floors: Vec<Value> = closure.iter().filter(|(_, b)| kind_of(b) == "platform_constitution")
        .filter_map(|(_, b)| b.at(&["declaration", "defines", "determination_record"]).cloned()).collect();
    if let Some(floor) = floors.first() {
        for (_, f) in admitted_files("record_field_classification") {
            let mut want: Vec<(String, (String, bool))> = Vec::new();
            for cls in ["determinative", "observational"] {
                for (nm, d) in &floor.at(&["fields", cls, "fields"]).map(|x| x.map().clone()).unwrap_or_default().0 {
                    let req = crate::fields::truthy(d.get("required"));
                    match want.iter_mut().find(|(n, _)| n == nm) {
                        Some(slot) => slot.1 = (cls.into(), req),
                        None => want.push((nm.clone(), (cls.into(), req))),
                    }
                }
            }
            let mut have: Vec<(String, (String, Value))> = Vec::new();
            for e in blocks[&f].at(&["declaration", "fields"]).map(Value::list).unwrap_or(&[]) {
                let nm = show(e.get("field"));
                let v = (show(e.get("class")), e.get("in").cloned().unwrap_or(Value::Str("None".into())));
                match have.iter_mut().find(|(n, _)| *n == nm) {
                    Some(slot) => slot.1 = v,
                    None => have.push((nm, v)),
                }
            }
            let mut misses = Vec::new();
            for (nm, (cls, required)) in &want {
                match have.iter().find(|(n, _)| n == nm) {
                    None => misses.push(format!("{nm} left out")),
                    Some((_, (hc, _))) if cls == "determinative" && hc != "determinative" => misses.push(format!("{nm} must stay determinative")),
                    Some((_, (_, hin))) if *required && *hin != Value::Str("every_record".into()) => misses.push(format!("{nm} belongs in every record")),
                    _ => {}
                }
            }
            misses.extend(have.iter().filter(|(n, _)| !want.iter().any(|(w, _)| w == n)).map(|(n, _)| format!("{n} is not in the record")));
            if !misses.is_empty() {
                add(result, &f, "classification_misses_the_evidence_floor", "declaration.fields", misses.join("; "));
            }
        }
    }
    // Every obligation an admitted constitution lists needs an admitted invariant that cites it (EN-1).
    let cited: HashSet<String> = closure.iter().filter(|(_, b)| kind_of(b) == "platform_invariant")
        .flat_map(|(_, b)| b.at(&["declaration", "requirement"]).map(|r| r.strs()).unwrap_or_default().into_iter().map(String::from).collect::<Vec<_>>()).collect();
    for (_, f) in admitted_files("platform_constitution") {
        let uncited: Vec<&str> = blocks[&f].at(&["declaration", "obligations"]).map(|o| o.strs()).unwrap_or_default().into_iter().filter(|o| !cited.contains(*o)).collect();
        if !uncited.is_empty() {
            add(result, &f, "obligation_without_assertion", "declaration.obligations", format!("no admitted invariant cites {}", uncited.join(", ")));
        }
    }
}

/// Judge the candidates against a closure that is already established.
#[allow(clippy::too_many_arguments)]
fn judge(prop: &Value, profile: &str, candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, early: &mut Findings, closure: &Index, anchors: &Anchors, by_cond: &HashMap<String, String>, closure_count: usize, mut gaps: Vec<String>, det: &mut Determination) -> (i32, Option<crate::seal::Admitted>) {
    let against = show(prop.get("baseline")) != "none";
    let (index, mut result) = match settle(candidate_files, blocks, early, closure, false, anchors, against) {
        Settled::Admitted(i, r) => (i, r),
        Settled::AnchorsMissing(_) => unreachable!("the closure holds both anchors"),
    };
    if against {
        baseline_checks(candidate_files, blocks, closure, &index, &mut result);
    }
    whole_rules(profile, closure, &index, candidate_files, blocks, &mut result);
    let refused = report("\nproposal (the candidates the closure judges)", candidate_files, &result, by_cond, &mut gaps, blocks, det);
    println!("\nclosure: {closure_count} admitted · proposal: {} candidates, {refused} refused", candidate_files.len());
    if !gaps.is_empty() {
        println!("conditions no admitted invariant names:");
        gaps.sort();
        for g in &gaps {
            println!("  {g}");
        }
    }
    if refused > 0 || !gaps.is_empty() {
        return (1, None);
    }
    let admitted = crate::seal::Admitted {
        all: index,
        profile: profile.to_string(),
        vocabulary: anchors.vocabulary.clone(),
        proposal: show(prop.get("proposal")),
        baseline: show(prop.get("baseline")),
        proposed_by: show(prop.get("proposed_by")),
    };
    (0, Some(admitted))
}

/// The rules that read the whole admitted set, beyond one artifact at a time.
fn whole_rules(profile: &str, closure: &Index, index: &Index, candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, result: &mut Findings) {
    // A read surface answers the four questions, one of them about a named artifact (IN-6, IN-11).
    let facilities = closure.get(profile).and_then(|b| b.at(&["declaration", "facilities"])).map(|x| x.strs()).unwrap_or_default();
    if facilities.contains(&"inspection_read_surface") {
        let reads: Vec<Value> = index.iter().filter(|(_, b)| kind_of(b) == "read_operation").filter_map(|(_, b)| b.get("declaration").cloned()).collect();
        let answered: Vec<String> = reads.iter().map(|r| show(r.get("answers"))).collect();
        let mut open: Vec<String> = ["what_it_contains", "what_governs_what", "what_it_determined", "what_it_is"].iter().filter(|q| !answered.iter().any(|a| a == *q)).map(|q| q.to_string()).collect();
        let named = reads.iter().any(|r| r.str_at(&["answers"]) == Some("what_it_contains") && r.get("inputs").map(Value::map).is_some_and(|m| m.0.iter().any(|(_, d)| d.str_at(&["holds"]) == Some("identity"))));
        if !named {
            open.push("what it contains, about one named artifact".into());
        }
        if !open.is_empty() {
            let ro: Vec<PathBuf> = candidate_files.iter().filter(|f| blocks.get(*f).is_some_and(|b| kind_of(b) == "read_operation")).cloned().collect();
            let targets: Vec<PathBuf> = if ro.is_empty() { candidate_files.to_vec() } else { ro };
            for f in &targets {
                add(result, f, "read_surface_leaves_a_question_unanswered", "declaration.answers", format!("no admitted read operation answers {}", open.join(", ")));
            }
        }
    }
    // A placement uses only the roles its governing environment profile allows (NP-6).
    for f in candidate_files {
        let Some(b) = blocks.get(f) else { continue };
        if !ident(Some(b)).is_some_and(|i| index.contains(i)) || kind_of(b) != "placement" {
            continue;
        }
        if let Some(Value::List(gov)) = b.at(&["envelope", "governance", "governed_by"]) {
            for g in gov.iter().map(|v| show(Some(v))) {
                if let Some(eb) = closure.get(&g).filter(|eb| kind_of(eb) == "environment_profile") {
                    let allowed = eb.at(&["declaration", "allows_roles"]).map(|x| x.strs()).unwrap_or_default();
                    let extra: Vec<&str> = b.at(&["declaration", "roles"]).map(|x| x.strs()).unwrap_or_default().into_iter().filter(|r| !allowed.contains(r)).collect();
                    if !extra.is_empty() {
                        add(result, f, "placement_role_outside_environment", "declaration.roles", format!("{g} does not allow {}", extra.join(", ")));
                    }
                }
            }
        }
    }
}

/// Run the composition rules again over a sealed snapshot's artifacts, with the snapshot's own policy
/// as the closure (the genesis discharge `composition_conformance_rules_pass`). Return each refusal.
pub fn composition_holds(claimed: &str, all: &Index) -> Vec<String> {
    let Some(anchors) = anchors_in(claimed, all) else {
        return vec![format!("{claimed} names no kind vocabulary, or the snapshot holds no single machine-block definition")];
    };
    let files: Vec<PathBuf> = all.order.iter().map(PathBuf::from).collect();
    let blocks: HashMap<PathBuf, Value> = all.iter().map(|(i, b)| (PathBuf::from(i), b.clone())).collect();
    let group: Vec<(PathBuf, Value)> = files.iter().map(|f| (f.clone(), blocks[f].clone())).collect();
    let known: HashSet<String> = all.order.iter().cloned().collect();
    let Some(mut result) = check_round(&group, all, &known, true, &anchors) else {
        return vec!["the vocabulary or the machine-block definition is missing".into()];
    };
    // The candidates are the artifacts outside the policy lanes, as at construction.
    let lane_of: HashMap<String, String> = all.get(&anchors.vocabulary).and_then(|v| v.at(&["declaration", "vocabulary"])).map(Value::list).unwrap_or(&[])
        .iter().map(|e| (show(e.get("kind")), show(e.get("lane")))).collect();
    let (policy, candidates): (Vec<PathBuf>, Vec<PathBuf>) = files.iter().cloned()
        .partition(|f| lane_of.get(kind_of(&blocks[f])).is_some_and(|l| POLICY_LANES.contains(&l.as_str())));
    closure_rules(claimed, &anchors, &policy, &candidates, &blocks, all, &mut result);
    whole_rules(claimed, all, all, &candidates, &blocks, &mut result);
    let by = invariants_by_condition(all);
    let mut out = Vec::new();
    for f in &files {
        for (c, p, d) in result.get(f).into_iter().flatten() {
            out.push(format!("{} · {} · {c} {p}: {d}", f.display(), by.get(c).map(String::as_str).unwrap_or("GAP: no admitted invariant")));
        }
    }
    out
}

/// The closure of a proposal against a baseline is the baseline itself: the governance in force
/// (`4d` §12.1). Construction accepts the baseline snapshot first, and refuses the proposal when the
/// baseline fails any check (SN-8, SN-9).
#[allow(clippy::too_many_arguments)]
fn against_baseline(prop: &Value, profile: &str, baseline: &str, snapshots: Option<&Path>, policy_files: &[PathBuf], candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, early: &mut Findings, gaps: Vec<String>, det: &mut Determination) -> (i32, Option<crate::seal::Admitted>) {
    let refuse = |det: &mut Determination, why: String| {
        println!("refused: {why}");
        det.closure_failed = true;
        (1, None)
    };
    let Some(dir) = snapshots else {
        return refuse(det, format!("the proposal names baseline {baseline}; give --snapshots <dir> so construction can read it"));
    };
    let snap = dir.join(baseline);
    if let Err(why) = crate::seal::accept(&snap) {
        return refuse(det, format!("baseline {baseline}: {why}"));
    }
    if !policy_files.is_empty() {
        return refuse(det, "a proposal against a baseline lists no policy: the baseline's admitted policy is the closure".into());
    }
    let (claimed, base) = match crate::seal::load(&snap) {
        Ok(x) => x,
        Err(why) => return refuse(det, format!("baseline {baseline}: {why}")),
    };
    if claimed != profile {
        return refuse(det, format!("the proposal claims {profile}, and its baseline claims {claimed}"));
    }
    let Some(anchors) = anchors_in(profile, &base) else {
        return refuse(det, format!("baseline {baseline} names no kind vocabulary or holds no single machine-block definition"));
    };
    (det.closure, det.rules) = closure_of(&base, &anchors);
    println!("closure (the baseline that judges the proposal)");
    println!("  {} artifacts in force, from snapshot {baseline}", base.len());
    let by_cond = invariants_by_condition(&base);
    judge(prop, profile, candidate_files, blocks, early, &base, &anchors, &by_cond, base.len(), gaps, det)
}

/// The closure a record names: each policy artifact in force, with its authority, and the
/// invariants among them. A superseded artifact is no longer in force.
fn closure_of(index: &Index, anchors: &Anchors) -> (Vec<(String, String)>, Vec<String>) {
    let lane_of: HashMap<String, String> = index.get(&anchors.vocabulary).and_then(|v| v.at(&["declaration", "vocabulary"])).map(Value::list).unwrap_or(&[])
        .iter().map(|e| (show(e.get("kind")), show(e.get("lane")))).collect();
    let superseded: HashSet<&str> = index.iter().filter_map(|(_, b)| b.str_at(&["envelope", "governance", "supersedes"])).collect();
    let in_force: Vec<(&String, &Value)> = index.iter()
        .filter(|(i, b)| !superseded.contains(i.as_str()) && lane_of.get(kind_of(b)).is_some_and(|l| POLICY_LANES.contains(&l.as_str())))
        .collect();
    let closure = in_force.iter().map(|(i, b)| ((*i).clone(), show(b.at(&["envelope", "governance", "authority"])))).collect();
    let rules = in_force.iter().filter(|(_, b)| kind_of(b) == "platform_invariant").map(|(i, _)| (*i).clone()).collect();
    (closure, rules)
}

/// Find the vocabulary and the machine-block definition among admitted artifacts.
fn anchors_in(profile: &str, index: &Index) -> Option<Anchors> {
    let vocabulary = index.get(profile)?.str_at(&["declaration", "refers_to", "kind_vocabulary"])?.to_string();
    let definers: Vec<&String> = index.iter()
        .filter(|(_, b)| b.at(&["declaration", "defines"]).and_then(Value::as_map).is_some_and(|m| m.contains("machine_block")))
        .map(|(i, _)| i).collect();
    (definers.len() == 1).then(|| Anchors { machine_block: definers[0].clone(), vocabulary })
}

/// The checks only a baseline makes possible: a new version changes something (KV-8), and nothing
/// names a superseded artifact (SU-5, SU-6).
fn baseline_checks(candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, base: &Index, index: &Index, result: &mut Findings) {
    let earlier: HashSet<String> = base.iter().filter_map(|(_, b)| b.str_at(&["envelope", "governance", "supersedes"]).map(String::from)).collect();
    let mut now: Vec<(String, String, PathBuf)> = Vec::new();
    for f in candidate_files {
        let Some(b) = blocks.get(f) else { continue };
        let Some(id) = ident(Some(b)).filter(|i| index.contains(i)) else { continue };
        let own = b.str_at(&["envelope", "governance", "supersedes"]);
        if let Some(p) = own {
            if let Some(pb) = base.get(p) {
                if pb.get("declaration") == b.get("declaration") {
                    add(result, f, "version_raised_without_semantic_change", "declaration", format!("{id} declares exactly what {p} declares, and a new version must change it"));
                }
            }
            now.push((p.to_string(), id.to_string(), f.clone()));
        }
        let mut named = Vec::new();
        identities_in(b, &mut named);
        for n in named.iter().filter(|n| earlier.contains(*n) && Some(n.as_str()) != own) {
            add(result, f, "reference_to_superseded_identity", "block", format!("names {n}, which the baseline already supersedes"));
        }
    }
    let replaced: HashSet<&str> = now.iter().map(|(p, _, _)| p.as_str()).collect();
    for (bid, b) in base.iter() {
        if replaced.contains(bid.as_str()) || earlier.contains(bid) {
            continue;
        }
        let mut named = Vec::new();
        identities_in(b, &mut named);
        for (p, succ, f) in &now {
            if named.contains(p) && b.str_at(&["envelope", "governance", "supersedes"]) != Some(p.as_str()) {
                add(result, f, "reference_to_superseded_identity", "block.envelope.governance.supersedes", format!("{bid} in the baseline still names {p}, which {succ} supersedes; propose its successor too"));
            }
        }
    }
}
