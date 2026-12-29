//! Construction's admission: read a proposal, establish its closure, then judge its candidates.
//! The rules live in the artifacts. This code finds each condition, and the constitution row whose
//! `refuses_when` names it is the rule that refuses. A row shows as `<constitution>#<requirement>`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

use crate::fields::{fits_mapping, is_identity, Finding, Index, Run};
use crate::conditions;
use crate::definitions;
use crate::record::Determination;
use crate::value::{repr, repr_str, show, Map, Value};
use crate::yaml;

const PROPOSAL_FIELDS: [&str; 6] = ["proposal", "name", "baseline", "proposed_by", "closure", "candidates"];
const CLOSURE_FIELDS: [&str; 2] = ["claimed_profile", "policy"];
const ENTRY_FIELDS: [&str; 3] = ["identity", "file", "sha256"];
const POLICY_LANES: [&str; 2] = ["platform_policy", "domain_policy"];

type Findings = HashMap<PathBuf, Vec<Finding>>;
/// Findings on artifacts the proposal builds on, which have no file in it, by identity.
type Beyond = BTreeMap<String, Vec<Finding>>;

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
    // a change against a baseline may also list the artifacts it removes (SU-8)
    let removes = prop.as_map().is_some_and(|m| m.keys().any(|k| k == "removes"));
    let want: Vec<&str> = PROPOSAL_FIELDS.iter().copied().chain(removes.then_some("removes")).collect();
    if !prop.as_map().is_some_and(|m| same_keys(m, &want)) {
        return Err(format!("a proposal holds exactly {}, and a change may add removes", PROPOSAL_FIELDS.join(", ")));
    }
    if removes && (prop.get("baseline").and_then(Value::as_str) == Some("none")
                   || !prop.get("removes").is_some_and(|r| matches!(r, Value::List(l) if !l.is_empty() && l.iter().all(|x| x.as_str().is_some())))) {
        return Err("removes lists one or more identities, and only a change against a baseline removes".into());
    }
    // The proposal names the release it builds, and each seal adds its part to that name (D42).
    let name = prop.get("name").and_then(Value::as_str).ok_or("a proposal names its release in name")?;
    pgc_ri2_snapshot_format::names::parse_release(name).map_err(|e| format!("name: {e}"))?;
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
        // a generated `.yaml` file is its machine block, under comment lines; a person's `.md` file
        // holds one fenced block among its prose
        let generated = rel.ends_with(".yaml");
        let found = if generated { vec![text.clone()] } else { yaml::blocks_in(&text) };
        if found.len() != 1 {
            e.push(f3("candidate_has_no_block_or_more_than_one", "file", format!("{} machine blocks", found.len())));
            continue;
        }
        let b = yaml::read(&found[0], generated).map_err(|err| format!("{rel} has an unreadable machine block: {err}"))?;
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
    /// The claimed profile, and every candidate block the proposal lists, for conditions.
    pub profile: String,
    pub proposed: Vec<Value>,
    /// The proposal's `proposed_by`, its principal (SM-13). None when construction judges a whole
    /// package again, where no single proposal is in front of it.
    pub proposer: Option<String>,
    /// Each artifact the proposal removes, with the kind its baseline gave it, so sealing can name the
    /// part a removal changes (D41).
    pub removed: Vec<(String, String)>,
    /// The rank of the last track being judged (`definitions::rank`). A rule that joins two tracks, and
    /// a count of relations, waits until the later track arrives.
    pub judged: usize,
    /// The baseline as its seal holds it, before the proposal's removals, so a release can be compared
    /// with the one before it (S14).
    pub before: Option<Index>,
}

/// A condition that cannot be evaluated stops construction: an error never passes a rule.
fn fault(e: String) -> ! {
    println!("fault: {e}");
    std::process::exit(1)
}

/// Apply the conditions the admitted constitutions define for `over`, and add each finding to every
/// file whose block carries the blamed identity. A finding on an artifact the proposal builds on has no
/// file here, and comes back by identity.
fn apply_conditions(over: &str, admitted: &Index, files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, a: &Anchors, result: &mut Findings) -> Beyond {
    let rules = conditions::conditions_in(admitted, over).unwrap_or_else(|e| fault(e));
    let ctx = conditions::context(admitted, &a.vocabulary, &a.profile, &a.proposed, a.proposer.as_deref(), a.judged);
    let subjects: Vec<&Value> = admitted.iter().map(|(_, b)| b).collect();
    let mut beyond = Beyond::new();
    for (who, finding) in conditions::apply(&rules, &subjects, &ctx).unwrap_or_else(|e| fault(e)) {
        attribute(who, finding, files, blocks, result, &mut beyond);
    }
    beyond
}

/// Add a finding to each file whose block carries the blamed identity, or keep it by that identity.
fn attribute(who: String, finding: Finding, files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, result: &mut Findings, beyond: &mut Beyond) {
    let of: Vec<&PathBuf> = files.iter().filter(|f| ident(blocks.get(*f)) == Some(who.as_str())).collect();
    for f in &of {
        result.entry(f.to_path_buf()).or_default().push(finding.clone());
    }
    if of.is_empty() {
        beyond.entry(who).or_default().push(finding);
    }
}

/// Each artifact that the wrong number of others reach, and each aggregate with the wrong number of
/// members (`relation_count_wrong`). The counts judge the composition as proposed, so a candidate
/// refused for a reason of its own still counts, and costs no other artifact a finding.
fn counted(admitted: &Index, files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, a: &Anchors, result: &mut Findings, beyond: &mut Beyond) {
    let Some(vocab) = admitted.get(&a.vocabulary).and_then(|v| v.get("declaration")) else { return };
    let loose = definitions::loose_members(vocab, admitted).into_iter().map(|d| (a.vocabulary.clone(), d));
    let mut whole = admitted.clone();
    for b in &a.proposed {
        if let Some(i) = ident(Some(b)).filter(|i| !admitted.contains(i)) {
            whole.insert(i.to_string(), b.clone());
        }
    }
    for (who, detail) in loose.chain(definitions::miscounts(&whole, vocab, a.judged)) {
        attribute(who, f3("relation_count_wrong", "envelope.identity", detail), files, blocks, result, beyond);
    }
}

/// Check every block against the admitted set. Return each file's refusals, or None when the
/// machine-block definition or the vocabulary is itself missing from the admitted set.
fn check_round(group: &[(PathBuf, Value)], admitted: &Index, candidates: &HashSet<String>, policy_allowed: bool, a: &Anchors) -> Option<Findings> {
    let vocab = admitted.get(&a.vocabulary)?.get("declaration")?.clone();
    let machine_block = admitted.get(&a.machine_block)?.at(&["declaration", "defines", "machine_block"])?.clone();
    let entry_of = definitions::entries(&vocab);
    let kinds: HashSet<String> = entry_of.keys().cloned().collect();
    let lane_of: HashMap<String, String> = entry_of.iter().map(|(k, e)| (k.clone(), definitions::lane(e))).collect();
    let registry = definitions::registry(&vocab);
    let language = definitions::language_of(&vocab, admitted);
    let trust = language.get("trust_decision").cloned().unwrap_or(Value::Map(Map::default()));
    let needs: HashMap<String, Vec<String>> = language.get("field_language").map(Value::list).unwrap_or(&[]).iter()
        .map(|e| (show(e.get("holds")), e.get("needs").map(Value::strs).unwrap_or_default().into_iter().map(String::from).collect())).collect();
    let named_by: HashMap<(String, String), String> = registry.iter().filter_map(|(k, i)| Some((k, admitted.get(i)?.at(&["declaration", "fragments"])?)))
        .flat_map(|(k, l)| l.list().iter().map(move |e| ((k.clone(), show(e.get("fragment"))), show(e.get("named_by"))))).collect();
    let carries_domain_behavior = a.proposed.iter().any(|c| lane_of.get(&show(c.at(&["envelope", "kind"]))).is_some_and(|l| l == "domain_behavior" || l == "domain_binding"));
    let mut run = Run { artifacts: admitted, candidates, kinds: &kinds, root: Value::Map(Map::default()), own: String::new(), needs, named_by };
    let mut refusals = Findings::new();
    let block_rules = conditions::conditions_in(admitted, "block").unwrap_or_else(|e| fault(e));
    let ctx = conditions::context(admitted, &a.vocabulary, &a.profile, &a.proposed, a.proposer.as_deref(), a.judged);
    for (f, b) in group {
        let mut rs: Vec<Finding> = Vec::new();
        let mut found: Vec<Finding> = Vec::new();
        fits_mapping(b, machine_block.get("fields").map(Value::map).unwrap_or(&Map::default()), "block", &run, &mut found);
        let kind_v = b.at(&["envelope", "kind"]);
        let kind = show(kind_v);
        // A proposal never carries the policy that judges it (NP-7, SN-7). Platform policy judges
        // every lane, so a change never carries it. Domain policy judges domain behavior, so a change
        // may carry it only when it carries no domain behavior or binding: a domain arrives policy first.
        let lane = lane_of.get(&kind).map(String::as_str);
        if !policy_allowed && lane == Some("platform_policy") {
            rs.push(f3("proposal_carries_policy_artifact", "block.envelope.kind", format!("{kind} belongs to the platform_policy lane, which judges the proposal")));
        }
        if !policy_allowed && lane == Some("domain_policy") && carries_domain_behavior {
            rs.push(f3("proposal_carries_policy_artifact", "block.envelope.kind", format!("{kind} belongs to the domain_policy lane, which judges the domain behavior this proposal also carries")));
        }
        // The conditions constitutions define for every block (the condition language).
        for (_, finding) in conditions::apply(&block_rules, &[b], &ctx).unwrap_or_else(|e| fault(e)) {
            rs.push(finding);
        }
        let definition_id = registry.get(&kind).cloned().unwrap_or_else(|| "unlisted".into());
        if let Some(entry) = entry_of.get(&kind) {
            if entry.get("level") == Some(&Value::Int(0)) {
                found.push(f3("kind", "block.envelope.kind", format!("a run produces a {kind}, and nobody authors one")));
            } else if !admitted.contains(&definition_id) {
                found.push(f3("kind", "block.envelope.kind", format!("{kind} has no admitted definition ({definition_id})")));
            } else if let Some(declared) = b.get("declaration") {
                let definition = admitted.get(&definition_id).and_then(|c| c.get("declaration")).cloned().unwrap_or(Value::Map(Map::default()));
                let trace: Vec<&str> = definition.get("trace_fields").map(|t| t.strs()).unwrap_or_default();
                let traced: Vec<String> = trace.iter().map(|t| format!("declaration.{t}")).collect();
                let mut sub = Vec::new();
                run.root = declared.clone();
                run.own = ident(Some(b)).unwrap_or("").split("::").next().unwrap_or("").to_string();
                let fields = definitions::shaped(definition.get("fields").map(Value::map).unwrap_or(&Map::default()), entry.str_at(&["road"]).unwrap_or(""), &trust);
                fits_mapping(declared, &fields, "declaration", &run, &mut sub);
                found.extend(sub.into_iter().filter(|x| !(x.0 == "unresolved" && traced.iter().any(|t| x.1.starts_with(t.as_str())))));
            }
        }
        for (k, path, detail) in found {
            rs.push((condition(&k, &path).into(), path, detail));
        }
        refusals.insert(f.clone(), rs);
    }
    Some(refusals)
}

pub enum Settled {
    Admitted(Index, Findings),
    AnchorsMissing(Vec<String>),
}

/// Check one group of files against an index that starts from `base`. Construction's index holds
/// admitted artifacts only, so refusing one artifact can refuse the artifacts that refer to it.
/// Check again until a round refuses nothing new. An artifact refused in one round stays refused, for
/// the reasons that round found: two artifacts that rule each other out keep both findings.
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
    // Against a baseline, a candidate that keeps a baseline identity with another canonical form is
    // an amendment: it replaces that artifact, and the new snapshot fixes its meaning (ID-5, SU-11,
    // proposed v2). An identity repeated unchanged, or declared twice, is a second arrival (ID-4).
    let amended: HashSet<String> = owners.iter()
        .filter(|(id, fs)| against_baseline && fs.len() == 1 && base.get(id).is_some_and(|b| Some(b) != blocks.get(&fs[0])))
        .map(|(id, _)| id.clone()).collect();
    for (id, fs) in &owners {
        if (fs.len() > 1 || base.contains(id)) && !amended.contains(id) {
            for f in fs {
                early.entry(f.clone()).or_default().push(f3("two_candidates_declare_one_identity", "block.envelope.identity", id.clone()));
            }
        }
    }
    let mut kept = base.clone();
    for id in &amended {
        kept.remove(id);
    }
    let base = &kept;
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
    let mut found = Findings::new();
    loop {
        let standing: Vec<(PathBuf, Value)> = group.iter().filter(|(f, _)| !found.contains_key(f)).cloned().collect();
        let Some(late) = check_round(&standing, &admitted, &known, policy_allowed, a) else {
            // Name the row behind each reason, from the constitutions admitted so far (EN-12).
            let by = rows_by_condition(&admitted);
            let named = |c: &str| by.get(c).cloned().unwrap_or_else(|| "GAP: no admitted row".into());
            let mut reasons = Vec::new();
            for anchor in [&a.machine_block, &a.vocabulary] {
                match file_of.iter().find(|(i, _)| i == anchor) {
                    Some((_, f)) => {
                        let mut why: Vec<&Finding> = early.get(f).into_iter().flatten().chain(found.get(f).into_iter().flatten()).collect();
                        why.sort();
                        for (c, p, d) in why {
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
                let mut why: Vec<&Finding> = early.get(f).into_iter().flatten().chain(firsts.into_iter().flatten()).collect();
                why.sort();
                for (c, p, d) in why {
                    reasons.push(format!("  {} · {} · {c} {p}: {d}", name(f), named(c)));
                }
            }
            return Settled::AnchorsMissing(reasons);
        };
        if first.is_none() {
            first = Some(late.clone());
        }
        found.extend(late.into_iter().filter(|(_, rs)| !rs.is_empty()));
        let mut still = base.clone();
        for (i, b) in admitted.iter() {
            if let Some((_, f)) = file_of.iter().find(|(x, _)| x == i) {
                if !found.contains_key(f) && early.get(f).is_none_or(Vec::is_empty) {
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
        all.extend(found.get(f).cloned().unwrap_or_default());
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
    // a genesis holds every track, so construction judges it whole
    Some(Anchors { machine_block: definers[0].clone(), vocabulary, profile: profile.to_string(), proposed: Vec::new(), proposer: None, removed: Vec::new(), judged: definitions::WHOLE, before: None })
}

/// Print the findings on artifacts the proposal builds on, by identity, and count those artifacts.
fn report_beyond(beyond: &Beyond, refused_by: &HashMap<String, String>, gaps: &mut Vec<String>, det: &mut Determination) -> usize {
    if !beyond.is_empty() {
        println!("\nthe composition, beyond the candidates");
    }
    for (who, found) in beyond {
        println!("  refused {who}");
        let mut found = found.clone();
        found.sort();
        for f in &found {
            tell(who, f, refused_by, gaps, det);
        }
    }
    beyond.len()
}

/// Print one finding under the rows that refuse it, and record it for each of them.
fn tell(who: &str, (c, p, d): &Finding, refused_by: &HashMap<String, String>, gaps: &mut Vec<String>, det: &mut Determination) {
    let inv = refused_by.get(c);
    if inv.is_none() && !gaps.contains(c) {
        gaps.push(c.clone());
    }
    for i in inv.map(|ids| rules_in_text(ids)).unwrap_or_default() {
        det.violations.push((i, crate::record::violation(who, c, p)));
    }
    println!("            {} · {c}", inv.cloned().unwrap_or_else(|| "GAP: no admitted row".into()));
    println!("              {p}: {d}");
}

fn report(title: &str, files: &[PathBuf], refusals: &Findings, refused_by: &HashMap<String, String>, gaps: &mut Vec<String>, blocks: &HashMap<PathBuf, Value>, det: &mut Determination) -> usize {
    println!("{title}");
    let mut refused = 0;
    for f in files {
        let mut rs = refusals.get(f).cloned().unwrap_or_default();
        rs.sort();
        println!("{}{}", if rs.is_empty() { "  ok      " } else { "  refused " }, name(f));
        refused += usize::from(!rs.is_empty());
        let who = ident(blocks.get(f)).map(String::from).unwrap_or_else(|| name(f));
        for r in &rs {
            tell(&who, r, refused_by, gaps, det);
        }
    }
    refused
}

const CONSTITUTIONS: [&str; 2] = ["platform_constitution", "domain_constitution"];

/// Each row of each constitution among `artifacts`, as `<constitution>#<requirement>`, with the row.
fn rows_of<'a>(artifacts: impl Iterator<Item = (&'a String, &'a Value)>) -> Vec<(String, &'a Value)> {
    let mut out = Vec::new();
    for (i, b) in artifacts.filter(|(_, b)| CONSTITUTIONS.contains(&kind_of(b))) {
        for row in b.at(&["declaration", "enforcement"]).map(Value::list).unwrap_or(&[]) {
            if let Some(r) = row.str_at(&["requirement"]) {
                out.push((format!("{i}#{r}"), row));
            }
        }
    }
    out
}

/// Each condition, with every constitution row that names it, sorted and joined by ", ". Several
/// rows may name one condition, and a refusal under it violates each of them. A row shows its title
/// beside it.
fn rows_by_condition(index: &Index) -> HashMap<String, String> {
    let mut by: HashMap<String, Vec<String>> = HashMap::new();
    for (at, row) in rows_of(index.iter()) {
        if let Some(c) = row.str_at(&["refuses_when"]) {
            let shown = match row.str_at(&["title"]) {
                Some(t) => format!("{at} ({t})"),
                None => at,
            };
            by.entry(c.to_string()).or_default().push(shown);
        }
    }
    by.into_iter().map(|(c, mut ids)| {
        ids.sort();
        (c, ids.join(", "))
    }).collect()
}

/// Whether a token names a row: a constitution's identity, `#`, and a requirement.
fn is_rule(t: &str) -> bool {
    t.split_once('#').is_some_and(|(i, r)| is_identity(i) && !r.is_empty())
}

/// The rows in a shown list, leaving out their titles. A record names rows only.
fn rules_in_text(shown: &str) -> Vec<String> {
    shown.split([' ', ',', '(', ')']).filter(|t| is_rule(t)).map(String::from).collect()
}

fn add(result: &mut Findings, f: &Path, c: &str, p: &str, d: String) {
    result.entry(f.to_path_buf()).or_default().push(f3(c, p, d));
}

pub fn run(proposal: &Path, snapshots: Option<&Path>, det: &mut Determination) -> (i32, Option<crate::seal::Admitted>) {
    let prop = match read_proposal(proposal) {
        Ok(p) => p,
        Err(e) => {
            println!("refused: {} is malformed: {e}", name(proposal));
            det.lacks("a_well_formed_proposal", e.to_string());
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
            det.lacks("each_listed_file", e.to_string());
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
    let Some(mut anchors) = find_anchors(&profile, &policy_files, &blocks, &mut early) else {
        det.lacks("kind_vocabulary_and_machine_block", "the claimed profile names no kind vocabulary, or the closure defines the machine block other than once");
        return (1, None);
    };
    anchors.proposed = candidate_files.iter().filter_map(|f| blocks.get(f).cloned()).collect();
    anchors.proposer = Some(show(prop.get("proposed_by")));

    // The closure judges the proposal, so construction establishes it first (SM-4). If any part of
    // the closure is refused, construction refuses the whole proposal and judges no candidate.
    let (closure, mut result) = match settle(&policy_files, &blocks, &mut early, &Index::default(), true, &anchors, false) {
        Settled::Admitted(c, r) => (c, r),
        Settled::AnchorsMissing(reasons) => {
            println!("closure failure: the machine-block definition and the vocabulary must be admitted.");
            println!("{}", reasons.iter().map(|r| format!("  {r}")).collect::<Vec<_>>().join("\n"));
            for r in &reasons {
                let parts: Vec<&str> = r.split(" · ").collect();
                if parts.len() > 2 && !rules_in_text(parts[1]).is_empty() {
                    let mut cp = parts[2].split_whitespace();
                    let (c, p) = (cp.next().unwrap_or(""), cp.next().unwrap_or("").trim_end_matches(':'));
                    for i in rules_in_text(parts[1]) {
                        det.violations.push((i, crate::record::violation(parts[0].trim(), c, p)));
                    }
                }
            }
            det.lacks("kind_vocabulary_and_machine_block", reasons.join("; "));
            return (1, None);
        }
    };
    closure_rules(&anchors, &policy_files, &blocks, &closure, &mut result);
    let by_cond = rows_by_condition(&closure);
    (det.closure, det.rules) = closure_of(&closure, &anchors);
    let refused_policy = report("closure (the policy that judges the proposal)", &policy_files, &result, &by_cond, &mut gaps, &blocks, det);
    let profile_ok = closure.get(&profile).is_some_and(|b| kind_of(b) == "platform_profile");
    if refused_policy > 0 || !profile_ok {
        let why = if refused_policy > 0 { format!("{refused_policy} closure artifacts refused") } else { format!("{profile} is not an admitted platform profile in the closure") };
        println!("\nclosure failure: {why}.");
        det.lacks(if refused_policy > 0 { "an_admitted_closure" } else { &profile }, why);
        println!("Construction refuses the whole proposal and judges no candidate (SM-4).");
        return (1, None);
    }

    judge(&prop, &profile, &candidate_files, &blocks, &mut early, &closure, &anchors, &by_cond, policy_files.len(), gaps, det)
}

/// The rules that read the whole policy closure: projections, authorities, the vocabulary, both
/// ends of each governing relation, the evidence floor and obligation coverage.
fn closure_rules(anchors: &Anchors, policy_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, closure: &Index, result: &mut Findings) {
    apply_conditions("closure", closure, policy_files, blocks, anchors, result);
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
        kept_records(candidate_files, blocks, anchors.before.as_ref().unwrap_or(closure), &mut result);
    }
    let beyond = whole_rules(anchors, &index, candidate_files, blocks, &mut result);
    let mut refused = report("\nproposal (the candidates the closure judges)", candidate_files, &result, by_cond, &mut gaps, blocks, det);
    refused += report_beyond(&beyond, by_cond, &mut gaps, det);
    // A proposal that amends the baseline changes the package. Construction judges the whole
    // resulting package again, under the policy it now holds, and refuses the proposal when any
    // artifact no longer holds.
    let removed: Vec<String> = prop.get("removes").map(Value::list).unwrap_or(&[]).iter().filter_map(Value::as_str).map(String::from).collect();
    let amends = candidate_files.iter().filter_map(|f| ident(blocks.get(f))).filter(|i| closure.contains(i)).count() + removed.len();
    if against && refused == 0 && amends > 0 {
        let broken = composition_holds(profile, &index, anchors.judged);
        println!("\nthe whole package, judged again after {amends} amendment(s)");
        if broken.is_empty() {
            println!("  ok      {} artifacts", index.len());
        }
        for b in &broken {
            println!("  refused {b}");
        }
        if !broken.is_empty() {
            det.lacks("a_package_that_holds", broken.join("; "));
            refused += broken.len();
        }
    }
    println!("\nclosure: {closure_count} admitted · proposal: {} candidates, {refused} refused", candidate_files.len());
    if !gaps.is_empty() {
        println!("conditions no admitted row names:");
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
        name: show(prop.get("name")),
        baseline: show(prop.get("baseline")),
        baseline_name: "none".to_string(),
        proposed_by: show(prop.get("proposed_by")),
        // Each artifact this proposal changes, by identity and kind: every candidate, every removal,
        // and at genesis the closure too. Sealing names the parts they belong to (D41).
        changed: {
            let mut c: Vec<(String, String)> = candidate_files.iter().filter_map(|f| blocks.get(f))
                .filter_map(|b| Some((ident(Some(b))?.to_string(), show(b.at(&["envelope", "kind"])))))
                .chain(anchors.removed.iter().cloned())
                .collect();
            if !against {
                c.extend(closure.iter().map(|(i, b)| (i.clone(), show(b.at(&["envelope", "kind"])))));
            }
            c.sort();
            c.dedup();
            c
        },
        systems: if against {
            let mut s = systems_held(candidate_files, blocks, closure);
            s.extend(removed.iter().filter_map(|r| r.split_once("::").map(|(ns, _)| ns.to_string())));
            s.sort();
            s.dedup();
            s
        } else { Vec::new() },
    };
    (0, Some(admitted))
}

/// Each namespace among the candidates that the baseline already holds, sorted.
fn systems_held(candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, closure: &Index) -> Vec<String> {
    let held: HashSet<&str> = closure.order.iter().filter_map(|i| i.split_once("::").map(|(ns, _)| ns)).collect();
    let mut out: Vec<String> = candidate_files.iter().filter_map(|f| ident(blocks.get(f)))
        .filter_map(|i| i.split_once("::").map(|(ns, _)| ns.to_string())).filter(|ns| held.contains(ns.as_str())).collect();
    out.sort();
    out.dedup();
    out
}

/// The rules that read the whole admitted set, beyond one artifact at a time, and the counts of its
/// relations. The findings on artifacts the proposal builds on come back by identity.
fn whole_rules(anchors: &Anchors, index: &Index, candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, result: &mut Findings) -> Beyond {
    let mut beyond = apply_conditions("candidates", index, candidate_files, blocks, anchors, result);
    counted(index, candidate_files, blocks, anchors, result, &mut beyond);
    beyond
}

/// Run the composition rules again over a sealed snapshot's artifacts, with the snapshot's own policy
/// as the closure (the genesis discharge `composition_conformance_rules_pass`). `named` is the rank of
/// the part the snapshot's name gives. Return each refusal.
pub fn composition_holds(claimed: &str, all: &Index, named: usize) -> Vec<String> {
    let Some(mut anchors) = anchors_in(claimed, all) else {
        return vec![format!("{claimed} names no kind vocabulary, or the snapshot holds no single machine-block definition")];
    };
    anchors.judged = last_track(all, &anchors.vocabulary, named);
    let files: Vec<PathBuf> = all.order.iter().map(PathBuf::from).collect();
    let blocks: HashMap<PathBuf, Value> = all.iter().map(|(i, b)| (PathBuf::from(i), b.clone())).collect();
    let group: Vec<(PathBuf, Value)> = files.iter().map(|f| (f.clone(), blocks[f].clone())).collect();
    let known: HashSet<String> = all.order.iter().cloned().collect();
    let Some(mut result) = check_round(&group, all, &known, true, &anchors) else {
        return vec!["the vocabulary or the machine-block definition is missing".into()];
    };
    // The candidates are the artifacts outside the policy lanes, as at construction.
    let lane_of = lanes_in(all, &anchors.vocabulary);
    let (policy, candidates): (Vec<PathBuf>, Vec<PathBuf>) = files.iter().cloned()
        .partition(|f| lane_of.get(kind_of(&blocks[f])).is_some_and(|l| POLICY_LANES.contains(&l.as_str())));
    anchors.proposed = candidates.iter().map(|f| blocks[f].clone()).collect();
    closure_rules(&anchors, &policy, &blocks, all, &mut result);
    // every artifact is in front of the rules here, so each finding keeps its identity
    let beyond = whole_rules(&anchors, all, &candidates, &blocks, &mut result);
    let by = rows_by_condition(all);
    let mut out = Vec::new();
    let mut say = |who: &str, (c, p, d): &Finding| out.push(format!("{who} · {} · {c} {p}: {d}", by.get(c).map(String::as_str).unwrap_or("GAP: no admitted row")));
    for f in &files {
        result.get(f).into_iter().flatten().for_each(|r| say(&f.display().to_string(), r));
    }
    for (who, found) in &beyond {
        found.iter().for_each(|r| say(who, r));
    }
    out
}

/// Each kind's road and track in one word, from the vocabulary among admitted artifacts.
fn lanes_in(all: &Index, vocabulary: &str) -> HashMap<String, String> {
    all.get(vocabulary).and_then(|v| v.get("declaration")).map(definitions::entries).unwrap_or_default().iter().map(|(k, e)| (k.clone(), definitions::lane(e))).collect()
}

/// The rank of a kind's track, for the kinds people author. A federation's kinds join sealed releases,
/// so they are judged whole.
fn rank_of(entries: &std::collections::BTreeMap<String, Value>, kind: &str) -> Option<usize> {
    let e = entries.get(kind).filter(|e| e.get("track").is_some())?;
    Some(if e.str_at(&["road"]) == Some("federation") { definitions::WHOLE } else { definitions::rank(Some(e)).min(definitions::WHOLE) })
}

/// The rank of the last track that the systems of a composition hold, and at least `named`, the rank of
/// the part its seal is named by. A later release seals its policy alone first, and takes the earlier
/// release's behavior out, so its policy is judged before its behavior arrives. The platform counts
/// only while no other system stands on it.
fn last_track(all: &Index, vocabulary: &str, named: usize) -> usize {
    let entries = all.get(vocabulary).and_then(|v| v.get("declaration")).map(definitions::entries).unwrap_or_default();
    let held = |platform: bool| all.iter().filter(|(i, _)| i.starts_with("platform::") == platform).filter_map(|(_, b)| rank_of(&entries, kind_of(b))).max();
    held(false).or_else(|| held(true)).unwrap_or(definitions::WHOLE).max(named)
}

/// The closure of a proposal against a baseline is the baseline itself: the governance in force
/// (`4d` §12.1). Construction accepts the baseline snapshot first, and refuses the proposal when the
/// baseline fails any check (SN-8, SN-9).
#[allow(clippy::too_many_arguments)]
fn against_baseline(prop: &Value, profile: &str, baseline: &str, snapshots: Option<&Path>, policy_files: &[PathBuf], candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, early: &mut Findings, gaps: Vec<String>, det: &mut Determination) -> (i32, Option<crate::seal::Admitted>) {
    let refuse = |det: &mut Determination, why: String| {
        println!("refused: {why}");
        // the record names no folder of this machine, so the same decision leaves the same record
        let basis = snapshots.map_or(why.clone(), |d| why.replace(&d.display().to_string(), "the store"));
        det.lacks(baseline, basis);
        (1, None)
    };
    let Some(dir) = snapshots else {
        return refuse(det, format!("the proposal names baseline {baseline}; give --snapshots <dir> so construction can read it"));
    };
    let snap = match pgc_ri2_snapshot_format::names::locate(dir, baseline) {
        Ok(s) => s,
        Err(why) => return refuse(det, format!("baseline {baseline}: {why}")),
    };
    if let Err(why) = crate::seal::accept(&snap) {
        return refuse(det, format!("baseline {baseline}: {why}"));
    }
    if !policy_files.is_empty() {
        return refuse(det, "a proposal against a baseline lists no policy: the baseline's admitted policy is the closure".into());
    }
    let (claimed, mut base) = match crate::seal::load(&snap) {
        Ok(x) => x,
        Err(why) => return refuse(det, format!("baseline {baseline}: {why}")),
    };
    if claimed != profile {
        return refuse(det, format!("the proposal claims {profile}, and its baseline claims {claimed}"));
    }
    let before = base.clone();
    // a removal names an artifact of the baseline outside the platform, and no candidate keeps it
    let proposed: HashSet<&str> = candidate_files.iter().filter_map(|f| ident(blocks.get(f))).collect();
    let mut removed_kinds: Vec<(String, String)> = Vec::new();
    for r in prop.get("removes").map(Value::list).unwrap_or(&[]).iter().filter_map(Value::as_str) {
        if !base.contains(r) {
            return refuse(det, format!("the proposal removes {r}, which baseline {baseline} does not hold"));
        }
        if r.starts_with("platform::") || proposed.contains(r) {
            return refuse(det, format!("the proposal removes {r}, which a change may not remove: a platform artifact, or one it also proposes"));
        }
        removed_kinds.push((r.to_string(), show(base.get(r).and_then(|b| b.at(&["envelope", "kind"])))));
        base.remove(r);
        println!("removes {r}");
    }
    let Some(mut anchors) = anchors_in(profile, &base) else {
        return refuse(det, format!("baseline {baseline} names no kind vocabulary or holds no single machine-block definition"));
    };
    anchors.proposed = candidate_files.iter().filter_map(|f| blocks.get(f).cloned()).collect();
    anchors.proposer = Some(show(prop.get("proposed_by")));
    let mut after = base.clone();
    for b in &anchors.proposed {
        if let Some(i) = ident(Some(b)) {
            after.insert(i.to_string(), b.clone());
        }
    }
    // the seal takes its name from the first part the change touches (D42)
    let entries = base.get(&anchors.vocabulary).and_then(|v| v.get("declaration")).map(definitions::entries).unwrap_or_default();
    let named = anchors.proposed.iter().map(kind_of).chain(removed_kinds.iter().map(|(_, k)| k.as_str())).filter_map(|k| rank_of(&entries, k)).min();
    anchors.judged = last_track(&after, &anchors.vocabulary, named.unwrap_or(definitions::WHOLE));
    anchors.removed = removed_kinds;
    anchors.before = Some(before);
    (det.closure, det.rules) = closure_of(&base, &anchors);
    println!("closure (the baseline that judges the proposal)");
    println!("  {} artifacts in force, from snapshot {baseline}", base.len());
    let by_cond = rows_by_condition(&base);
    let baseline_name = pgc_ri2_snapshot_format::names::placed(&snap).map(|p| p.1).unwrap_or_default();
    let (code, admitted) = judge(prop, profile, candidate_files, blocks, early, &base, &anchors, &by_cond, base.len(), gaps, det);
    if code == 0 {
        let federation: Vec<&Value> = candidate_files.iter().filter_map(|f| blocks.get(f))
            .filter(|b| matches!(kind_of(b), "manifest" | "federation_profile" | "federation_constitution")).collect();
        let mut broken = federation_members(prop, candidate_files, blocks, dir);
        if broken.is_empty() {
            broken.extend(federation_duties(candidate_files, blocks, &base, dir));
        }
        if let (Some(first), Some(why)) = (federation.first(), federation_version(prop, dir)) {
            broken.push((show(first.at(&["envelope", "identity"])), why));
        }
        if !broken.is_empty() {
            println!("\nthe federation's members, looked up in the store");
            for (manifest, why) in &broken {
                let why = if ["F1:", "F3:", "F4:", "F5:", "F6:", "F7:", "F8:", "F9:", "W3:"].iter().any(|l| why.starts_with(l)) { why.clone() } else { format!("F1: {why}") };
                println!("  refused {manifest} · {why}");
                // each law has its rule, and the rows that name the rule refuse
                let (condition, at) = match &why[..2] {
                    "F3" | "F4" => ("permitted_crossing", "declaration.subscriptions"),
                    "F5" => ("pinned_members", "envelope.identity"),
                    "F6" => ("accepted_membership", "declaration.members"),
                    "F7" | "F8" | "W3" => ("permitted_crossing", "declaration.requests"),
                    "F9" => ("duty_discharged", "declaration.duties"),
                    _ => ("pinned_members", "declaration.members"),
                };
                let rows = by_cond.get(condition).cloned().unwrap_or_else(|| "GAP: no admitted row".into());
                println!("            {rows} · {condition}");
                for row in rules_in_text(&rows) {
                    det.violations.push((row, crate::record::violation(manifest, condition, at)));
                }
            }
            return (1, None);
        }
        for b in candidate_files.iter().filter_map(|f| blocks.get(f)).filter(|b| kind_of(b) == "manifest") {
            let authorities = federation_authorities(b, dir);
            let what = if authorities.len() > 1 { "a federation" } else { "a composition" };
            println!("\n{} composes its members under {} authorities, so it is {what}: {}", show(b.at(&["envelope", "identity"])), authorities.len(),
                     authorities.into_iter().collect::<Vec<_>>().join(", "));
        }
    }
    (code, admitted.map(|a| crate::seal::Admitted { baseline_name, ..a }))
}

/// F5: each manifest version replaces the one before it. Version 0 seals on the genesis of the
/// platform release it names. Version `n` seals on the store's version `n-1` of the same federation,
/// so the seal's baseline names the version it replaces.
fn federation_version(prop: &Value, store: &Path) -> Option<String> {
    let (own, baseline) = (show(prop.get("name")), show(prop.get("baseline")));
    let (r, p) = match pgc_ri2_snapshot_format::names::parse_release(&own) {
        Ok((r, Some(p))) => (r, p),
        Ok(_) => return Some(format!("F5: the manifest version {own} names no platform release")),
        Err(e) => return Some(format!("F5: {e}")),
    };
    let (wanted, what) = if r.number == 0 {
        (format!("{}.{}:binding", p.system, p.number), "the genesis".to_string())
    } else {
        (format!("{}.{}@{}.{}:manifest", r.system, r.number - 1, p.system, p.number), format!("version {}", r.number - 1))
    };
    let index = pgc_ri2_snapshot_format::names::read_index(store).unwrap_or_default();
    match index.get(&wanted) {
        None => Some(format!("F5: {own} replaces {what}, and the store holds no seal named {wanted}")),
        Some(id) if *id != baseline => Some(format!("F5: {own} seals on {what}, {wanted} {id}, and its baseline is {baseline}")),
        Some(_) => None,
    }
}

/// The authority each member's sealed profile answers to: the authority it is a concern of, or its
/// own domain authority. One authority makes a composition; two or more, a federation.
fn federation_authorities(manifest: &Value, store: &Path) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    for m in manifest.at(&["declaration", "members"]).map(Value::list).unwrap_or(&[]) {
        let (domain, seal) = (show(m.get("domain")), show(m.get("seal")));
        let Ok((_, index)) = pgc_ri2_snapshot_format::names::locate(store, &seal).map_err(|e| e.to_string()).and_then(|d| crate::seal::load(&d)) else { continue };
        let claim = index.get(&format!("{domain}::DPNP_{}", domain.to_uppercase())).and_then(|p| p.at(&["declaration", "authority_claim"]));
        match claim.and_then(|c| c.get("concern_of")) {
            Some(of) => out.insert(show(Some(of))),
            None => out.insert(format!("{domain}::DPAU_{}", domain.to_uppercase())),
        };
    }
    out
}

/// F1: each member of each manifest the proposal carries is a sealed domain release. The
/// store holds its seal under the member's release name, as the release's binding seal, or as its
/// behavior seal when the release holds no binding seal (D104). The seal passes acceptance, and its
/// release stands on the platform release the manifest seals against. Each refusal names the
/// manifest and the member.
fn federation_members(prop: &Value, candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, store: &Path) -> Vec<(String, String)> {
    let mut broken = Vec::new();
    let own = show(prop.get("name"));
    let platform = own.split_once('@').map(|(_, p)| p.to_string()).unwrap_or_default();
    let index = pgc_ri2_snapshot_format::names::read_index(store).unwrap_or_default();
    for b in candidate_files.iter().filter_map(|f| blocks.get(f)).filter(|b| kind_of(b) == "manifest") {
        let manifest = show(b.at(&["envelope", "identity"]));
        for m in b.at(&["declaration", "members"]).map(Value::list).unwrap_or(&[]) {
            let (domain, release, seal) = (show(m.get("domain")), show(m.get("release")), show(m.get("seal")));
            let why = match pgc_ri2_snapshot_format::names::parse_release(&release) {
                Err(e) => Some(e),
                Ok((r, _)) if r.system != domain => Some(format!("member {domain} names release {release}, which is another domain's")),
                Ok((_, p)) if p.as_ref().map(|p| format!("{}.{}", p.system, p.number)) != Some(platform.clone()) => {
                    Some(format!("member {domain} stands on another platform than {platform}: {release}"))
                }
                Ok(_) => match ["binding", "behavior"].iter().find_map(|part| index.get(&format!("{release}:{part}")).map(|id| (part, id))) {
                    None => Some(format!("member {domain}: the store holds no seal named {release}:binding or {release}:behavior")),
                    Some((part, id)) if *id != seal => Some(format!("member {domain}: the store names {id} {release}:{part}, not {seal}")),
                    Some(_) => match pgc_ri2_snapshot_format::names::locate(store, &seal).map_err(|e| e.to_string()).and_then(|d| crate::seal::accept(&d).map(|_| ())) {
                        Err(e) => Some(format!("member {domain}: its seal {seal} fails acceptance: {e}")),
                        Ok(()) => None,
                    },
                },
            };
            if let Some(why) = why {
                broken.push((manifest.clone(), why));
            }
        }
        if broken.is_empty() {
            broken.extend(federation_subscriptions(b, store).into_iter().map(|w| (manifest.clone(), w)));
        }
    }
    broken
}

/// F3, F4, F6, F7 and F8: each subscription joins an event its publisher's seal publishes to an event
/// path in its subscriber's seal that takes only what the event carries; each path that takes another
/// member's event is listed as a subscription; each member's sealed profile accepts the federation;
/// each permitted request joins a caller whose workflow requests or asks the contract to a provider
/// that holds the contract and a service path for it, a step that asks routes each reply, and a sign-in
/// proves no more than its provider does; and each request or ask of each member is permitted. Each
/// finding starts with its law.
fn federation_subscriptions(manifest: &Value, store: &Path) -> Vec<String> {
    let mut found = Vec::new();
    let mut members: HashMap<String, crate::fields::Index> = HashMap::new();
    for m in manifest.at(&["declaration", "members"]).map(Value::list).unwrap_or(&[]) {
        let (domain, seal) = (show(m.get("domain")), show(m.get("seal")));
        match pgc_ri2_snapshot_format::names::locate(store, &seal).map_err(|e| e.to_string()).and_then(|d| crate::seal::load(&d)) {
            Ok((_, index)) => {
                members.insert(domain, index);
            }
            Err(e) => found.push(format!("F1: member {domain}: its seal {seal} does not load: {e}")),
        }
    }
    // F6: each member's own sealed profile accepts the federation the manifest composes
    let federation = show(manifest.at(&["declaration", "federation"]));
    for (domain, index) in &members {
        let accepts = index.get(&format!("{domain}::DPNP_{}", domain.to_uppercase())).and_then(|p| p.at(&["declaration", "federations"]))
            .map(Value::list).unwrap_or(&[]).iter().any(|f| f.as_str() == Some(federation.as_str()));
        if !accepts {
            found.push(format!("F6: member {domain} does not accept {federation}: its sealed profile names no such federation"));
        }
    }
    // each start path of a member that takes an event another member publishes
    let paths_of = |index: &crate::fields::Index, ns: &str| -> Vec<Value> {
        starts_of(index, ns).into_iter().filter_map(|(_, p)| p.get("event").cloned()).filter(|e| !show(e.get("event")).starts_with(&format!("{ns}::"))).collect()
    };
    let subs: Vec<(String, String, String)> = manifest.at(&["declaration", "subscriptions"]).map(Value::list).unwrap_or(&[]).iter()
        .map(|x| (show(x.get("publisher")), show(x.get("event")), show(x.get("subscriber")))).collect();
    for (publisher, event, subscriber) in &subs {
        let (Some(p), Some(sub)) = (members.get(publisher), members.get(subscriber)) else {
            found.push(format!("F3: the subscription to {event} names {publisher} and {subscriber}, and the manifest lists no such member"));
            continue;
        };
        let Some(ev) = event_at(p, event).filter(|e| event.starts_with(&format!("{publisher}::")) && e.get("published") == Some(&Value::Bool(true))) else {
            found.push(format!("F3: {subscriber} subscribes to {event}, which {publisher}'s seal does not publish"));
            continue;
        };
        let takes: Vec<Value> = paths_of(sub, subscriber).into_iter().filter(|m| show(m.get("event")) == *event).collect();
        if takes.is_empty() {
            found.push(format!("F3: {subscriber} subscribes to {event}, and no event path of its seal takes it"));
        }
        for path in &takes {
            for i in path.get("inputs").map(Value::list).unwrap_or(&[]) {
                let Some(carried) = i.get("carried").and_then(Value::as_str) else { continue };
                let carries = ev.at(&["carries", carried]);
                let field_ok = match i.get("field").and_then(Value::as_str) {
                    None => true,
                    Some(f) => carries.and_then(|c| c.get("with")).map(Value::list).unwrap_or(&[]).iter().any(|w| w.as_str() == Some(f)),
                };
                if carries.is_none() || !field_ok {
                    found.push(format!("F3: {subscriber} takes {} from {event}, which the event does not carry", show(i.get("input"))));
                }
            }
        }
    }
    for (domain, index) in &members {
        for path in paths_of(index, domain) {
            let event = show(path.get("event"));
            let publisher = event.split("::").next().unwrap_or_default().to_string();
            if !subs.contains(&(publisher, event.clone(), domain.clone())) {
                found.push(format!("F4: {domain} takes {event}, and the manifest lists no such subscription"));
            }
        }
    }
    // F7: each permitted request joins a caller that requests or asks it to a provider that serves it.
    // An actor the platform signs in through another member's service asks it too (D138)
    let asked_by = |index: &crate::fields::Index, ns: &str| -> std::collections::BTreeSet<String> {
        let signs_in = known_by(index, ns).into_iter().filter_map(|b| b.at(&["declaration", "signs_in_through"]).map(|c| show(Some(c)))).collect::<Vec<_>>();
        index.iter().filter(|(id, b)| id.starts_with(&format!("{ns}::")) && kind_of(b) == "atomic_workflow")
            .flat_map(|(_, b)| {
                let requests = b.at(&["declaration", "requests"]).map(Value::list).unwrap_or(&[]).iter().map(|r| show(r.get("contract")));
                let asks = b.at(&["declaration", "steps"]).map(Value::list).unwrap_or(&[]).iter().filter_map(|st| st.get("ask")).map(|a| show(Some(a)));
                requests.chain(asks).collect::<Vec<_>>()
            })
            .chain(signs_in)
            .collect()
    };
    let permits: Vec<(String, String)> = manifest.at(&["declaration", "requests"]).map(Value::list).unwrap_or(&[]).iter()
        .map(|x| (show(x.get("caller")), show(x.get("contract")))).collect();
    for (caller, contract) in &permits {
        let provider = contract.split("::").next().unwrap_or_default().to_string();
        let (Some(c), Some(p)) = (members.get(caller), members.get(&provider)) else {
            found.push(format!("F7: the manifest lets {caller} ask {contract}, and {caller} or {provider} is no member"));
            continue;
        };
        if caller == &provider {
            found.push(format!("F7: the manifest lets {caller} ask its own {contract}"));
            continue;
        }
        if !asked_by(c, caller).contains(contract) {
            found.push(format!("F7: the manifest lets {caller} ask {contract}, and no workflow of its seal requests or asks it"));
        }
        if p.get(contract).map(kind_of) != Some("service_contract") {
            found.push(format!("F7: the manifest lets {caller} ask {contract}, and the seal of {provider} holds no such service contract"));
            continue;
        }
        let serves = starts_of(p, &provider).iter().any(|(_, path)| path.str_at(&["service", "contract"]) == Some(contract.as_str()));
        if !serves {
            found.push(format!("F7: the manifest lets {caller} ask {contract}, and no service path in the seal of {provider} takes it"));
        }
        // the request and the waits fit the contract the provider seals now
        found.extend(fits_contract(c, caller, p, contract));
        // a sign-in through a member proves only what that member's own people prove to it (G4)
        found.extend(sign_in_claims(c, caller, p, &provider, contract));
        // a step that waits for the answer has a route for every answer the contract gives (S12)
        for step in c.iter().filter(|(id, b)| id.starts_with(&format!("{caller}::")) && kind_of(b) == "atomic_workflow")
            .flat_map(|(_, b)| b.at(&["declaration", "steps"]).map(Value::list).unwrap_or(&[])).filter(|st| st.str_at(&["ask"]) == Some(contract.as_str())) {
            let routed: Vec<&str> = step.get("on").map(Value::list).unwrap_or(&[]).iter().flat_map(crate::plan::outcomes_of).collect();
            for reply in p.get(contract).and_then(|s| s.at(&["declaration", "replies"])).map(Value::list).unwrap_or(&[]).iter().map(|r| show(r.get("outcome"))).filter(|r| !routed.contains(&r.as_str())) {
                found.push(format!("F7: a step of {caller} asks {contract}, and routes no reply {reply}"));
            }
        }
    }
    // F8: each request or ask a member's workflow makes is permitted
    for (domain, index) in &members {
        for contract in asked_by(index, domain) {
            if !permits.contains(&(domain.clone(), contract.clone())) {
                found.push(format!("F8: {domain} requests or asks {contract}, and the manifest permits no such request"));
            }
        }
    }
    found.extend(circles(&members));
    found.sort();
    found
}

/// Each start path of a domain's workflows, beside the workflow that holds it.
fn starts_of<'a>(index: &'a Index, ns: &str) -> Vec<(&'a Value, &'a Value)> {
    let own = format!("{ns}::");
    index.iter().filter(|(id, b)| id.starts_with(&own) && kind_of(b) == "atomic_workflow")
        .flat_map(|(_, w)| w.at(&["declaration", "starts"]).map(Value::list).unwrap_or(&[]).iter().map(move |p| (w, p))).collect()
}

/// The address of the event a workflow announces: the workflow's identity, `#event/` and the event's name.
fn event_of(id: &str, workflow: &Value) -> Option<String> {
    workflow.str_at(&["declaration", "announces", "event"]).map(|e| format!("{id}#event/{e}"))
}

/// The event an address names, as its workflow declares it.
fn event_at<'a>(index: &'a Index, address: &str) -> Option<&'a Value> {
    let id = address.split('#').next()?;
    let workflow = index.get(id)?;
    (event_of(id, workflow)? == address).then(|| workflow.at(&["declaration", "announces"]))?
}

/// W3 across members: no workflow starts itself again through events, requests and replies alone. Each
/// member's own seal has passed the rule inside one domain, so a circle here crosses members. A
/// deadline or a person ends the walk, since neither starts by itself.
fn circles(members: &HashMap<String, Index>) -> Vec<String> {
    let mut flows: Vec<(String, Option<String>, Vec<String>, Vec<Value>)> = Vec::new();
    for (domain, index) in members {
        for (id, w) in index.iter().filter(|(id, b)| id.starts_with(&format!("{domain}::")) && kind_of(b) == "atomic_workflow") {
            let asks = w.at(&["declaration", "requests"]).map(Value::list).unwrap_or(&[]).iter().map(|r| show(r.get("contract")))
                .chain(w.at(&["declaration", "steps"]).map(Value::list).unwrap_or(&[]).iter().filter_map(|st| st.get("ask")).map(|a| show(Some(a)))).collect();
            let paths = w.at(&["declaration", "starts"]).map(Value::list).unwrap_or(&[]).to_vec();
            flows.push((id.clone(), event_of(id, w), asks, paths));
        }
    }
    let starts = |a: &(String, Option<String>, Vec<String>, Vec<Value>), b: &(String, Option<String>, Vec<String>, Vec<Value>)| b.3.iter().any(|p| {
        let of = |trigger: &str, field: &str| p.str_at(&[trigger, field]).map(String::from);
        of("event", "event").is_some_and(|e| a.1.as_ref() == Some(&e)) || of("service", "contract").is_some_and(|c| a.2.contains(&c))
            || of("reply", "contract").is_some_and(|c| a.3.iter().any(|q| q.str_at(&["service", "contract"]) == Some(c.as_str())))
    });
    let next: Vec<Vec<usize>> = flows.iter().map(|a| (0..flows.len()).filter(|&j| starts(a, &flows[j])).collect()).collect();
    (0..flows.len()).filter(|&i| {
        let (mut seen, mut todo) = (HashSet::new(), next[i].clone());
        while let Some(j) = todo.pop() {
            if seen.insert(j) {
                todo.extend(&next[j]);
            }
        }
        seen.contains(&i)
    }).map(|i| format!("W3: {} starts itself again through events, requests and replies alone, and every circle passes through a deadline or a person", flows[i].0)).collect()
}

/// The identifications a domain declares for its actors.
fn known_by(index: &Index, ns: &str) -> Vec<Value> {
    index.iter().filter(|(id, b)| id.starts_with(&format!("{ns}::")) && kind_of(b) == "domain_identification").map(|(_, b)| b.clone()).collect()
}

/// F7: a sign-in through another member's service proves only what that member proves about its own
/// people (G4). Each finding names a fact the caller claims and the provider does not prove.
fn sign_in_claims(c: &Index, caller: &str, p: &Index, provider: &str, contract: &str) -> Vec<String> {
    let proves = |b: &Value| -> Vec<String> { b.at(&["declaration", "proves"]).map(Value::list).unwrap_or(&[]).iter().map(|f| show(Some(f))).collect() };
    let known: Vec<String> = known_by(p, provider).iter()
        .filter(|i| p.get(i.str_at(&["declaration", "identifies"]).unwrap_or("")).is_some_and(|a| a.str_at(&["declaration", "kind"]) == Some("person")))
        .flat_map(&proves).collect();
    known_by(c, caller).iter().filter(|b| b.str_at(&["declaration", "signs_in_through"]) == Some(contract))
        .flat_map(|b| proves(b).into_iter().filter(|f| !known.contains(f))
            .map(|fact| format!("F7: {} says that a sign-in through {contract} proves {fact}, and {provider} proves no such fact about its people", show(b.at(&["envelope", "identity"]))))
            .collect::<Vec<_>>())
        .collect()
}

/// F9: each member a duty names can do its part. The constitution and the manifest are the proposal's
/// own, or else the ones its baseline holds, so a change to either one judges the pair. For each duty,
/// the starting member's seal holds the event that starts it, a workflow that hears the event and
/// requests each bound member's contract, a reply path for the answer owed, a deadline on the waiting
/// record no later than the duty's time, and the actor who answers for a missing reply. The manifest
/// permits each request. Each bound member's seal holds the contract, queued, with that reply.
fn federation_duties(candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, base: &Index, store: &Path) -> Vec<(String, String)> {
    let proposed = |kind: &str| -> Vec<Value> { candidate_files.iter().filter_map(|f| blocks.get(f)).filter(|b| kind_of(b) == kind).cloned().collect() };
    let in_force = |kind: &str| -> Vec<Value> {
        let own = proposed(kind);
        if own.is_empty() { base.iter().filter(|(_, b)| kind_of(b) == kind).map(|(_, b)| b.clone()).collect() } else { own }
    };
    if proposed("federation_constitution").is_empty() && proposed("manifest").is_empty() {
        return Vec::new();
    }
    let manifests = in_force("manifest");
    let mut found = Vec::new();
    for c in in_force("federation_constitution") {
        let id = show(c.at(&["envelope", "identity"]));
        let mut say = |duty: &str, why: String| found.push((id.clone(), format!("F9: {duty}: {why}")));
        let Some(manifest) = manifests.iter().find(|m| m.at(&["declaration", "federation"]) == c.at(&["declaration", "federation"])) else {
            say("every duty", "the federation has no manifest, so no member owes anything".into());
            continue;
        };
        let mut members: HashMap<String, crate::fields::Index> = HashMap::new();
        for m in manifest.at(&["declaration", "members"]).map(Value::list).unwrap_or(&[]) {
            if let Ok((_, index)) = pgc_ri2_snapshot_format::names::locate(store, &show(m.get("seal"))).map_err(|e| e.to_string()).and_then(|d| crate::seal::load(&d)) {
                members.insert(show(m.get("domain")), index);
            }
        }
        let permits: Vec<(String, String)> = manifest.at(&["declaration", "requests"]).map(Value::list).unwrap_or(&[]).iter()
            .map(|x| (show(x.get("caller")), show(x.get("contract")))).collect();
        for d in c.at(&["declaration", "duties"]).map(Value::list).unwrap_or(&[]) {
            let duty = show(d.get("duty"));
            let (starter, event) = (show(d.at(&["starts", "member"])), show(d.at(&["starts", "event"])));
            let Some(own) = members.get(&starter) else {
                say(&duty, format!("it starts at {starter}, which the manifest lists as no member"));
                continue;
            };
            if event_at(own, &event).is_none() {
                say(&duty, format!("it starts on {event}, which the seal of {starter} does not hold"));
            }
            let actor = format!("{starter}::DBAC_{}", show(d.get("answers")).to_uppercase());
            if own.get(&actor).is_none() {
                say(&duty, format!("{actor} answers for a missing reply, and the seal of {starter} declares no such actor"));
            }
            // each start path of the starting member, beside the workflow that holds it
            let paths = starts_of(own, &starter);
            let within = d.get("within").and_then(|v| if let Value::Int(n) = v { Some(*n) } else { None }).unwrap_or(0);
            for b in d.get("binds").map(Value::list).unwrap_or(&[]) {
                let (member, contract, owes) = (show(b.get("member")), show(b.get("contract")), show(b.get("owes")));
                let Some(bound) = members.get(&member).filter(|_| member != starter && contract.starts_with(&format!("{member}::"))) else {
                    say(&duty, format!("it binds {member} through {contract}, and names no other member of the manifest with a service of its own"));
                    continue;
                };
                if !permits.contains(&(starter.clone(), contract.clone())) {
                    say(&duty, format!("the manifest does not let {starter} ask {contract}"));
                }
                let gives = bound.get(&contract).filter(|s| s.at(&["declaration", "delivery"]).map(|v| show(Some(v))).as_deref() == Some("queued"))
                    .and_then(|s| s.at(&["declaration", "replies"])).map(Value::list).unwrap_or(&[]).iter().any(|r| show(r.get("outcome")) == owes);
                if !gives {
                    say(&duty, format!("{member} owes the reply {owes}, and {contract} is no queued service of its seal that gives it"));
                }
                // the records the asking workflows wait on: what each request to this member is about
                let about: Vec<String> = paths.iter().filter(|(_, p)| show(p.at(&["event", "event"])) == event)
                    .flat_map(|(w, _)| w.at(&["declaration", "requests"]).map(Value::list).unwrap_or(&[]).iter())
                    .filter(|r| show(r.get("contract")) == contract).map(|r| show(r.get("about"))).collect();
                if about.is_empty() {
                    say(&duty, format!("no workflow of {starter} hears {event} and requests {contract}"));
                    continue;
                }
                if !paths.iter().any(|(_, p)| show(p.at(&["reply", "contract"])) == contract && show(p.at(&["reply", "outcome"])) == owes) {
                    say(&duty, format!("{starter} takes no reply {owes} of {contract}, so it cannot join the answers"));
                }
                let waits = |a: &String| paths.iter().any(|(_, p)| show(p.at(&["deadline", "record"])) == format!("{starter}::DPRT_{}", a.to_uppercase())
                    && p.at(&["deadline", "after"]).is_some_and(|v| matches!(v, Value::Int(n) if *n > 0 && *n <= within)));
                if !about.iter().all(waits) {
                    say(&duty, format!("{starter} sets no deadline within {within} seconds for the answer of {member}"));
                }
            }
        }
    }
    found.sort();
    found
}

/// The closure a record names: each policy artifact in force, with its authority, and the
/// rows of the constitutions among them. A superseded artifact is no longer in force.
fn closure_of(index: &Index, anchors: &Anchors) -> (Vec<(String, String)>, Vec<String>) {
    let lane_of = lanes_in(index, &anchors.vocabulary);
    let superseded: HashSet<&str> = index.iter().filter_map(|(_, b)| b.str_at(&["envelope", "governance", "supersedes"])).collect();
    let in_force: Vec<(&String, &Value)> = index.iter()
        .filter(|(i, b)| !superseded.contains(i.as_str()) && lane_of.get(kind_of(b)).is_some_and(|l| POLICY_LANES.contains(&l.as_str())))
        .collect();
    // Sorted, so the record names the same closure whatever order the proposal lists it in (GS-8).
    let mut closure: Vec<(String, String)> = in_force.iter().map(|(i, b)| ((*i).clone(), show(b.at(&["envelope", "governance", "authority"])))).collect();
    closure.sort();
    let mut rules: Vec<String> = rows_of(in_force.iter().copied()).into_iter().map(|(at, _)| at).collect();
    rules.sort();
    (closure, rules)
}

/// Find the vocabulary and the machine-block definition among admitted artifacts.
fn anchors_in(profile: &str, index: &Index) -> Option<Anchors> {
    let vocabulary = index.get(profile)?.str_at(&["declaration", "refers_to", "kind_vocabulary"])?.to_string();
    let definers: Vec<&String> = index.iter()
        .filter(|(_, b)| b.at(&["declaration", "defines"]).and_then(Value::as_map).is_some_and(|m| m.contains("machine_block")))
        .map(|(i, _)| i).collect();
    (definers.len() == 1).then(|| Anchors { machine_block: definers[0].clone(), vocabulary, profile: profile.to_string(), proposed: Vec::new(), proposer: None, removed: Vec::new(), judged: definitions::WHOLE, before: None })
}

/// The checks only a baseline makes possible: nothing names a superseded artifact (SU-5, SU-6).
fn baseline_checks(candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, base: &Index, index: &Index, result: &mut Findings) {
    let earlier: HashSet<String> = base.iter().filter_map(|(_, b)| b.str_at(&["envelope", "governance", "supersedes"]).map(String::from)).collect();
    let mut now: Vec<(String, String, PathBuf)> = Vec::new();
    for f in candidate_files {
        let Some(b) = blocks.get(f) else { continue };
        let Some(id) = ident(Some(b)).filter(|i| index.contains(i)) else { continue };
        let own = b.str_at(&["envelope", "governance", "supersedes"]);
        if let Some(p) = own {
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

/// Each record type a change amends still fits every record stored under the release before it (S14).
fn kept_records(candidate_files: &[PathBuf], blocks: &HashMap<PathBuf, Value>, before: &Index, result: &mut Findings) {
    for f in candidate_files {
        let Some(b) = blocks.get(f).filter(|b| kind_of(b) == "record_type") else { continue };
        for why in breaks_stored(b, before) {
            add(result, f, "compatible_change", "declaration", why);
        }
    }
}

/// How a record type breaks the records stored under the release before it, or nothing. A stored record
/// holds a value of each old field's type, stands in one of the states it can rest in, and lies in its
/// subdomain's store under the identity and the owner it was created with. The platform's own
/// migration gives a new optional field its empty value, and makes no other change to a record.
fn breaks_stored(new: &Value, before: &Index) -> Vec<String> {
    let id = ident(Some(new)).unwrap_or("").to_string();
    let Some(old) = before.get(&id) else { return Vec::new() };
    let part = |b: &Value, k: &str| b.at(&["declaration", k]).cloned();
    let words = |v: Option<&Value>| -> Vec<String> { v.map(Value::list).unwrap_or(&[]).iter().map(|x| show(Some(x))).collect() };
    let mut out = Vec::new();
    for k in ["subdomain", "identified_by", "same_when", "object_owner"] {
        if part(old, k) != part(new, k) {
            out.push(format!("S14: {id} changes {k}, which every stored record rests on"));
        }
    }
    let (held, now) = (words(part(old, "reserves").as_ref()), words(part(new, "reserves").as_ref()));
    if now.iter().any(|r| !held.contains(r)) {
        out.push(format!("S14: {id} makes more fields share a reservation, and stored records may already hold one value twice"));
    }
    let states = |b: &Value, k: &str| words(b.at(&["declaration", "lifecycle", k]));
    let (were, are) = (states(old, "states"), states(new, "states"));
    for state in were.iter().filter(|s| !are.contains(s) && rests(old, &id, s, before)) {
        out.push(format!("S14: {id} drops the state {state}, and a stored record may stand in it"));
    }
    let fields = |b: &Value| -> Vec<Value> { b.at(&["declaration", "fields"]).map(Value::list).unwrap_or(&[]).to_vec() };
    let (old_fields, new_fields) = (fields(old), fields(new));
    let name = |f: &Value| show(f.get("name"));
    let required = |f: &Value| f.get("required") == Some(&Value::Bool(true));
    for o in &old_fields {
        let n = name(o);
        let Some(f) = new_fields.iter().find(|f| name(f) == n) else {
            out.push(format!("S14: {id} drops the field {n}, and stored records hold it"));
            continue;
        };
        for k in ["type", "of", "role", "normalize", "numbered_within"] {
            if o.get(k) != f.get(k) {
                out.push(format!("S14: {id} changes the {k} of {n}, and stored records hold the old one"));
            }
        }
        if required(f) && !required(o) {
            out.push(format!("S14: {id} makes {n} required, and a stored record may lack it"));
        }
        // a value may be held in fewer states than before, or in states no stored record stands in
        let wider = match (o.get("unique_within"), f.get("unique_within")) {
            (_, None) => false,
            (Some(a), Some(b)) if a == b => match (o.get("held_in"), f.get("held_in")) {
                (None, _) => false,
                (Some(_), None) => true,
                (Some(a), Some(b)) => { let a = words(Some(a)); words(Some(b)).iter().any(|s| !a.contains(s) && were.contains(s)) }
            },
            _ => true,
        };
        if wider {
            out.push(format!("S14: {id} makes {n} unique where it was not, and stored records may already share a value"));
        }
    }
    for f in new_fields.iter().filter(|f| !old_fields.iter().any(|o| name(o) == name(f))) {
        if required(f) || !matches!(f.str_at(&["type"]), Some("text") | Some("yes_no")) {
            out.push(format!("S14: {id} adds the field {}, and the platform has no empty value to give stored records: a new field is optional, and holds text or yes_no", name(f)));
        }
    }
    out
}

/// Whether a stored record can stand in a state: a record starts there, or a workflow moves it there and
/// keeps it. A workflow that deletes the record leaves nothing in the state.
fn rests(old: &Value, id: &str, state: &str, before: &Index) -> bool {
    let starts = old.at(&["declaration", "lifecycle", "initial"]).map(Value::list).unwrap_or(&[]).iter().any(|s| s.as_str() == Some(state));
    let takes: Vec<&Value> = before.iter().map(|(_, b)| b).filter(|w| kind_of(w) == "atomic_workflow"
        && w.at(&["declaration", "intent", "affects"]).map(Value::list).unwrap_or(&[]).iter().any(|a| a.str_at(&["target"]) == Some(id) && a.str_at(&["to"]) == Some(state))).collect();
    let deletes = |w: &&Value| w.at(&["declaration", "steps"]).map(Value::list).unwrap_or(&[]).iter()
        .any(|s| s.str_at(&["record_type"]) == Some(id) && s.str_at(&["state"]) == Some("platform::PBSW_DELETE_RECORD"));
    starts || takes.is_empty() || !takes.iter().all(deletes)
}

/// F7: whether what a member asks of a service, and what it waits for, fit the contract its provider
/// seals. A request gives each field the contract requires and no other. A reply path, and a field a step
/// uses, name what the contract gives.
fn fits_contract(c: &Index, caller: &str, p: &Index, contract: &str) -> Vec<String> {
    let Some(s) = p.get(contract).and_then(|s| s.get("declaration")) else { return Vec::new() };
    let takes: Vec<(String, bool)> = s.get("takes").and_then(Value::as_map).map(|m| m.0.iter().map(|(k, v)| (k.clone(), v.get("required") == Some(&Value::Bool(true)))).collect()).unwrap_or_default();
    let replies = s.get("replies").map(Value::list).unwrap_or(&[]);
    let mut out = Vec::new();
    for (id, b) in c.iter().filter(|(id, _)| id.starts_with(&format!("{caller}::"))) {
        let items = |path: &[&str]| b.at(path).map(Value::list).unwrap_or(&[]).to_vec();
        let requests = items(&["declaration", "requests"]).into_iter().filter(|r| r.str_at(&["contract"]) == Some(contract)).map(|r| (r, "takes", "field"));
        let asks = items(&["declaration", "steps"]).into_iter().filter(|r| r.str_at(&["ask"]) == Some(contract)).map(|r| (r, "inputs", "input"));
        for (r, list, key) in requests.chain(asks) {
            let given: Vec<String> = r.get(list).map(Value::list).unwrap_or(&[]).iter().map(|i| show(i.get(key))).collect();
            out.extend(takes.iter().filter(|(k, needed)| *needed && !given.contains(k)).map(|(k, _)| format!("F7: {id} asks {contract} and leaves out {k}, which the contract requires")));
            out.extend(given.iter().filter(|g| !takes.iter().any(|(k, _)| k == *g)).map(|g| format!("F7: {id} gives {contract} the field {g}, which the contract does not take")));
            for used in r.get("gives").and_then(Value::as_map).map(|m| m.0.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>()).unwrap_or_default() {
                if !replies.iter().any(|x| x.at(&["gives", &used]).is_some()) {
                    out.push(format!("F7: {id} uses {used} from {contract}, and no reply of the contract gives it"));
                }
            }
        }
        for path in items(&["declaration", "starts"]).iter().filter_map(|x| x.get("reply")).filter(|r| r.str_at(&["contract"]) == Some(contract)) {
            let waits = show(path.get("outcome"));
            if !replies.iter().any(|x| show(x.get("outcome")) == waits) {
                out.push(format!("F7: {id} waits for the reply {waits} from {contract}, which the contract never gives"));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn index(blocks: &[(&str, &str)]) -> Index {
        let mut index = Index::default();
        for (id, text) in blocks {
            index.insert(id.to_string(), yaml::read(text, false).unwrap());
        }
        index
    }

    /// W3: `a::DBWF_ASK` requests what `b::DBWF_SERVE` serves, and b's event starts a's workflow again. A
    /// person who starts it instead breaks the circle.
    #[test]
    fn a_circle_across_members_is_refused_unless_a_person_starts_it() {
        let workflow = |id: &str, trigger: &str, more: &str| format!("envelope:\n  identity: {id}\n  kind: atomic_workflow\ndeclaration:\n  starts:\n    - path: one\n      {trigger}\n{more}");
        let b = index(&[("b::DBWF_SERVE", &workflow("b::DBWF_SERVE", "service: {contract: b::DBSC_WORK}", "  announces:\n    event: served\n"))]);
        let refused = |trigger: &str| {
            let a = index(&[("a::DBWF_ASK", &workflow("a::DBWF_ASK", trigger, "  requests:\n    - {contract: b::DBSC_WORK}\n"))]);
            let mut found = circles(&HashMap::from([("a".to_string(), a), ("b".to_string(), b.clone())]));
            found.sort();
            found.iter().map(|f| f.split(' ').nth(1).unwrap().to_string()).collect::<Vec<_>>()
        };
        assert_eq!(refused("event: {event: b::DBWF_SERVE#event/served}"), ["a::DBWF_ASK", "b::DBWF_SERVE"]);
        assert_eq!(refused("reply: {contract: b::DBSC_WORK}"), ["a::DBWF_ASK", "b::DBWF_SERVE"]);
        assert!(refused("event: {event: b::DBWF_SERVE#event/declined}").is_empty(), "an address names one event of its workflow");
        assert!(refused("command: {actors: [a::DBAC_PERSON]}").is_empty());
        assert!(refused("deadline: {record: a::DPRT_THING}").is_empty());
    }

    /// S14: a release keeps what its stored records hold. Each change below starts from one record type, of
    /// which `erased` holds no record, because the workflow that moves a record there deletes it.
    #[test]
    fn a_release_changes_a_record_type_only_as_its_stored_records_allow() {
        let shape = "envelope:\n  identity: a::DPRT_THING\n  kind: record_type\ndeclaration:\n  subdomain: a::DPSD_ONE\n  identified_by: assigned\n  fields:\n    - {name: title, type: text, role: attribute, required: true, unique_within: service, held_in: [open]}\n    - {name: note, type: text, role: attribute, required: false}\n  lifecycle:\n    states: [open, closed, erased]\n    initial: [open]\n    final: [closed, erased]\n";
        let workflow = |id: &str, to: &str, step: &str| format!("envelope:\n  identity: {id}\n  kind: atomic_workflow\ndeclaration:\n  intent:\n    affects:\n      - {{target: a::DPRT_THING, from: open, to: {to}}}\n  steps:\n    - {{step: one, state: platform::{step}, record_type: a::DPRT_THING}}\n");
        let before = index(&[("a::DPRT_THING", shape), ("a::DBWF_CLOSE", &workflow("a::DBWF_CLOSE", "closed", "PBSW_UPDATE_RECORD")), ("a::DBWF_ERASE", &workflow("a::DBWF_ERASE", "erased", "PBSW_DELETE_RECORD"))]);
        let breaks = |old: &str, new: &str| {
            assert!(old.is_empty() || shape.contains(old), "{old}");
            let changed = index(&[("a::DPRT_THING", &shape.replacen(old, new, 1))]);
            breaks_stored(changed.get("a::DPRT_THING").unwrap(), &before)
        };
        let new_field = |f: &str| breaks("  lifecycle:", &format!("    - {{name: extra, {f}}}\n  lifecycle:"));
        // what every stored record already meets
        for (old, new) in [("", ""), ("role: attribute, required: true", "role: attribute, required: false"), (", unique_within: service, held_in: [open]", ""),
            ("states: [open, closed, erased]", "states: [open, closed, erased, paused]"), ("states: [open, closed, erased]", "states: [open, closed]")] {
            assert_eq!(breaks(old, new), Vec::<String>::new(), "{new}");
        }
        assert!(new_field("type: text, role: attribute, required: false").is_empty());
        // what a stored record may break
        for (old, new, why) in [
            ("subdomain: a::DPSD_ONE", "subdomain: a::DPSD_TWO", "changes subdomain"), ("identified_by: assigned", "identified_by: keyed_address", "changes identified_by"),
            ("    - {name: note, type: text, role: attribute, required: false}\n", "", "drops the field note"), ("name: note, type: text", "name: note, type: yes_no", "changes the type of note"),
            ("role: attribute, required: false", "role: attribute, required: true", "makes note required"), ("states: [open, closed, erased]", "states: [open, erased]", "drops the state closed"),
            (", held_in: [open]", "", "makes title unique"), ("held_in: [open]", "held_in: [open, closed]", "makes title unique"), ("required: false}", "required: false, unique_within: service}", "makes note unique"),
        ] {
            let found = breaks(old, new);
            assert!(found.len() == 1 && found[0].contains(why), "{why}: {found:?}");
        }
        for f in ["type: text, role: attribute, required: true", "type: whole_number, role: attribute, required: false"] {
            assert!(new_field(f)[0].contains("adds the field extra"));
        }
    }

    /// F7: a provider that changes its contract breaks the member that uses it, until both move together.
    #[test]
    fn a_request_and_a_wait_fit_the_contract_the_provider_seals() {
        let caller = index(&[
            ("a::DBWF_ASK", "envelope:\n  identity: a::DBWF_ASK\n  kind: atomic_workflow\ndeclaration:\n  requests:\n    - contract: b::DBSC_WORK\n      takes: [{field: reference, from: reference}]\n"),
            ("a::DBWF_HEAR", "envelope:\n  identity: a::DBWF_HEAR\n  kind: atomic_workflow\ndeclaration:\n  starts:\n    - {path: one, reply: {contract: b::DBSC_WORK, outcome: done}}\n"),
        ]);
        let against = |takes: &str, outcome: &str| {
            let b = index(&[("b::DBSC_WORK", &format!("envelope:\n  identity: b::DBSC_WORK\n  kind: service_contract\ndeclaration:\n  takes: {{{takes}}}\n  replies:\n    - {{outcome: {outcome}, gives: {{}}}}\n"))]);
            fits_contract(&caller, "a", &b, "b::DBSC_WORK")
        };
        let reference = "reference: {holds: text, required: true}";
        assert!(against(reference, "done").is_empty());
        assert!(against(&format!("{reference}, note: {{holds: text, required: false}}"), "done").is_empty());
        assert!(against(&format!("{reference}, date: {{holds: text, required: true}}"), "done")[0].contains("leaves out date"));
        assert!(against("person: {holds: text, required: false}", "done")[0].contains("does not take"));
        assert!(against(reference, "finished")[0].contains("which the contract never gives"));
    }

    /// F7: the provider proves that its people control their address, so a sign-in through it proves
    /// that and nothing more.
    #[test]
    fn a_sign_in_proves_no_more_than_the_member_it_goes_through() {
        let provider = index(&[
            ("home::DBAC_PERSON", "envelope:\n  identity: home::DBAC_PERSON\n  kind: actor\ndeclaration:\n  kind: person\n"),
            ("home::DEID_PERSON", "envelope:\n  identity: home::DEID_PERSON\n  kind: domain_identification\ndeclaration:\n  identifies: home::DBAC_PERSON\n  proves: [controls_the_address]\n"),
        ]);
        let caller = |facts: &str| index(&[
            ("shop::DEID_PERSON", &format!("envelope:\n  identity: shop::DEID_PERSON\n  kind: domain_identification\ndeclaration:\n  signs_in_through: home::DBSC_REGISTRATION\n  proves: [{facts}]\n")),
        ]);
        let claims = |facts: &str| sign_in_claims(&caller(facts), "shop", &provider, "home", "home::DBSC_REGISTRATION");
        assert!(claims("controls_the_address").is_empty());
        assert_eq!(claims("controls_the_address, holds_the_key"), ["F7: shop::DEID_PERSON says that a sign-in through home::DBSC_REGISTRATION proves holds_the_key, and home proves no such fact about its people"]);
    }
}
