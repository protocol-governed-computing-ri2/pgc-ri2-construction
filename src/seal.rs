//! Sealing and acceptance (SPECIFICATION.md §3 and §4 in `pgc-ri2-snapshot-format`).
//!
//! Sealing turns an admitted proposal into a snapshot: one leaf per artifact's canonical form, one
//! leaf per derived projection, and a root that describes the snapshot. The digest of the root's
//! bytes is the snapshot's identity. Acceptance trusts no recorded value: it recomputes every digest
//! from the bytes, and refuses the snapshot whole on the first mismatch (SN-8, SN-9).

use std::collections::BTreeMap;
use std::path::Path;

use pgc_ri2_snapshot_format::{canonical, digest, from_canonical, leaf_path, Map, Value};

use crate::fields::Index;

pub const FORMAT: &str = "pgc-ri2-snapshot-v0";

/// What construction admitted, ready to seal.
pub struct Admitted {
    pub all: Index,
    pub profile: String,
    pub vocabulary: String,
    pub proposal: String,
    pub baseline: String,
    pub proposed_by: String,
}

fn map(pairs: Vec<(&str, Value)>) -> Value {
    Value::Map(Map(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect()))
}

fn s(x: &str) -> Value {
    Value::Str(x.to_string())
}

struct Leaf {
    name: String,
    kind: &'static str,
    /// The artifact's kind, for an artifact leaf.
    artifact_kind: Option<String>,
    bytes: Vec<u8>,
}

fn kind_of(b: &Value) -> String {
    b.at(&["envelope", "kind"]).and_then(Value::as_str).unwrap_or("").to_string()
}

/// Build every leaf and the root. Return the root bytes and the leaves.
fn build(a: &Admitted) -> Result<(Vec<u8>, Vec<Leaf>), String> {
    let mut leaves = Vec::new();
    // A superseded artifact stays a leaf, for the record and for inspection, and leaves every
    // projection execution reads (SU-7).
    let superseded_by: BTreeMap<String, String> = a.all.iter()
        .filter_map(|(id, b)| b.at(&["envelope", "governance", "supersedes"]).and_then(Value::as_str).map(|p| (p.to_string(), id.clone())))
        .collect();
    let mut by_identity: BTreeMap<String, (String, String)> = BTreeMap::new();
    for (id, block) in a.all.iter() {
        let bytes = canonical(block).map_err(|r| format!("{id} has no canonical form: {}", r.0))?;
        if !superseded_by.contains_key(id) {
            by_identity.insert(id.clone(), (kind_of(block), digest(&bytes)));
        }
        leaves.push(Leaf { name: id.clone(), kind: "artifact", artifact_kind: Some(kind_of(block)), bytes });
    }
    let profile = a.all.get(&a.profile).ok_or("the claimed profile is not admitted")?;
    let selected: Vec<String> = profile.at(&["declaration", "projections"]).map(|p| p.strs().into_iter().map(String::from).collect()).unwrap_or_default();
    let mut store_index = false;
    for p in &selected {
        let value = match p.as_str() {
            // The artifact leaves are the canonical forms, so this projection adds no leaf of its own.
            "canonical_form" => continue,
            "store_index" => {
                store_index = true;
                continue;
            }
            "identity_index" => Value::List(by_identity.iter().map(|(id, (k, d))| {
                map(vec![("identity", s(id)), ("kind", s(k)), ("canonical_form_digest", s(d))])
            }).collect()),
            "kind_index" => {
                let vocab = a.all.get(&a.vocabulary).and_then(|v| v.get("declaration")).ok_or("the vocabulary is not admitted")?;
                let contract_of: BTreeMap<String, Value> = vocab.get("registry").map(Value::list).unwrap_or(&[]).iter()
                    .map(|e| (e.get("kind").and_then(Value::as_str).unwrap_or("").to_string(), e.get("contract").cloned().unwrap_or(s("pending")))).collect();
                let mut rows: Vec<(String, Value)> = Vec::new();
                for e in vocab.get("vocabulary").map(Value::list).unwrap_or(&[]) {
                    let kind = e.get("kind").and_then(Value::as_str).unwrap_or("").to_string();
                    let ids: Vec<Value> = by_identity.iter().filter(|(_, (k, _))| *k == kind).map(|(i, _)| s(i)).collect();
                    rows.push((kind.clone(), map(vec![
                        ("kind", s(&kind)),
                        ("code", e.get("code").cloned().unwrap_or(s(""))),
                        ("lane", e.get("lane").cloned().unwrap_or(s(""))),
                        ("contract", contract_of.get(&kind).cloned().unwrap_or(s("pending"))),
                        ("identities", Value::List(ids)),
                    ])));
                }
                rows.sort_by(|x, y| x.0.cmp(&y.0));
                Value::List(rows.into_iter().map(|r| r.1).collect())
            }
            other => return Err(format!("the profile selects projection {other}, which construction cannot derive yet")),
        };
        let bytes = canonical(&value).map_err(|r| format!("projection {p} has no canonical form: {}", r.0))?;
        leaves.push(Leaf { name: p.clone(), kind: "projection", artifact_kind: None, bytes });
    }
    if store_index {
        // Every other leaf by digest, with its size and type. It lists itself nowhere.
        let mut entries: BTreeMap<String, Value> = BTreeMap::new();
        for l in &leaves {
            let d = digest(&l.bytes);
            entries.insert(d.clone(), map(vec![("digest", s(&d)), ("size", Value::Int(l.bytes.len() as i64)), ("leaf_type", s(l.kind))]));
        }
        let bytes = canonical(&Value::List(entries.into_values().collect())).map_err(|r| r.0)?;
        leaves.push(Leaf { name: "store_index".into(), kind: "projection", artifact_kind: None, bytes });
    }
    let mut listed: Vec<(String, String, String, Option<String>)> = leaves.iter().map(|l| (l.kind.to_string(), l.name.clone(), digest(&l.bytes), l.artifact_kind.clone())).collect();
    listed.sort();
    let root = map(vec![
        ("format", s(FORMAT)),
        ("claimed_profile", s(&a.profile)),
        ("provenance", map(vec![("proposal", s(&a.proposal)), ("baseline", s(&a.baseline)), ("proposed_by", s(&a.proposed_by))])),
        ("leaves", Value::List(listed.into_iter().map(|(t, n, d, k)| {
            let mut entry = vec![("type", s(&t)), ("name", s(&n)), ("digest", s(&d))];
            if let Some(k) = k {
                entry.push(("kind", s(&k)));
            }
            if let Some(by) = superseded_by.get(&n) {
                entry.push(("superseded_by", s(by)));
            }
            map(entry)
        }).collect())),
        ("integrity", map(vec![("value", s("sha256_of_these_root_bytes")), ("covers", Value::List(vec![s("this_root"), s("every_leaf_this_root_lists")]))])),
    ]);
    let root_bytes = canonical(&root).map_err(|r| format!("the root has no canonical form: {}", r.0))?;
    Ok((root_bytes, leaves))
}

/// Seal into `<out>/<identity>/`. Write everything under a temporary name, then rename it, so a
/// failure leaves no partial snapshot (GC-6). Return the identity.
pub fn seal(a: &Admitted, out: &Path) -> Result<String, String> {
    let (root, leaves) = build(a)?;
    let id = digest(&root);
    let target = out.join(&id);
    if target.exists() {
        accept(&target)?;
        return Ok(id);
    }
    let tmp = out.join(format!(".{id}.partial"));
    let io = |e: std::io::Error| e.to_string();
    if tmp.exists() {
        std::fs::remove_dir_all(&tmp).map_err(io)?;
    }
    for l in &leaves {
        let path = tmp.join(leaf_path(l.kind, &l.name, l.artifact_kind.as_deref()).map_err(|r| r.0)?);
        std::fs::create_dir_all(path.parent().unwrap()).map_err(io)?;
        std::fs::write(path, &l.bytes).map_err(io)?;
    }
    std::fs::write(tmp.join("root.json"), &root).map_err(io)?;
    std::fs::rename(&tmp, &target).map_err(io)?;
    Ok(id)
}

/// Check a sealed snapshot for integrity, identity, totality and its claimed profile (SN-8). Refuse
/// it whole at the first failure (SN-9). Return a one-line summary.
pub fn accept(dir: &Path) -> Result<String, String> {
    let io = |e: std::io::Error| e.to_string();
    let root_bytes = std::fs::read(dir.join("root.json")).map_err(|e| format!("root.json: {e}"))?;
    let id = digest(&root_bytes);
    let named = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
    if named != id {
        return Err(format!("identity: the folder is named {named}, the root's digest is {id}"));
    }
    let root = from_canonical(&root_bytes).map_err(|r| format!("root.json: {}", r.0))?;
    if root.get("format").and_then(Value::as_str) != Some(FORMAT) {
        return Err(format!("root.json does not declare format {FORMAT}"));
    }
    let listed = root.get("leaves").map(Value::list).unwrap_or(&[]);
    let mut profile: Option<Value> = None;
    let mut projections: Vec<String> = Vec::new();
    let claimed = root.get("claimed_profile").and_then(Value::as_str).unwrap_or("");
    let mut sizes: BTreeMap<String, (i64, String)> = BTreeMap::new();
    let mut store_index: Option<Vec<u8>> = None;
    let mut expected: Vec<std::path::PathBuf> = vec!["root.json".into()];
    for l in listed {
        let d = l.get("digest").and_then(Value::as_str).ok_or("a leaf without a digest")?;
        let name = l.get("name").and_then(Value::as_str).unwrap_or("");
        let kind = l.get("type").and_then(Value::as_str).unwrap_or("");
        let listed_kind = l.get("kind").and_then(Value::as_str);
        let rel = leaf_path(kind, name, listed_kind).map_err(|r| format!("integrity: {}", r.0))?;
        let bytes = std::fs::read(dir.join(&rel)).map_err(|e| format!("integrity: leaf {name} ({}): {e}", rel.display()))?;
        if digest(&bytes) != d {
            return Err(format!("integrity: leaf {name} has digest {}, the root lists {d}", digest(&bytes)));
        }
        expected.push(rel);
        if kind == "component" {
            sizes.insert(d.to_string(), (bytes.len() as i64, kind.to_string()));
            continue;
        }
        let value = from_canonical(&bytes).map_err(|r| format!("integrity: leaf {name}: {}", r.0))?;
        if kind == "artifact" {
            if value.at(&["envelope", "identity"]).and_then(Value::as_str) != Some(name) {
                return Err(format!("integrity: leaf {name} declares another identity"));
            }
            if value.at(&["envelope", "kind"]).and_then(Value::as_str) != listed_kind {
                return Err(format!("integrity: leaf {name} declares another kind than the root lists"));
            }
            if name == claimed && value.at(&["envelope", "kind"]).and_then(Value::as_str) == Some("platform_profile") {
                profile = Some(value.clone());
            }
        }
        if kind == "projection" {
            projections.push(name.to_string());
        }
        if name == "store_index" && kind == "projection" {
            store_index = Some(bytes.clone());
        } else {
            sizes.insert(d.to_string(), (bytes.len() as i64, kind.to_string()));
        }
    }
    let mut present = Vec::new();
    files_under(dir, dir, &mut present).map_err(io)?;
    present.sort();
    expected.sort();
    if present != expected {
        let extra: Vec<String> = present.iter().filter(|p| !expected.contains(p)).map(|p| p.display().to_string()).collect();
        return Err(format!("totality: the folder holds files the root does not list: {}", extra.join(", ")));
    }
    let Some(profile) = profile else {
        return Err(format!("claimed profile: {claimed} is not a platform profile leaf of this snapshot"));
    };
    if let Some(si) = store_index {
        let entries = from_canonical(&si).map_err(|r| r.0)?;
        let recorded: BTreeMap<String, (i64, String)> = entries.list().iter().map(|e| (
            e.get("digest").and_then(Value::as_str).unwrap_or("").to_string(),
            (match e.get("size") { Some(Value::Int(n)) => *n, _ => -1 }, e.get("leaf_type").and_then(Value::as_str).unwrap_or("").to_string()),
        )).collect();
        if recorded != sizes {
            return Err("integrity: the store index disagrees with the leaves".into());
        }
    }
    let pending = against_profile(dir, claimed, &profile, &projections)?;
    let pending = if pending.is_empty() { String::new() } else { format!("; pending: {}", pending.join(", ")) };
    Ok(format!("accepted snapshot {id}: {} leaves, claims {claimed}{pending}", listed.len()))
}

/// Check the snapshot against what its claimed profile asks for. Every projection the profile
/// selects is present, and acceptance performs each check the profile's genesis discharge names.
/// Acceptance refuses a check it cannot perform. It returns the items the profile leaves pending.
fn against_profile(dir: &Path, claimed: &str, profile: &Value, projections: &[String]) -> Result<Vec<String>, String> {
    let selected = profile.at(&["declaration", "projections"]).map(|p| p.strs()).unwrap_or_default();
    // The artifact leaves are themselves the canonical form, and integrity checked each one.
    let missing: Vec<&str> = selected.into_iter().filter(|p| *p != "canonical_form" && !projections.iter().any(|x| x == p)).collect();
    if !missing.is_empty() {
        return Err(format!("claimed profile: {claimed} selects projections the snapshot lacks: {}", missing.join(", ")));
    }
    let discharge = profile.at(&["declaration", "genesis_discharge"]);
    for item in discharge.and_then(|d| d.get("discharged_by")).map(|x| x.strs()).unwrap_or_default() {
        match item {
            // Integrity recomputed every digest from the leaf bytes above.
            "integrity_recomputed_from_constituent_bytes" => {}
            "composition_conformance_rules_pass" => {
                let (_, all) = load(dir)?;
                let refused = crate::check::composition_holds(claimed, &all);
                if !refused.is_empty() {
                    return Err(format!("claimed profile: the composition rules refuse {} findings, first {}", refused.len(), refused[0]));
                }
            }
            other => return Err(format!("claimed profile: {claimed} names discharge {other}, which this acceptance cannot perform")),
        }
    }
    Ok(discharge.and_then(|d| d.get("pending")).map(|x| x.strs()).unwrap_or_default().into_iter().map(String::from).collect())
}

/// Every file under `dir`, as a path relative to `root`. Hidden files, whose names start with `.`,
/// are left out: they hold what an operating system or an editor keeps, and no leaf path starts
/// with `.` (SPECIFICATION.md §3.4).
fn files_under(root: &Path, dir: &Path, out: &mut Vec<std::path::PathBuf>) -> std::io::Result<()> {
    for e in std::fs::read_dir(dir)? {
        let path = e?.path();
        if path.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with('.')) {
            continue;
        }
        if path.is_dir() {
            files_under(root, &path, out)?;
        } else {
            out.push(path.strip_prefix(root).unwrap().to_path_buf());
        }
    }
    Ok(())
}

/// Print one leaf of a sealed snapshot, found by its name, after checking its digest against the
/// root. The output is indented for people; the bytes on disk stay canonical.
pub fn show(dir: &Path, name: &str) -> Result<String, String> {
    let root_bytes = std::fs::read(dir.join("root.json")).map_err(|e| format!("root.json: {e}"))?;
    let root = from_canonical(&root_bytes).map_err(|r| format!("root.json: {}", r.0))?;
    let leaf = root.get("leaves").map(Value::list).unwrap_or(&[]).iter()
        .find(|l| l.get("name").and_then(Value::as_str) == Some(name))
        .ok_or_else(|| format!("the snapshot lists no leaf named {name}"))?;
    let kind = leaf.get("type").and_then(Value::as_str).unwrap_or("");
    let d = leaf.get("digest").and_then(Value::as_str).unwrap_or("");
    let rel = leaf_path(kind, name, leaf.get("kind").and_then(Value::as_str)).map_err(|r| r.0)?;
    let bytes = std::fs::read(dir.join(&rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
    if digest(&bytes) != d {
        return Err(format!("{name} has digest {}, the root lists {d}", digest(&bytes)));
    }
    if kind == "component" {
        return Ok(format!("{name}: a component of {} bytes, digest {d}", bytes.len()));
    }
    let value = from_canonical(&bytes).map_err(|r| r.0)?;
    let mut out = format!("# {name}\n# {}  digest {d}\n", rel.display());
    indent(&value, 0, &mut out);
    out.push('\n');
    Ok(out)
}

fn indent(v: &Value, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth + 1);
    let close = "  ".repeat(depth);
    match v {
        Value::List(l) if !l.is_empty() => {
            out.push_str("[\n");
            for (n, x) in l.iter().enumerate() {
                out.push_str(&pad);
                indent(x, depth + 1, out);
                out.push_str(if n + 1 < l.len() { ",\n" } else { "\n" });
            }
            out.push_str(&close);
            out.push(']');
        }
        Value::Map(m) if !m.0.is_empty() => {
            let mut keys: Vec<&(String, Value)> = m.0.iter().collect();
            keys.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
            out.push_str("{\n");
            for (n, (k, x)) in keys.iter().enumerate() {
                out.push_str(&pad);
                out.push_str(&String::from_utf8(canonical(&Value::Str(k.clone())).unwrap_or_default()).unwrap_or_default());
                out.push_str(": ");
                indent(x, depth + 1, out);
                out.push_str(if n + 1 < keys.len() { ",\n" } else { "\n" });
            }
            out.push_str(&close);
            out.push('}');
        }
        other => out.push_str(&String::from_utf8(canonical(other).unwrap_or_else(|_| format!("{other:?}").into_bytes())).unwrap_or_default()),
    }
}

/// Read an accepted snapshot back: its claimed profile and every artifact it holds, by identity.
pub fn load(dir: &Path) -> Result<(String, Index), String> {
    let root = from_canonical(&std::fs::read(dir.join("root.json")).map_err(|e| e.to_string())?).map_err(|r| r.0)?;
    let claimed = root.get("claimed_profile").and_then(Value::as_str).unwrap_or("").to_string();
    let mut all = Index::default();
    for l in root.get("leaves").map(Value::list).unwrap_or(&[]) {
        if l.get("type").and_then(Value::as_str) != Some("artifact") {
            continue;
        }
        let name = l.get("name").and_then(Value::as_str).unwrap_or("");
        let rel = leaf_path("artifact", name, l.get("kind").and_then(Value::as_str)).map_err(|r| r.0)?;
        let value = from_canonical(&std::fs::read(dir.join(rel)).map_err(|e| e.to_string())?).map_err(|r| r.0)?;
        all.insert(name.to_string(), value);
    }
    Ok((claimed, all))
}
