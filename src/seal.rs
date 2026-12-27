//! Sealing and acceptance (SPECIFICATION.md §3 and §4 in `pgc-ri2-snapshot`).
//!
//! Sealing turns an admitted proposal into a snapshot: one leaf per artifact's canonical form, one
//! leaf per derived projection, and a root that describes the snapshot. The digest of the root's
//! bytes is the snapshot's identity. Acceptance trusts no recorded value: it recomputes every digest
//! from the bytes, and refuses the snapshot whole on the first mismatch (SN-8, SN-9).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use pgc_ri2_snapshot_format::{accept, canonical, digest, holders, leaf_path, Holder, listed, names, part_digest, shared, signature, unlisted, Map, Value, FORMAT, PARTS};

use crate::definitions;
use crate::fields::Index;

/// The operator key construction signs with, from `--sign`, and the public key acceptance trusts, from
/// `--trust`. With neither, construction finds each key at its fixed place beside the store.
pub static SIGN: OnceLock<PathBuf> = OnceLock::new();
pub static TRUST: OnceLock<String> = OnceLock::new();

/// The public key acceptance trusts for the snapshot in `dir`.
fn trusted(dir: &Path, claimed: &str) -> Result<String, String> {
    if let Some(t) = TRUST.get() {
        return Ok(t.clone());
    }
    match SIGN.get() {
        Some(key) => signature::public_of(key),
        None => signature::trusted_beside(dir, claimed),
    }
}

/// The key that signs what this seal adds to `store`. Construction alone reads it, and only to seal.
fn signing(store: &Path, profile: &str) -> Result<PathBuf, String> {
    let key = match SIGN.get() {
        Some(k) => k.clone(),
        None => signature::signer_key(store, profile)?,
    };
    if !key.is_file() {
        return Err(format!("{profile} asks for a signed snapshot, and {} holds no operator key: make one with construct --operator-key, or give --sign <operator key file>", key.display()));
    }
    Ok(key)
}

/// What construction admitted, ready to seal.

pub struct Admitted {
    pub all: Index,
    pub profile: String,
    pub vocabulary: String,
    pub proposal: String,
    /// The release the proposal builds, such as `address_book.0@local_unsigned.0` (D42).
    pub name: String,
    pub baseline: String,
    /// The name of the snapshot `baseline` identifies, or `none`.
    pub baseline_name: String,
    pub proposed_by: String,
    /// Each namespace the proposal changes that its baseline already holds. The baseline belongs to
    /// that system's chain, so the new snapshot becomes its one successor there (RP7).
    pub systems: Vec<String>,
    /// Each artifact the proposal changes or removes, as (identity, kind). Its parts are the parts
    /// this seal changes (D41).
    pub changed: Vec<(String, String)>,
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

/// The part each kind seals in, read from the kind vocabulary: its track (D41, D152). A federation's
/// kinds seal in the manifest part. A kind that runs produce seals nowhere, because nobody authors one.
fn parts_by_kind(a: &Admitted) -> Result<BTreeMap<String, &'static str>, String> {
    let vocab = a.all.get(&a.vocabulary).and_then(|v| v.get("declaration")).ok_or("the vocabulary is not admitted")?;
    let mut out = BTreeMap::new();
    for (kind, e) in definitions::entries(vocab) {
        let Some(track) = e.str_at(&["track"]) else { continue };
        let part = if e.str_at(&["road"]) == Some("federation") { pgc_ri2_snapshot_format::names::MANIFEST } else {
            PARTS.iter().find(|p| **p == track).copied().ok_or_else(|| format!("kind {kind} names no track"))?
        };
        out.insert(kind, part);
    }
    Ok(out)
}

/// The kinds that bind a capability to the component that realizes it (D41).
pub const BINDING_KINDS: [&str; 2] = ["platform_realization_binding", "domain_realization_binding"];

fn kind_of(b: &Value) -> String {
    b.at(&["envelope", "kind"]).and_then(Value::as_str).unwrap_or("").to_string()
}

/// The components the package binds in force, each as (leaf name, component digest). Each execution
/// realization binding, of the platform or of a domain, names its capability and the component's digest
/// (D41). A platform binding may name the runtime itself, and then the snapshot holds no component for it.
pub fn bound_components(all: &Index) -> Result<BTreeMap<String, String>, String> {
    let superseded: std::collections::BTreeSet<&str> = all.iter()
        .filter_map(|(_, b)| b.at(&["envelope", "governance", "supersedes"]).and_then(Value::as_str)).collect();
    let mut out: BTreeMap<String, String> = BTreeMap::new();
    for (_, b) in all.iter().filter(|(id, _)| !superseded.contains(id.as_str())) {
        let named = if BINDING_KINDS.contains(&kind_of(b).as_str()) {
            b.at(&["declaration", "capability"]).and_then(Value::as_str).zip(b.at(&["declaration", "component", "digest"]).and_then(Value::as_str))
        } else {
            None
        };
        if let Some((name, d)) = named {
            if let Some(other) = out.insert(name.to_string(), d.to_string()) {
                if other != d {
                    return Err(format!("{name} is bound to two components, {other} and {d}"));
                }
            }
        }
    }
    Ok(out)
}

/// Derive each projection the claimed profile selects, from the admitted artifacts alone. Return the
/// projection leaves and whether the profile selects the store index, which lists every other leaf.
fn projection_leaves(a: &Admitted) -> Result<(Vec<Leaf>, bool), String> {
    let mut leaves = Vec::new();
    let superseded: std::collections::BTreeSet<&str> = a.all.iter()
        .filter_map(|(_, b)| b.at(&["envelope", "governance", "supersedes"]).and_then(Value::as_str)).collect();
    let mut by_identity: BTreeMap<String, (String, String)> = BTreeMap::new();
    for (id, block) in a.all.iter().filter(|(id, _)| !superseded.contains(id.as_str())) {
        let bytes = canonical(block).map_err(|r| format!("{id} has no canonical form: {}", r.0))?;
        by_identity.insert(id.clone(), (kind_of(block), digest(&bytes)));
    }
    let profile = a.all.get(&a.profile).ok_or("the claimed profile is not admitted")?;
    let selected: Vec<String> = profile.at(&["declaration", "projections"]).map(|p| p.strs().into_iter().map(String::from).collect()).unwrap_or_default();
    let mut store_index = false;
    let in_force: std::collections::BTreeSet<String> = by_identity.keys().cloned().collect();
    let tokenized = if selected.iter().any(|p| p == "addresses" || p == "execution_plan") { Some(crate::plan::projections(&a.all, &in_force)?) } else { None };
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
                let defined = definitions::registry(vocab);
                // a kind that runs produce has no artifact, so the index leaves it out
                Value::List(definitions::entries(vocab).into_iter().filter(|(_, e)| e.get("track").is_some()).map(|(kind, e)| {
                    let ids: Vec<Value> = by_identity.iter().filter(|(_, (k, _))| *k == kind).map(|(i, _)| s(i)).collect();
                    let word = |k: &str| e.get(k).cloned().unwrap_or(s(""));
                    map(vec![("kind", s(&kind)), ("code", word("code")), ("road", word("road")), ("track", word("track")),
                        ("definition", s(defined.get(&kind).map(String::as_str).unwrap_or("pending"))), ("identities", Value::List(ids))])
                }).collect())
            }
            "addresses" => tokenized.as_ref().map(|t| t.0.clone()).ok_or("no tokenized projections")?,
            "execution_plan" => tokenized.as_ref().map(|t| t.1.clone()).ok_or("no tokenized projections")?,
            other => return Err(format!("the profile selects projection {other}, which construction cannot derive yet")),
        };
        let bytes = canonical(&value).map_err(|r| format!("projection {p} has no canonical form: {}", r.0))?;
        leaves.push(Leaf { name: p.clone(), kind: "projection", artifact_kind: None, bytes });
    }
    Ok((leaves, store_index))
}

/// Build every leaf and the root. Return the root bytes and the leaves. Each component the package
/// binds becomes a component leaf, its bytes read from `components/<digest>.wasm` and checked against
/// the digest its binding names (RP1).
fn build(a: &Admitted, components: Option<&Path>) -> Result<(Vec<u8>, Vec<Leaf>), String> {
    let mut leaves = Vec::new();
    for (name, d) in bound_components(&a.all)? {
        let dir = components.ok_or_else(|| format!("the package binds {name} to component {d}; give --components <dir> so the snapshot can hold it"))?;
        let bytes = std::fs::read(dir.join(format!("{d}.wasm"))).map_err(|_| format!("{name} is bound to component {d}, which {} lacks", dir.display()))?;
        if digest(&bytes) != d {
            return Err(format!("{name} is bound to component {d}, and the bytes under that name have digest {}", digest(&bytes)));
        }
        leaves.push(Leaf { name, kind: "component", artifact_kind: None, bytes });
    }
    // A superseded artifact stays a leaf, for the record and for inspection, and leaves every
    // projection execution reads (SU-7).
    let superseded_by: BTreeMap<String, String> = a.all.iter()
        .filter_map(|(id, b)| b.at(&["envelope", "governance", "supersedes"]).and_then(Value::as_str).map(|p| (p.to_string(), id.clone())))
        .collect();
    for (id, block) in a.all.iter() {
        let bytes = canonical(block).map_err(|r| format!("{id} has no canonical form: {}", r.0))?;
        leaves.push(Leaf { name: id.clone(), kind: "artifact", artifact_kind: Some(kind_of(block)), bytes });
    }
    let (projections, store_index) = projection_leaves(a)?;
    leaves.extend(projections);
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
    // Each artifact and component leaf sits in one part of one member: the member is the namespace
    // of its name, and the part is its kind's, or `binding` for a component. Projections cover the
    // whole snapshot, so the root lists them on their own (D41).
    let place = parts_by_kind(a)?;
    let entry = |l: &Leaf| -> Value {
        let mut e = vec![("type", s(l.kind)), ("name", s(&l.name)), ("digest", s(&digest(&l.bytes)))];
        if let Some(k) = &l.artifact_kind {
            e.push(("kind", s(k)));
        }
        if let Some(by) = superseded_by.get(&l.name) {
            e.push(("superseded_by", s(by)));
        }
        map(e)
    };
    let mut tree: BTreeMap<String, BTreeMap<usize, Vec<(String, String, Value)>>> = BTreeMap::new();
    let mut projections: Vec<(String, Value)> = Vec::new();
    for l in &leaves {
        if l.kind == "projection" {
            projections.push((l.name.clone(), entry(l)));
            continue;
        }
        let member = l.name.split_once("::").map(|(ns, _)| ns.to_string()).ok_or_else(|| format!("leaf {} names no namespace", l.name))?;
        let part = match &l.artifact_kind {
            Some(k) => *place.get(k).ok_or_else(|| format!("{} is of kind {k}, which the vocabulary does not place", l.name))?,
            None => "binding",
        };
        let at = PARTS.iter().position(|p| *p == part).unwrap();
        tree.entry(member).or_default().entry(at).or_default().push((l.kind.to_string(), l.name.clone(), entry(l)));
    }
    projections.sort_by(|x, y| x.0.cmp(&y.0));
    let mut members = Vec::new();
    for (member, parts) in tree {
        let mut ps = Vec::new();
        for (at, mut held) in parts {
            held.sort_by(|x, y| (&x.0, &x.1).cmp(&(&y.0, &y.1)));
            let leaves: Vec<Value> = held.into_iter().map(|h| h.2).collect();
            ps.push(map(vec![("part", s(PARTS[at])), ("digest", s(&part_digest(&leaves)?)), ("leaves", Value::List(leaves))]));
        }
        members.push(map(vec![("member", s(&member)), ("parts", Value::List(ps))]));
    }
    let mut seals: Vec<(String, usize)> = Vec::new();
    for (id, kind) in &a.changed {
        let member = id.split_once("::").map(|(ns, _)| ns.to_string()).unwrap_or_default();
        let part = place.get(kind).ok_or_else(|| format!("{id} is of kind {kind}, which the vocabulary does not place"))?;
        seals.push((member, PARTS.iter().position(|p| p == part).unwrap()));
    }
    seals.sort();
    seals.dedup();
    let root = map(vec![
        ("format", s(FORMAT)),
        ("name", s(&seal_name(a)?)),
        ("claimed_profile", s(&a.profile)),
        ("provenance", map(vec![
            ("proposal", s(&a.proposal)),
            ("baseline", s(&a.baseline)),
            ("baseline_name", s(&a.baseline_name)),
            ("proposed_by", s(&a.proposed_by)),
            ("seals", Value::List(seals.iter().map(|(m, at)| s(&format!("{m}.{}", PARTS[*at]))).collect())),
        ])),
        ("members", Value::List(members)),
        ("projections", Value::List(projections.into_iter().map(|p| p.1).collect())),
        ("integrity", map(vec![("value", s("sha256_of_these_root_bytes")), ("covers", Value::List(vec![s("this_root"), s("every_part_this_root_lists"), s("every_leaf_this_root_lists")]))])),
    ]);
    let root_bytes = canonical(&root).map_err(|r| format!("the root has no canonical form: {}", r.0))?;
    Ok((root_bytes, leaves))
}

/// A seal's name: its release, then the first part it changes (D42). A domain proposal changes one
/// part. A removal may reach a later part too, and the seal keeps the name of the first.
fn seal_name(a: &Admitted) -> Result<String, String> {
    let place = parts_by_kind(a)?;
    let first = a.changed.iter().filter_map(|(_, k)| place.get(k)).filter_map(|p| PARTS.iter().position(|x| x == p)).min()
        .ok_or("the proposal changes nothing, so its seal has no part to be named by")?;
    Ok(format!("{}:{}", a.name, PARTS[first]))
}

/// Seal into the folder the seal's name gives, under `<out>`, and bind the name to the identity in
/// the store's names index (D42). Write everything under a temporary name, then rename it, so a
/// failure leaves no partial snapshot (GC-6). A development name, one with a release number 0,
/// takes the new identity and replaces the old folder. Any other name binds one identity forever.
/// Return the identity.
pub fn seal(a: &Admitted, out: &Path, components: Option<&Path>) -> Result<String, String> {
    // A profile that asks for a signed snapshot has the operator sign every snapshot that claims it
    // (A-7, A-15). Refuse before sealing anything when no key is given.
    let signed = a.all.get(&a.profile).is_some_and(signature::required);
    let key = if signed { Some(signing(out, &a.profile)?) } else { None };
    let (root, leaves) = build(a, components)?;
    let id = digest(&root);
    let name = seal_name(a)?;
    let index = names::read_index(out)?;
    let target = out.join(names::folder(&name)?);
    // A development name takes the new identity, and its old folder goes only once nothing can
    // refuse the seal any more, just before the new folder takes its place.
    let replace = match index.get(&name) {
        Some(bound) if *bound != id && !names::development(&name)? => {
            return Err(format!("{name} is bound to {bound}, and a released name binds one identity forever (D42)"));
        }
        Some(bound) => *bound != id,
        None => false,
    };
    // A seal that took its baseline's name would replace the snapshot it builds on, and break the
    // chain every later seal reads its leaves through.
    if index.get(&name) == Some(&a.baseline) {
        return Err(format!("{name} names the baseline this proposal builds on, {}: a proposal removes an artifact in the lane that holds it (D42)", a.baseline));
    }
    one_head(a, out, &id)?;
    if !replace && target.exists() {
        names::bind(out, &name, &id)?;
        if let Some(k) = &key {
            signature::sign(&target, k)?;
        }
        accept(&target)?;
        return Ok(id);
    }
    let tmp = out.join(format!(".{id}.partial"));
    let io = |e: std::io::Error| e.to_string();
    if tmp.exists() {
        std::fs::remove_dir_all(&tmp).map_err(io)?;
    }
    // Each artifact and component is stored once (D43): in this system's folder under this
    // release's number, unless a release down the baseline chain already keeps the same bytes,
    // where every later seal reads it.
    let own = Holder::of_name(out, &name)?;
    let mut chain = vec![own.clone()];
    if let Ok(b) = names::locate(out, &a.baseline) {
        if b.join("root.json").is_file() {
            for h in holders(&b)? {
                if !chain.contains(&h) {
                    chain.push(h);
                }
            }
        }
    }
    let development = names::development(&name)?;
    let mut to_store = Vec::new();
    for l in &leaves {
        if !shared(l.kind) {
            let at = tmp.join(leaf_path(l.kind, &l.name, l.artifact_kind.as_deref(), own.release).map_err(|r| r.0)?);
            std::fs::create_dir_all(at.parent().unwrap()).map_err(io)?;
            std::fs::write(at, &l.bytes).map_err(io)?;
            continue;
        }
        let d = digest(&l.bytes);
        let mut kept = false;
        for h in &chain {
            kept |= std::fs::read(h.system.join(h.path(l.kind, &l.name, l.artifact_kind.as_deref())?)).is_ok_and(|b| digest(&b) == d);
        }
        if kept {
            continue;
        }
        let path = own.path(l.kind, &l.name, l.artifact_kind.as_deref())?;
        if own.system.join(&path).exists() && !development {
            return Err(format!("{name}: {} keeps another {} at {}, and a released name changes no stored leaf (D43)", own.system.display(), l.name, path.display()));
        }
        to_store.push((path, &l.bytes));
    }
    for (path, bytes) in to_store {
        let at = own.system.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).map_err(io)?;
        std::fs::write(at, bytes).map_err(io)?;
    }
    std::fs::write(tmp.join("root.json"), &root).map_err(io)?;
    if replace && target.exists() {
        std::fs::remove_dir_all(&target).map_err(io)?;
    }
    std::fs::create_dir_all(target.parent().unwrap()).map_err(io)?;
    std::fs::rename(&tmp, &target).map_err(io)?;
    // the store's lock guards the index, since another seal may bind its own name at the same time
    names::bind(out, &name, &id)?;
    // A development seal that replaced another leaves behind the leaves only the old seal listed.
    for stale in unlisted(&own)? {
        let at = own.system.join(stale);
        std::fs::remove_file(&at).map_err(io)?;
        // an artifact's folder that keeps no version any more goes with its last file
        if let Some(folder) = at.parent() {
            let _ = std::fs::remove_dir(folder);
        }
    }
    if let Some(k) = &key {
        signature::sign(&target, k)?;
    }
    Ok(id)
}

/// Seal a genesis in three steps, one part at a time: its policy, then its behavior on that, then its
/// binding (D41). Each step seals a snapshot that holds the parts sealed so far, and names the step
/// before it as its baseline. A part with nothing to seal seals nothing. Return the last identity.
pub fn seal_in_parts(a: &Admitted, out: &Path, components: Option<&Path>) -> Result<String, String> {
    let place = parts_by_kind(a)?;
    let mut baseline = a.baseline.clone();
    let mut baseline_name = a.baseline_name.clone();
    for (at, part) in PARTS.iter().enumerate() {
        let changed: Vec<(String, String)> = a.changed.iter().filter(|(_, k)| place.get(k) == Some(part)).cloned().collect();
        if changed.is_empty() {
            continue;
        }
        let mut all = Index::default();
        for (id, b) in a.all.iter() {
            let p = place.get(&kind_of(b)).ok_or_else(|| format!("{id} is of kind {}, which the vocabulary does not place", kind_of(b)))?;
            if PARTS.iter().position(|x| x == p).unwrap() <= at {
                all.insert(id.clone(), b.clone());
            }
        }
        let mut systems: Vec<String> = if baseline == "none" { Vec::new() } else { changed.iter().filter_map(|(i, _)| i.split_once("::").map(|(ns, _)| ns.to_string())).collect() };
        systems.sort();
        systems.dedup();
        let step = Admitted { all, profile: a.profile.clone(), vocabulary: a.vocabulary.clone(), proposal: a.proposal.clone(), name: a.name.clone(),
                              baseline: baseline.clone(), baseline_name: baseline_name.clone(), proposed_by: a.proposed_by.clone(), systems, changed };
        let id = seal(&step, out, components)?;
        println!("sealed the {part} part: snapshot {id} as {}:{part}", a.name);
        baseline = id;
        baseline_name = format!("{}:{part}", a.name);
    }
    Ok(baseline)
}

/// Each system has one head (RP7). A snapshot that already holds a system's artifacts has at most
/// one successor in that system's chain. Refuse a second, different successor before sealing
/// anything: it would fork the chain. Sealing the same successor again changes nothing. A first
/// seal on another system's snapshot, such as a domain's policy on the genesis, starts a chain. The
/// store keeps no record of successors: each root names its baseline and the systems it sealed, and
/// the names index lists every root.
fn one_head(a: &Admitted, out: &Path, id: &str) -> Result<(), String> {
    if a.systems.is_empty() {
        return Ok(());
    }
    for (name, other) in names::read_index(out)? {
        if other == id {
            continue;
        }
        let Ok(bytes) = names::folder(&name).and_then(|f| std::fs::read(out.join(f).join("root.json")).map_err(|e| e.to_string())) else {
            continue;
        };
        let root = pgc_ri2_snapshot_format::from_canonical(&bytes).map_err(|r| format!("{name}: {}", r.0))?;
        if root.at(&["provenance", "baseline"]).and_then(Value::as_str) != Some(a.baseline.as_str()) {
            continue;
        }
        let sealed: Vec<String> = root.at(&["provenance", "seals"]).map(|v| v.strs().into_iter().filter_map(|s| s.split_once('.').map(|(m, _)| m.to_string())).collect()).unwrap_or_default();
        if let Some(system) = a.systems.iter().find(|s| sealed.contains(s)) {
            return Err(format!("a second head: snapshot {} already leads to {other} ({name}) in the chain of {system}, and each system has one head (RP7)", a.baseline));
        }
    }
    Ok(())
}

/// Check a sealed snapshot (SN-8): checks 1 to 5 of SPECIFICATION.md §4 come from the format
/// crate, and check 6 runs here, where the rule evaluator lives. Refuse it whole at the first
/// failure (SN-9). Return a one-line summary.
pub fn accept(dir: &Path) -> Result<String, String> {
    let c = accept::check(dir)?;
    let pending = against_profile(dir, &c.claimed, &c.profile, &c.projections)?;
    components_held(dir)?;
    projections_rederived(dir, &c.claimed)?;
    // The operator signed the snapshot's identity, and the key that signed it is the one the verifier
    // trusts (A-7, A-15). The signature comes last, so a snapshot whose own content breaks a rule
    // says which rule, whoever signed it.
    if signature::required(&c.profile) {
        signature::verify(dir, &trusted(dir, &c.claimed)?)?;
    }
    let pending = if pending.is_empty() { String::new() } else { format!("; pending: {}", pending.join(", ")) };
    Ok(format!("accepted snapshot {}: {} leaves, claims {}{pending}", c.identity, c.leaves, c.claimed))
}

/// Each projection leaf equals the projection derived again from the artifact leaves. The source
/// governs, so an edited projection is refused even when the root lists its new digest (PJ-8, PJ-9).
fn projections_rederived(dir: &Path, claimed: &str) -> Result<(), String> {
    let (_, all) = load(dir)?;
    let vocabulary = all.get(claimed).and_then(|p| p.at(&["declaration", "refers_to", "kind_vocabulary"])).and_then(Value::as_str)
        .ok_or_else(|| format!("projections: {claimed} names no kind vocabulary"))?.to_string();
    let a = Admitted { all, profile: claimed.to_string(), vocabulary, proposal: String::new(), name: String::new(), baseline: String::new(), baseline_name: String::new(), proposed_by: String::new(), systems: Vec::new(), changed: Vec::new() };
    let (derived, _) = projection_leaves(&a)?;
    for l in derived {
        let held = accept::leaf(dir, &l.name).map_err(|e| format!("projections: {e}"))?;
        if held.bytes != l.bytes {
            return Err(format!("projections: the {} leaf differs from the projection its artifact leaves give", l.name));
        }
    }
    Ok(())
}

/// Every component the snapshot binds in force is a component leaf whose digest is the bound
/// component's, so the runtime loads components only from the accepted snapshot (RP1, RP2).
fn components_held(dir: &Path) -> Result<(), String> {
    let (_, all) = load(dir)?;
    // A platform side effect's component leaf shares its name with its artifact leaf, so the root is
    // read by type and name together.
    let root = pgc_ri2_snapshot_format::from_canonical(&std::fs::read(dir.join("root.json")).map_err(|e| e.to_string())?).map_err(|r| r.0)?;
    let held: BTreeMap<String, String> = listed(&root)?.iter()
        .filter(|l| l.get("type").and_then(Value::as_str) == Some("component"))
        .map(|l| (l.get("name").and_then(Value::as_str).unwrap_or("").to_string(), l.get("digest").and_then(Value::as_str).unwrap_or("").to_string()))
        .collect();
    for (name, d) in bound_components(&all)? {
        match held.get(&name) {
            None => return Err(format!("components: {name} is bound to component {d}, and the snapshot holds no component leaf for it")),
            Some(h) if *h != d => return Err(format!("components: {name} is bound to component {d}, and its component leaf holds {h}")),
            _ => {}
        }
    }
    Ok(())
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
            // `accept` verifies the signature last
            signature::DISCHARGE => {}
            "composition_conformance_rules_pass" => {
                let (_, all) = load(dir)?;
                let refused = crate::check::composition_holds(claimed, &all, named_part(dir)?);
                if !refused.is_empty() {
                    return Err(format!("claimed profile: the composition rules refuse {} findings, first {}", refused.len(), refused[0]));
                }
            }
            other => return Err(format!("claimed profile: {claimed} names discharge {other}, which this acceptance cannot perform")),
        }
    }
    Ok(discharge.and_then(|d| d.get("pending")).map(|x| x.strs()).unwrap_or_default().into_iter().map(String::from).collect())
}

/// The rank of the part a sealed snapshot's name ends in.
fn named_part(dir: &Path) -> Result<usize, String> {
    let root = pgc_ri2_snapshot_format::from_canonical(&std::fs::read(dir.join("root.json")).map_err(|e| e.to_string())?).map_err(|r| r.0)?;
    let part = root.str_at(&["name"]).and_then(|n| n.rsplit(':').next()).unwrap_or("");
    Ok(PARTS.iter().position(|p| *p == part).unwrap_or(definitions::WHOLE).min(definitions::WHOLE))
}

/// Read an accepted snapshot back: its claimed profile and every artifact it holds, by identity.
pub fn load(dir: &Path) -> Result<(String, Index), String> {
    let c = accept::check(dir)?;
    let mut all = Index::default();
    for (id, value) in accept::artifacts(dir)? {
        all.insert(id, value);
    }
    Ok((c.claimed, all))
}
