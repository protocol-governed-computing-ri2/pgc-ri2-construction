//! `construct <proposal.yaml> --evidence <dir> [--snapshots <dir>] [--seal <dir> [--components <dir>]]`:
//! admit or refuse a proposal, and seal the admitted set into a snapshot. Sealing reads each component
//! the package binds from `--components`, named by its digest, and keeps it as a component leaf. Every determination leaves a record (AI-14):
//! construction writes it into the evidence folder, named by its digest, and refuses to judge a
//! proposal without that folder. It never reads the folder (AI-15). A proposal against a baseline needs `--snapshots`, where
//! construction finds the baseline by its identity.
//! `construct --accept <snapshot-dir> [--trust <public key file>]`: check a sealed snapshot before
//! anything runs against it.
//! `construct --operator-key <folder> <platform>`: give a platform its operator key, for the store
//! `<folder>/snapshots`: the private key in `<folder>/signer/<platform>.key`, and the public key every
//! node trusts in `<folder>/data/keys/<platform>.pub`. A key that exists stays.
//!
//! A profile whose genesis discharge names a signed manifest (A-7, A-15) has construction sign each
//! snapshot that claims it, and verify each one it accepts. Construction finds both keys at their
//! fixed places beside the store. `--sign <operator key file>` and `--trust <public key file>` name
//! others. The signature sits
//! beside the snapshot, in `<store>/signatures/<identity>.json` (SPECIFICATION.md §5).
//! `--person-key` makes the key of somebody who approves changes, and `--sign-statement` signs one statement with
//! it. Anyone checks the signature with the public key alone.
//! The inspector (`inspect` in `pgc-ri2-snapshot`) reads a sealed snapshot for tools and people.
//!
//! Construction reads only the files the proposal lists, so nothing enters by discovery (GC-4).
//! It establishes the closure first, and refuses the whole proposal when any part of the closure is
//! refused (SM-4). For each refusal it names the condition, then the constitution row whose
//! `refuses_when` holds that condition. A condition no row names is reported as a gap. It seals only a
//! proposal it admits whole.

mod check;
mod conditions;
mod definitions;
mod fields;
mod plan;
mod record;
mod seal;
mod value;
mod yaml;

use pgc_ri2_snapshot_format::signature;
use std::path::Path;

const USAGE: &str = "usage: construct <proposal.yaml> --evidence <dir> [--snapshots <dir>] [--seal <dir> [--components <dir>]] [--sign <key file>] [--trust <public key file>]\n       construct --accept <snapshot-dir> [--trust <public key file>]\n       construct --operator-key <folder> <platform>\n       construct --person-key <new key file>\n       construct --public-key <key file>\n       construct --sign-statement <key file> <statement>\n       construct --check-statement <public key> <signature> <statement>";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let a: Vec<&str> = args.iter().map(String::as_str).collect();
    let code = match a.as_slice() {
        ["--operator-key", folder, platform] => match signature::operator_key(Path::new(folder), platform) {
            Ok(public) => {
                println!("operator key {folder}/signer/{platform}.key, public key {public}");
                0
            }
            Err(why) => {
                println!("refused: {why}");
                1
            }
        },
        ["--person-key", file] => say(signature::person_key(Path::new(file))),
        ["--public-key", file] => say(signature::public_of(Path::new(file))),
        ["--sign-statement", file, statement] => say(signature::sign_statement(Path::new(file), statement)),
        ["--check-statement", key, signed, statement] => say(signature::check_statement(key, signed, statement).map(|()| "the signature holds".into())),
        ["--accept", dir, "--trust", file] if trust(file) => accept(dir),
        ["--accept", dir] => accept(dir),
        [proposal, rest @ ..] if !proposal.starts_with("--") => match options(rest) {
            Some((snapshots, seal_to, evidence, components)) => construct(Path::new(proposal), snapshots, seal_to, evidence, components),
            None => usage(),
        },
        _ => usage(),
    };
    std::process::exit(code);
}

/// Print what a person's key gave, or why it gave nothing.
fn say(said: Result<String, String>) -> i32 {
    match said {
        Ok(text) => {
            println!("{text}");
            0
        }
        Err(why) => {
            println!("refused: {why}");
            1
        }
    }
}

/// Trust the public key a file holds. Report a file that holds none.
fn trust(file: &str) -> bool {
    match signature::read_public(Path::new(file)) {
        Ok(k) => seal::TRUST.set(k).is_ok(),
        Err(why) => {
            println!("refused: {why}");
            std::process::exit(1);
        }
    }
}

fn accept(dir: &str) -> i32 {
    match seal::accept(Path::new(dir)) {
        Ok(summary) => {
            println!("{summary}");
            0
        }
        Err(why) => {
            println!("refused: {why}");
            1
        }
    }
}

fn usage() -> i32 {
    eprintln!("{USAGE}");
    2
}

/// `--snapshots <dir>`, `--seal <dir>`, `--evidence <dir>`, `--components <dir>`, `--sign <key file>`
/// and `--trust <public key file>`, each at most once, in any order.
type Options<'a> = (Option<&'a Path>, Option<&'a Path>, Option<&'a Path>, Option<&'a Path>);
fn options<'a>(rest: &[&'a str]) -> Option<Options<'a>> {
    let (mut snapshots, mut seal_to, mut evidence, mut components) = (None, None, None, None);
    let mut it = rest.iter();
    while let Some(flag) = it.next() {
        let value = Path::new(*it.next()?);
        match *flag {
            "--snapshots" if snapshots.is_none() => snapshots = Some(value),
            "--seal" if seal_to.is_none() => seal_to = Some(value),
            "--evidence" if evidence.is_none() => evidence = Some(value),
            "--components" if components.is_none() => components = Some(value),
            "--sign" if seal::SIGN.get().is_none() => seal::SIGN.set(value.to_path_buf()).ok()?,
            "--trust" if seal::TRUST.get().is_none() => {
                trust(value.to_str()?);
            }
            _ => return None,
        }
    }
    Some((snapshots, seal_to, evidence, components))
}

fn construct(proposal: &Path, snapshots: Option<&Path>, seal_to: Option<&Path>, evidence: Option<&Path>, components: Option<&Path>) -> i32 {
    let Some(dir) = evidence else {
        println!("refused: give --evidence <dir>. Every determination leaves a record (AI-14)");
        return 1;
    };
    let mut det = record::Determination::default();
    let (code, state) = judge_and_seal(proposal, snapshots, seal_to, components, &mut det);
    match det.write(dir, code, &state) {
        Ok(id) => {
            println!("recorded {id}");
            code
        }
        Err(why) => {
            println!("refused: no record: {why}");
            1
        }
    }
}

/// Judge the proposal and seal what construction admits. Return the exit code and what the
/// consequence permitted, for the record.
fn judge_and_seal(proposal: &Path, snapshots: Option<&Path>, seal_to: Option<&Path>, components: Option<&Path>, det: &mut record::Determination) -> (i32, String) {
    let (code, admitted) = check::run(proposal, snapshots, det);
    let Some(out) = seal_to else {
        let state = if code == 0 { "admitted_unsealed" } else { "nothing_proceeded" };
        return (code, state.to_string());
    };
    match admitted {
        // A genesis seals its parts one at a time; a change seals one snapshot (D41).
        Some(admitted) if code == 0 => match if admitted.baseline == "none" { seal::seal_in_parts(&admitted, out, components) } else { seal::seal(&admitted, out, components) } {
            Ok(id) => {
                println!("\nsealed snapshot {id}");
                if let Ok((_, name, _)) = pgc_ri2_snapshot_format::names::placed(&locate(out, &id)) {
                    println!("named {name}");
                }
                (0, format!("sealed:{id}"))
            }
            Err(why) => {
                println!("\nsealing refused: {why}");
                (1, "nothing_proceeded".to_string())
            }
        },
        _ => {
            println!("\nnothing sealed: construction refused the proposal");
            (code, "nothing_proceeded".to_string())
        }
    }
}

/// The folder of a sealed snapshot in a store, by its identity.
fn locate(store: &Path, id: &str) -> std::path::PathBuf {
    pgc_ri2_snapshot_format::names::locate(store, id).unwrap_or_else(|_| store.join(id))
}
