//! `construct <proposal.yaml> --evidence <dir> [--snapshots <dir>] [--seal <dir> [--modules <dir>]]`:
//! admit or refuse a proposal, and seal the admitted set into a snapshot. Sealing reads each module
//! the package binds from `--modules`, named by its digest, and keeps it as a component leaf. Every determination leaves a record (AI-14):
//! construction writes it into the evidence folder, named by its digest, and refuses to judge a
//! proposal without that folder. It never reads the folder (AI-15). A proposal against a baseline needs `--snapshots`, where
//! construction finds the baseline by its identity.
//! `construct --accept <snapshot-dir>`: check a sealed snapshot before anything runs against it.
//! The inspector (`inspect` in `pgc-ri2-snapshot`) reads a sealed snapshot for tools and people.
//!
//! Construction reads only the files the proposal lists, so nothing enters by discovery (GC-4).
//! It establishes the closure first, and refuses the whole proposal when any part of the closure is
//! refused (SM-4). For each refusal it names the condition, then the constitution row whose
//! `refuses_when` holds that condition. A condition no row names is reported as a gap. It seals only a
//! proposal it admits whole.

mod check;
mod conditions;
mod fields;
mod plan;
mod record;
mod seal;
mod value;
mod yaml;

use std::path::Path;

const USAGE: &str = "usage: construct <proposal.yaml> --evidence <dir> [--snapshots <dir>] [--seal <dir> [--modules <dir>]]\n       construct --accept <snapshot-dir>";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let a: Vec<&str> = args.iter().map(String::as_str).collect();
    let code = match a.as_slice() {
        ["--accept", dir] => match seal::accept(Path::new(dir)) {
            Ok(summary) => {
                println!("{summary}");
                0
            }
            Err(why) => {
                println!("refused: {why}");
                1
            }
        },
        [proposal, rest @ ..] if !proposal.starts_with("--") => match options(rest) {
            Some((snapshots, seal_to, evidence, modules)) => construct(Path::new(proposal), snapshots, seal_to, evidence, modules),
            None => usage(),
        },
        _ => usage(),
    };
    std::process::exit(code);
}

fn usage() -> i32 {
    eprintln!("{USAGE}");
    2
}

/// `--snapshots <dir>`, `--seal <dir>`, `--evidence <dir>` and `--modules <dir>`, each at most once,
/// in any order.
type Options<'a> = (Option<&'a Path>, Option<&'a Path>, Option<&'a Path>, Option<&'a Path>);
fn options<'a>(rest: &[&'a str]) -> Option<Options<'a>> {
    let (mut snapshots, mut seal_to, mut evidence, mut modules) = (None, None, None, None);
    let mut it = rest.iter();
    while let Some(flag) = it.next() {
        let value = Path::new(*it.next()?);
        match *flag {
            "--snapshots" if snapshots.is_none() => snapshots = Some(value),
            "--seal" if seal_to.is_none() => seal_to = Some(value),
            "--evidence" if evidence.is_none() => evidence = Some(value),
            "--modules" if modules.is_none() => modules = Some(value),
            _ => return None,
        }
    }
    Some((snapshots, seal_to, evidence, modules))
}

fn construct(proposal: &Path, snapshots: Option<&Path>, seal_to: Option<&Path>, evidence: Option<&Path>, modules: Option<&Path>) -> i32 {
    let Some(dir) = evidence else {
        println!("refused: give --evidence <dir>. Every determination leaves a record (AI-14)");
        return 1;
    };
    let mut det = record::Determination::default();
    let (code, state) = judge_and_seal(proposal, snapshots, seal_to, modules, &mut det);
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
fn judge_and_seal(proposal: &Path, snapshots: Option<&Path>, seal_to: Option<&Path>, modules: Option<&Path>, det: &mut record::Determination) -> (i32, String) {
    let (code, admitted) = check::run(proposal, snapshots, det);
    let Some(out) = seal_to else {
        let state = if code == 0 { "admitted_unsealed" } else { "nothing_proceeded" };
        return (code, state.to_string());
    };
    match admitted {
        Some(admitted) if code == 0 => match seal::seal(&admitted, out, modules) {
            Ok(id) => {
                println!("\nsealed snapshot {id}");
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
