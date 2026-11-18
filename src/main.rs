//! `construct <proposal.yaml> [--snapshots <dir>] [--seal <dir>]`: admit or refuse a proposal, and
//! seal the admitted set into a snapshot. A proposal against a baseline needs `--snapshots`, where
//! construction finds the baseline by its identity.
//! `construct --accept <snapshot-dir>`: check a sealed snapshot before anything runs against it.
//! `construct --show <snapshot-dir> <name>`: print one leaf, found by its name, indented for people.
//!
//! Construction reads only the files the proposal lists, so nothing enters by discovery (GC-4).
//! It establishes the closure first, and refuses the whole proposal when any part of the closure is
//! refused (SM-4). For each refusal it names the condition, then the invariant whose `refuses_when`
//! holds that condition. A condition no invariant names is reported as a gap. It seals only a
//! proposal it admits whole.

mod check;
mod fields;
mod seal;
mod value;
mod yaml;

use std::path::Path;

const USAGE: &str = "usage: construct <proposal.yaml> [--snapshots <dir>] [--seal <dir>]\n       construct --accept <snapshot-dir>\n       construct --show <snapshot-dir> <name>";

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
        ["--show", dir, name] => match seal::show(Path::new(dir), name) {
            Ok(text) => {
                print!("{text}");
                0
            }
            Err(why) => {
                println!("refused: {why}");
                1
            }
        },
        [proposal, rest @ ..] if !proposal.starts_with("--") => match options(rest) {
            Some((snapshots, seal_to)) => construct(Path::new(proposal), snapshots, seal_to),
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

/// `--snapshots <dir>` and `--seal <dir>`, each at most once, in any order.
fn options<'a>(rest: &[&'a str]) -> Option<(Option<&'a Path>, Option<&'a Path>)> {
    let (mut snapshots, mut seal_to) = (None, None);
    let mut it = rest.iter();
    while let Some(flag) = it.next() {
        let value = Path::new(*it.next()?);
        match *flag {
            "--snapshots" if snapshots.is_none() => snapshots = Some(value),
            "--seal" if seal_to.is_none() => seal_to = Some(value),
            _ => return None,
        }
    }
    Some((snapshots, seal_to))
}

fn construct(proposal: &Path, snapshots: Option<&Path>, seal_to: Option<&Path>) -> i32 {
    let (code, admitted) = check::run(proposal, snapshots);
    let Some(out) = seal_to else { return code };
    match admitted {
        Some(admitted) if code == 0 => match seal::seal(&admitted, out) {
            Ok(id) => {
                println!("\nsealed snapshot {id}");
                0
            }
            Err(why) => {
                println!("\nsealing refused: {why}");
                1
            }
        },
        _ => {
            println!("\nnothing sealed: construction refused the proposal");
            code
        }
    }
}
