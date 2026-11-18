//! `construct <proposal.yaml> [--seal <out-dir>]`: admit or refuse a proposal's closure and
//! candidates, and seal the admitted set into a snapshot.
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

const USAGE: &str = "usage: construct <proposal.yaml> [--seal <out-dir>]\n       construct --accept <snapshot-dir>\n       construct --show <snapshot-dir> <name>";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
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
        [proposal] => check::run(Path::new(proposal)).0,
        [proposal, "--seal", out] => match check::run(Path::new(proposal)) {
            (0, Some(admitted)) => match seal::seal(&admitted, Path::new(out)) {
                Ok(id) => {
                    println!("\nsealed snapshot {id}");
                    0
                }
                Err(why) => {
                    println!("\nsealing refused: {why}");
                    1
                }
            },
            (code, _) => {
                println!("\nnothing sealed: construction refused the proposal");
                code
            }
        },
        _ => {
            eprintln!("{USAGE}");
            2
        }
    };
    std::process::exit(code);
}
