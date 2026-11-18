//! `construct <proposal.yaml>`: admit or refuse a proposal's closure and candidates.
//!
//! Construction reads only the files the proposal lists, so nothing enters by discovery (GC-4).
//! It establishes the closure first, and refuses the whole proposal when any part of the closure is
//! refused (SM-4). For each refusal it names the condition, then the invariant whose `refuses_when`
//! holds that condition. A condition no invariant names is reported as a gap.

mod check;
mod fields;
mod value;
mod yaml;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: construct <proposal.yaml>");
        std::process::exit(2);
    }
    std::process::exit(check::run(std::path::Path::new(&args[1])));
}
