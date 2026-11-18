# pgc-ri2-construction

The machine side of RI-2 that decides what may exist. Construction reads a proposal, establishes
the closure that judges it, and admits or refuses each candidate. Later steps add sealing and
acceptance.

## What it reads

A proposal lists a closure (the claimed profile and every policy artifact) and the candidates it
judges. Each entry names an identity, a file and the SHA-256 of the file's bytes. Construction reads
only those files.

## Where its rules come from

Construction holds no rule of its own. The claimed profile names the kind vocabulary. One
constitution defines the machine block. Each kind contract defines its declarations. Each invariant
names, in `refuses_when`, the condition it refuses. Construction finds each condition and names the
invariant that refuses it. A condition that no invariant names is reported as a gap.

## Run it

```sh
cargo build --release
target/release/construct <proposal.yaml>
```

It exits with status 0 when it admits everything, and 1 when it refuses anything or finds a gap.

## Agreement with the reference checker

`tools/check_lanes.py` in `pgc-ri2-transformation` reads the same rules. The two readers must give
the same report for every proposal (TR-24). From `pgc-ri2-transformation`:

```sh
python3 -I tools/parity.py ../pgc-ri2-construction/target/release/construct
```

## Dependencies

One crate, `sha2`, computes the SHA-256 that each proposal entry carries (GC-4). The YAML subset
reader is written here, so construction accepts exactly the syntax the checker accepts and refuses
everything else.
