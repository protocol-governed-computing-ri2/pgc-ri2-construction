# pgc-ri2-construction

The machine side of RI-2 that decides what may exist. Construction reads a proposal, establishes
the closure that judges it, and admits or refuses each candidate. It seals an admitted proposal
into a snapshot, and accepts a snapshot only after recomputing every digest from its bytes and
running the composition rules again over its leaves.
`pgc-ri2-snapshot/SPECIFICATION.md` fixes the snapshot's bytes. The inspector in that repository
reads a sealed snapshot for tools and people.

## What it reads

A proposal lists a closure (the claimed profile and every policy artifact) and the candidates it
judges. Each entry names an identity, a file and the SHA-256 of the file's bytes. Construction reads
only those files.

## Where its rules come from

Construction holds no rule of its own. The claimed profile names the kind vocabulary. One
constitution defines the machine block. Each kind contract defines its declarations. Each
constitution row names, in `refuses_when`, the condition it refuses. Construction finds each
condition and names the row that refuses it, as `<constitution>#<requirement>`. A condition that no
row names is reported as a gap.

## Run it

```sh
cargo build --release
target/release/construct <proposal.yaml> --evidence ../evidence                        # admit or refuse, and record it
target/release/construct <proposal.yaml> --evidence ../evidence --seal ../snapshots     # and seal what it admits
target/release/construct <change.yaml> --evidence ../evidence --snapshots ../snapshots --seal ../snapshots   # against a baseline
target/release/construct --accept ../snapshots/<identity>                               # check a sealed snapshot
```

Each exits with status 0 on success, and 1 when it refuses anything or finds a gap. Each leaf's
file sits in its kind's folder and is named after its identity, such as
`artifacts/platform/PLACEMENT/PBPL_LOCAL_UNSIGNED_V0.json`. The registry files the `.md` it came from
under the same kind folder and stem. `--show` checks a leaf's digest and prints it indented;
the bytes on disk stay canonical. Construction
seals only a proposal it admits whole, and sealing the same proposal twice gives the same identity.

## A change against a baseline

A proposal that names `baseline: <identity>` changes a sealed snapshot. Construction finds that
snapshot in `--snapshots`, accepts it first, and judges the change under its admitted policy: the
governance in force. The proposal lists no policy, claims the baseline's profile, and lists only
what changes. A changed artifact takes a new identity whose envelope `supersedes` the old one.
Construction refuses:

- an artifact the baseline already holds, unchanged (IDENTITY_UNIQUE) or changed (AMENDMENT_KEEPS_SEMANTICS);
- a new version that declares exactly what it replaces (VERSION_FOLLOWS_MEANING);
- anything that still names a superseded artifact (REFERENTIAL_CLOSURE);
- a policy artifact. Policy change after genesis needs its own gate, still to be designed.

The successor snapshot keeps each superseded artifact as a leaf marked `superseded_by`, and leaves
it out of every projection. From `pgc-ri2-transformation`, `python3 -I tools/tests/baseline_cases.py
../pgc-ri2-construction/target/release/construct` runs these cases.

## Construction records

With `--evidence <dir>`, construction writes one determination record per proposal, as canonical
JSON named by its digest (Architecture §10). The record holds exactly the fields
`platform::PPCN_EVIDENCE_V0` defines, in its two classes. Its `subject_ref` is the proposal's
digest, and its `governing_ref` is the claimed profile. Its results mark each row of the
closure's constitutions as holding or violated, and name each violation as `<artifact>#<condition>@<path>`. A
refusal gets as full a record as an admission. `tools/checker/parity.py` checks each case's record against
that definition.

## Acceptance against the claimed profile

Acceptance checks what the claimed profile requires (`SPECIFICATION.md` §4.6). It runs the
composition rules again over the leaves, so a snapshot whose digests all agree still fails when an
artifact breaks a rule. From `pgc-ri2-transformation`, `python3 -I tools/tests/acceptance_cases.py
../pgc-ri2-construction/target/release/construct` forges such snapshots and checks each refusal.

## Agreement with the reference checker

`tools/checker/check_lanes.py` in `pgc-ri2-transformation` reads the same rules for genesis proposals. The
two readers must give the same report for every genesis proposal (TR-24). The checker refuses a
proposal that names a baseline. From `pgc-ri2-transformation`:

```sh
python3 -I tools/checker/parity.py ../pgc-ri2-construction/target/release/construct
```

## Dependencies

`sha2` computes the SHA-256 that each proposal entry carries (GC-4). The crate `pgc-ri2-snapshot-format`, from
`pgc-ri2-snapshot` by path, supplies the value model, the canonical form, the digest that sealing
writes, and acceptance checks 1 to 5. The YAML
subset reader is written here, so construction accepts exactly the syntax the checker accepts and
refuses everything else.
