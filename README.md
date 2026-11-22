# pgc-ri2-construction

**RI-2 — construction** (binary: `construct`).

Reads a proposal, establishes the closure that judges it, and admits or refuses each candidate. It
seals an admitted proposal into a snapshot with a content-derived identity, and accepts a sealed
snapshot only after recomputing every digest and running the composition rules again.
[ARCHITECTURE.md](ARCHITECTURE.md) describes what this repository owns.

> Construction holds no rule of its own. Every rule it applies comes from the artifacts in the
> closure, and every refusal names the constitution row behind it.

```
proposal → construct → admitted · refused → seal → snapshots/<identity> → accept
                    └→ evidence/<digest>.json, for every proposal
```

## Build

```sh
cargo build --release
cargo test
```

## Use

```sh
target/release/construct <proposal.yaml> --evidence ../evidence
target/release/construct <proposal.yaml> --evidence ../evidence --seal ../snapshots
target/release/construct <change.yaml> --evidence ../evidence --snapshots ../snapshots --seal ../snapshots
target/release/construct --accept ../snapshots/<identity>
```

| Command | Does |
|---|---|
| `<proposal>` | Admits or refuses the proposal, and writes its record |
| `--seal <dir>` | Also seals what it admits, into `<dir>/<identity>/` |
| `--snapshots <dir>` | Finds the baseline a change names, and accepts it first |
| `--accept <snapshot>` | Checks a sealed snapshot before anything runs against it |

Each exits 0 on success, and 1 when it refuses anything or finds a gap. Construction refuses to
judge a proposal without `--evidence`.

## What it reads

A proposal lists the closure (the claimed profile and every policy artifact) and the candidates it
judges. Each entry names an identity, a file and the SHA-256 of the file's bytes. Construction reads
only those files, and refuses a file whose bytes differ from its digest.

## What it produces

| Product | Where | Holds |
|---|---|---|
| Snapshot | `snapshots/<identity>/` | `root.json`, one leaf per artifact under `artifacts/<namespace>/<KIND>/<NAME>.json`, and the projections, including `addresses` and `execution_plan` |
| Record | `evidence/<digest>.json` | One determination record per proposal, in the shape `platform::PPCN_EVIDENCE_V0` defines |

`pgc-ri2-snapshot/SPECIFICATION.md` fixes the snapshot's bytes. Sealing the same proposal twice
gives the same identity, so nobody commits a snapshot: anyone can rebuild it from the proposal.

## A change against a baseline

A proposal that names `baseline: <identity>` changes a sealed snapshot. It lists no policy, claims
the baseline's profile, and lists only what changes. Construction refuses:

- an artifact the baseline already holds, unchanged or changed;
- a new version that does not declare exactly what it replaces;
- anything that still names a superseded artifact;
- a policy artifact.

The successor snapshot keeps each superseded artifact as a leaf marked `superseded_by`, and leaves
it out of every projection.

## Agreement with the reference checker

`tools/checker/check_lanes.py` in `pgc-ri2-transformation` reads the same rules for genesis
proposals. The two readers must give the same report for every genesis proposal and every planted
defect. From a platform folder:

```sh
python3 -I ../../pgc-ri2-transformation/tools/checker/parity.py ../../pgc-ri2-construction/target/release/construct \
  registry construction_proposals/GENESIS_LOCAL_UNSIGNED_V0.yaml verification/defects/PARITY_CASES_V0.json
```

`tools/tests/baseline_cases.py` tests the baseline rules, and `tools/tests/acceptance_cases.py`
forges snapshots that acceptance must refuse.

## Dependencies

| Crate | For |
|---|---|
| `sha2` | The SHA-256 each proposal entry carries |
| `pgc-ri2-snapshot-format` | The value model, the canonical form, the digest and acceptance checks 1 to 5 |
| `pgc-ri2-conditions` | The condition language, shared with the runtime |

The YAML subset reader lives here, so construction accepts exactly the syntax the reference checker
accepts, and refuses everything else.
