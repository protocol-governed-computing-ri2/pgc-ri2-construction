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
target/release/construct <proposal.yaml> --evidence ../evidence --seal ../snapshots --components ../component_cache
target/release/construct <change.yaml> --evidence ../evidence --snapshots ../snapshots --seal ../snapshots --components ../component_cache
target/release/construct --accept ../snapshots/signed_federated.0/genesis/releases/0/binding
```

| Command | Does |
|---|---|
| `<proposal>` | Admits or refuses the proposal, and writes its record |
| `--seal <dir>` | Also seals what it admits, under `<dir>`, in the folder that its name gives |
| `--snapshots <dir>` | Finds the baseline a change names, and accepts it first |
| `--accept <snapshot>` | Checks a sealed snapshot before anything runs against it |
| `--person-key <new file>` | Makes a person's private key in a file that only they can read, and prints its public key |
| `--public-key <key file>` | Prints the public key of a private key |
| `--sign-statement <key file> <statement>` | Signs a statement, such as who approves a domain's rules |
| `--check-statement <public key> <signature> <statement>` | Checks a signature over a statement |

Each exits 0 on success, and 1 when it refuses anything or finds a gap. Construction refuses to
judge a proposal without `--evidence`.

## What it reads

A proposal lists the closure (the claimed profile and every policy artifact) and the candidates it
judges. Each entry names an identity, a file and the SHA-256 of the file's bytes. Construction reads
only those files, and refuses a file whose bytes differ from its digest.

## What it produces

| Product | Where | Holds |
|---|---|---|
| Snapshot | `snapshots/<platform>.<n>/<system>/releases/<m>/<part>/` | `root.json` and the projections, including `addresses` and `execution_plan`. The system's folder above stores each version of each artifact once under `artifacts/<namespace>/<KIND>/<NAME>/<m>.json`, and each component under `components/<namespace>/<NAME>/<m>.wasm` (D43, D61) |
| Record | `evidence/<digest>.json` | One determination record per proposal, in the shape `platform::PPCN_EVIDENCE_ATTESTATION_PROVENANCE` defines |

`pgc-ri2-snapshot/SPECIFICATION.md` fixes the snapshot's bytes. Sealing the same proposal twice
gives the same identity, so nobody commits a snapshot: anyone can rebuild it from the proposal.

## A change against a baseline

A proposal that names `baseline: <identity>` changes a sealed snapshot. It lists no policy, claims
the baseline's profile, and lists only what changes. An artifact keeps its identity when its meaning
changes. A candidate that carries a baseline identity with another canonical form is an amendment,
and replaces that artifact. Construction then judges the whole resulting package again, and refuses
the proposal if any artifact no longer holds.

Construction refuses:

- an artifact the baseline already holds, unchanged;
- anything that still names a superseded artifact;
- a policy artifact;
- an amendment that breaks another artifact of the package.

The successor snapshot keeps each superseded artifact as a leaf marked `superseded_by`, and leaves
it out of every projection.

## Agreement with the reference checker

`tools/lanes/check_lanes.py` in `pgc-ri2-transformation` reads the same rules for genesis
proposals. The two readers must give the same report for every genesis proposal and every planted
defect. From a platform folder:

```sh
python3 -I ../../../pgc-ri2-transformation/tools/evidence/check_parity.py ../../../pgc-ri2-construction/target/release/construct \
  registry:../../registry construction_proposals/GENESIS_SIGNED_FEDERATED.yaml verification/defects/PARITY_CASES.json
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

## Licence

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
