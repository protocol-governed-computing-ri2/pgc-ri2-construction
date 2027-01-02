# Architecture — `pgc-ri2-construction`

This document describes what this repository is, what it owns, and what it never does. Read it
before any code. It assumes no prior familiarity with Protocol-Governed Computing.

For how the RI-2 repositories compose, see `.github/ARCHITECTURE.md`.

---

## 1. What this repo is

This is **what decides what may exist.** Construction reads a proposal, establishes the closure that
judges it, and admits or refuses each candidate. It seals an admitted proposal into a snapshot, and
accepts a sealed snapshot before anything runs against it.

> Construction is the only gate between what people wrote and what the system is. It admits a
> proposal whole, or it seals nothing.

**What this repo is not.** It holds no rule. Every rule it applies comes from the artifacts in the
closure. It runs no component, reads no evidence, and never talks to a running platform. It writes
records, and never reads one back.

## 2. Where it sits

```
   construction_proposals/                 ┌──────────────────────────────┐
   (a platform or domain folder) ─────────▶│  construction ← YOU ARE HERE │
     each entry: identity · file · sha256  │                              │
                                           │  1  establish the closure    │
   snapshots/<baseline> ──── accept ──────▶│  2  judge the candidates     │──▶ snapshots/<identity>
   (for a change)                          │  3  seal, tokenize           │──▶ evidence/<digest>.json
                                           └──────────────────────────────┘
                                                        ▲
                       pgc-ri2-snapshot: format · conditions
```

Notice what construction reads: **only the files the proposal lists, each checked against its
digest.** Nothing enters by discovery. A change against a baseline adds one more input, the baseline
snapshot, which construction accepts before it judges anything against it.

## 3. The central idea: the closure first, then the candidates

A proposal has two parts, and construction treats them in order.

1. **The closure** is the claimed profile and every policy artifact. Construction admits it first.
   When any part of the closure is refused, construction refuses the whole proposal, because a rule
   from a refused artifact can judge nothing.
2. **The candidates** are what the proposal asks to add. Construction judges each one under the
   admitted closure.

**Every rule comes from the closure.** The claimed profile names the kind vocabulary. One
constitution defines the machine block. Each kind definition defines its declarations. Each
constitution row names, in `refuses_when`, the condition it refuses. Construction evaluates each
condition in the condition language, and names the row behind each refusal as
`<constitution>#<requirement>`. A condition that no row names is reported as a gap, never silently
applied.

A change against a baseline works the same way, with the baseline's admitted policy as the closure.
It lists only what changes. A changed artifact takes a new identity whose envelope `supersedes` the
old one.

## 4. Sealing and acceptance

**Sealing is deterministic.** Each admitted artifact becomes one leaf in its canonical form. Each
derived projection becomes a leaf too. The root describes the snapshot, and the digest of the root's
bytes is the snapshot's identity. Sealing the same proposal twice gives the same identity.

**Each system has one head (RP7).** A change that builds on a snapshot already holding its system's
artifacts becomes that snapshot's successor in the system's chain. Construction finds the successor among the
roots the store's names index lists, each of which names its baseline and the systems it sealed,
so the store keeps no record of its own. Construction refuses a second, different successor before it
seals anything, because it would fork the chain. Sealing the same successor again changes nothing.
A first seal on another system's snapshot, such as a domain's policy on the genesis, starts a
chain.

**Construction tokenizes the snapshot as it seals it.** The `addresses` projection gives every name
an integer address. The `execution_plan` projection holds everything the runtime needs, in those
addresses alone: each operation, its workflow, its steps, its rules, its components and its actors.
Both are leaves, so the identity covers them, and the runtime works nothing out.

**Acceptance trusts no recorded value.** It recomputes every digest from the bytes, checks what the
claimed profile requires, and runs the composition rules again over the leaves. A snapshot whose
digests all agree still fails when an artifact breaks a rule.

**What a specification holds.** Construction takes a machine-readable model as its source, and its parts follow the five layers
(`1b` §2):

| Layer | Parts |
|---|---|
| Language and rules | The kinds, relations and aggregates; the rules that apply, their scope and their class |
| Specification | Domains and subdomains; workflows with their steps and the capability each carries; record types, relation types and the owner of each transition; contracts; interactions |
| Execution | The declared rules for one transaction, for reads a decision rests on, for repeats and for recovery. What a run does belongs to its evidence |
| Binding | The identification of each actor, a grant for each start path, the component behind each contract, and each evidence obligation |
| Across all | What stays open, and the identity of every snapshot and manifest |

## 5. What it owns, and what it never does

**It owns:**

- **admission:** the closure, then the candidates, under the rules the closure supplies;
- **the baseline rules:** a change may add, amend, supersede or remove, and never keep a reference
  to something it superseded. A change lists what it removes in `removes`. Construction refuses a
  removal the baseline lacks, a platform artifact, and an artifact the change also proposes. After
  an amendment or a removal, construction judges the whole package again;
- **sealing and tokenization:** leaves, projections, the root, the addresses and the execution plan;
- **one head per system:** one successor of each snapshot in a system's chain;
- **the safety of a change:** construction compares each record type with the release before it, and
  refuses a change that a stored record does not meet (S14). It refuses a domain's change that also
  proposes a declaration of the platform (P6);
- **the graph of a release:** every relation reaches its declared kind in its declared count, and every
  arrival, circle of starts and disclosure has an answer in the declarations;
- **a federation's manifest and duties:** each member is a sealed release in the store (F1, F2), each
  subscription and request joins a member that makes it to one that takes it (F3, F4, F7, F8), each
  version seals on the one before it (F5), each member's profile accepts the federation (F6), and the
  members can do every duty together (F9, F10). It reports how many authorities the members answer to;
- **signing:** for a profile that asks for a signed manifest, construction signs each snapshot it
  seals with `--sign`, and verifies each one it accepts against `--trust` (`SPECIFICATION.md` §5 in
  `pgc-ri2-snapshot`);
- **acceptance:** the sixth check, which runs the composition rules again over a sealed snapshot;
- **the construction record:** one determination record for every proposal, admitted or refused.

**It never:**

- **holds a rule about any one platform or domain.** Code implements only construction's own steps, the
  field language and the walks over a whole release. A row of a constitution names each condition the
  code reports.
- **reads a file the proposal does not list**, or a file whose digest differs from the listed one.
- **seals part of a proposal.** It admits a proposal whole, or writes no snapshot.
- **runs a component or reads a record.** A realization binding names a component by digest. Construction
  admits the binding on its declaration alone.
- **seals policy together with what it judges.** Each lane arrives in a proposal of its own.

## 6. Try it: admit the genesis, then watch a rule refuse

```sh
cd ~/protocol-governed-computing-ri2/pgc-ri2-platforms/platforms/signed_federated
../../../pgc-ri2-construction/target/release/construct construction_proposals/GENESIS_SIGNED_FEDERATED.yaml --evidence ../../../evidence
```

```
  ok      PERB_KEYED_HASH.md
  ok      PERB_MUTATE_EXTERNAL.md
  ok      PERB_OBSERVE_EXTERNAL.md

closure: 83 admitted · proposal: 32 candidates, 0 refused
recorded 98f11edb…
```

Now run the planted defects through both readers:

```sh
python3 -I ../../../pgc-ri2-transformation/tools/evidence/check_parity.py ../../../pgc-ri2-construction/target/release/construct \
  registry:../../registry construction_proposals/GENESIS_SIGNED_FEDERATED.yaml verification/defects/PARITY_CASES.json
```

```
same      refused  a trust root that no code verifies  → MB-16
same      admitted lookalike: a profile names its five conditions in another order

136 cases, 0 failed
```

### What just happened

Each parity case plants one defect in a copy of the genesis, such as an admissibility table that
lets a requester supply a rule. Construction must refuse it, name the row that refuses it, and give
the same report as the reference checker, line for line. **Two independent readers of the same
rules agree**, so neither reader's code can be quietly holding a rule of its own.

## 7. Layout

```
src/
    main.rs         the command surface: judge, seal, accept, and sign or check a person's statement
    check.rs        admission: the closure, the candidates, the baseline rules
    definitions.rs  the reader of the kind vocabulary and the kind definitions
    fields.rs       the field language each kind definition uses
    conditions.rs   the runner that applies each constitution's conditions
    yaml.rs         the YAML subset the lane artifacts use, and nothing more
    seal.rs         sealing and acceptance
    plan.rs         tokenization: the addresses and execution plan projections
    record.rs       the construction record
    value.rs        the report printing both readers share
tests/
    cel_cases.txt   condition language cases, shared with the reference checker
```

## 8. Rules this repo enforces

1. **Construction reads only what the proposal lists**, each file checked against its digest.
2. **The closure is admitted first**, and a refused closure refuses the whole proposal.
3. **Every rule comes from the closure.** A refusal names its constitution row, and an unnamed
   condition is a gap.
4. **Construction seals only what it admits whole**, and sealing is deterministic.
5. **A change lists only what changes**, and a successor supersedes what it replaces.
6. **Acceptance trusts no recorded value**, and runs the rules again.
7. **Every proposal leaves a record**, and a refusal's record is as full as an admission's.
8. **Construction never runs a component and never reads evidence.**
9. **Construction and the reference checker give the same report** for every genesis proposal.

## 9. How to know it works

```sh
cargo test
cd ~/protocol-governed-computing-ri2 && bash pgc-ri2-conformance/conform.sh
```

The regression runs several sets of planted defects against construction: parity, which compares it
with the reference checker; the baseline cases, which test changes against a sealed snapshot; and
the acceptance cases, which forge sealed snapshots that must fail. It then seals every proposal in
order, and each sealed identity must match the one before.

## 10. Where the architecture is explained

- `.github/ARCHITECTURE.md`: the lanes, the order of sealing and the record every decision leaves.
- `pgc-ri2-platforms/ARCHITECTURE.md`: how a constitution row decides a requirement.
- `pgc-ri2-snapshot/SPECIFICATION.md`: the bytes construction seals and acceptance checks.
- `pgc-ri2-snapshot/SPECIFICATION.md` §6: the language every cross-artifact rule uses.
