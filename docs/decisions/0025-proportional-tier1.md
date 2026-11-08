# 0025 Proportional Tier 1: the class of a change decides what validates it

## Status

decided (docs only; nothing is wired by this change, no flag is flipped). Every measured number below is **as measured on 2026-11-08 from 24 worker items on x, chef and mcfeely**; nothing here is estimated. Items marked **OWNER** touch a protected file (`scripts/land-direct`, `scripts/protected-paths.txt`) and are the owner's to land by hand. This decision **weakens no gate**: every check that runs today still runs on every change that it can affect (see "The invariant").

## Context

A one-line docs fix costs as much as a spec change. Measured, 2026-11-08, 24 worker items on x, chef and mcfeely:

| item | agent work | in the lander |
|---|---|---|
| one-line or one-file docs item | 33 to 44 s | **255 to 290 s** at the floor |
| typical spec item | — | 270 to 700 s |
| contended outlier | — | 1171 s and 1457 s |

So the agent does 33 s of work and then waits 4 to 5 minutes for the same gate a Lean change gets. The floor is not the change, it is `scripts/tier1.sh`: for **every** landing it runs the Lean build, a **20,000-agent scale smoke** (`lung-sim --swarm 20000`), **every ratchet with its negative self-tests**, and **69 test scripts** in parallel (`scripts/run-tests-parallel.sh`). `AGENTS.md` targets **under 60 s** and says **about 2.5 min today**; the docs item is 4 to 5 times the target for a change that cannot compile anything.

Worse, the same work is often done twice. The lander log of a one-line docs edit reads:

```
main moved during Tier 1: rebasing and checking again (attempt 1)
tier1 256s
```

It ran the whole Tier 1 twice, because **an unrelated landing** moved main while the docs edit was being validated. The second pass re-ran the Lean build, the 20,000-agent smoke and 69 test scripts against a diff that touches no Lean, no script and no test.

Three things already exist and are not used for this:

- **`LUNG_SELECT=1`** in `scripts/tier1.sh`: run only the tests the diff against the base can affect, plus the selector's own self-test, and the soundness check (`scripts/select-tests.sh --check`) **fails if the committed map selected less than the tree says** the diff can affect; anything unmapped selects all. It is **default off**, and decision 0022 removed it from the lander's path (the lander runs the whole Tier 1; the selection machinery serves the steward's finish gate).
- **The worker's finish check** already runs an in-jail gate and an outside `gate-finish` with selected tests *before* the lander runs the whole Tier 1. That is the double validation of item (5).
- **The stage timing** is already printed: `scripts/tier1.sh` closes a `tstage` per numbered section and prints `tier1-time: NAME SECONDSs`, slowest first, then the total — **measured and printed, never gated**. What is missing is that the numbers are not kept, so no budget can exist.

`scripts/land-direct` prints **only a total**, so none of this is visible where the wait is felt.

## The invariant

**Every check that runs today still runs on every change that it can affect.** The class of a change may only remove a check whose inputs the change cannot reach. A class table that says "docs-only skips X" is a *claim about X's inputs*, not a permission to skip; when the claim is not proved and not conservative, it is wrong. Therefore: the class function and the plan live in `spec/` with proofs, the boundary only lists paths, and the answer "unknown" is always "run everything".

## Decision

### 1. Change classes: a pure function of the changed paths, in `spec/`

Four classes:

- **docs-only** — only files under `docs/` and `*.md` files.
- **spec/impl-only** — only `spec/` and `impl/` (and the `.lean` sources they hold).
- **infra** — any of `scripts/`, `pool/`, `substrate/`, the lakefile, `.github/workflows/`.
- **mixed** — anything spanning more than one of the above, or any path the table does not list.

`classify : List Path → Class` is a **pure function of the changed paths**, defined in `spec/LungSpec/ChangeClass.lean` with theorems (docs-only iff every path is `docs/**` or `*.md`; infra if any path is infra; mixed otherwise; classification is total and deterministic on a path list). The boundary (`impl/` or a script) **only lists paths** — it enumerates the changed files and calls the function. A boundary that classified would be deciding, and deciding code belongs in `spec/` (AGENTS.md, "Verification gates").

### 2. Which checks each class must run

The class table, as a decision on the *minimum* (a later slice may add rows, never remove one without a proof):

| check (as it runs in `scripts/tier1.sh` today) | docs-only | spec/impl-only | infra | mixed |
|---|---|---|---|---|
| forbidden-construct scan (`sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`csimp`) | **runs** | runs | runs | runs |
| link and path checks, determinism lint (to be added; decision 0022 deleted `lint-determinism`) | **runs** | runs | runs | runs |
| workflow YAML parse + step rule | — | — | runs | runs |
| pinned-library lock verify | — | — | runs | runs |
| Lean build, zero warnings, obligation ledger | — | runs | runs | runs |
| quick ratchets with their negative self-tests | — | runs | runs | runs |
| trust-ledger derivation / C symbol gate | — | — | runs | runs |
| offline provider-error table, scale smoke, fleet smokes, depth guard | — | — | runs | runs |
| the 69 test scripts (all, or `LUNG_SELECT=1` selection with its soundness check) | — | runs (selected, with the soundness check) | **all** | **all** |

**infra and mixed always run everything** — every check, the whole test suite, no selection. docs-only runs **at least** the forbidden-construct scan, the link and path checks and the determinism lint. Nothing in this table is a new gate and nothing in it is a relaxation of an existing one: each `—` is a claim (proved in `spec/`, or the class is not selected at all) that the check's inputs are disjoint from a diff of that class.

`LUNG_SELECT=1` is **not** replaced by the class table. Where selection is used, the existing soundness check stays exactly as it is: it fails if the map selected less than the tree says. The class table narrows *which* selection applies; it never narrows *what the selector must be sound about*.

### 3. Overlap-aware re-validation: re-run only when main's movement can reach the diff

When main moves during validation, the lander re-runs the whole Tier 1 **only if** the files changed on main since the validated base intersect:

- the validated diff, **or**
- the files the validated checks read (the check's declared inputs, in the spec), **or**
- any file the class table says affects them.

Otherwise **the earlier pass stands** and the landing proceeds on the strength of it. Whenever the answer is unknown — a check with no declared inputs, a path not in the table, a diff that cannot be enumerated — the **conservative rule applies: re-run in full**. The decision function is `mustRevalidate` in `spec/LungSpec/Revalidate.lean`, with the theorems that make it safe: an empty intersection returns `false`; any intersection returns `true`; an unknown input returns `true`. In particular it may never return `false` when the moved set touches the diff.

### 4. A measured Tier 1 time budget

`scripts/tier1.sh` already prints its per-stage seconds. Keep them: append a line per run to a **durable log**, `LUNG_TIER1_TIMES` (default `~/.lung/tier1-times.log`) — timestamp, change class, per-stage seconds, total. Read it back, **print the per-stage seconds and the trend** next to the run's own numbers, and **report** a stage that has grown past its recorded budget. Reported, never silently accepted, and (decision 0022) never a gate: no baseline may stop a landing. The budget is what makes the next proportional cut arguable with numbers instead of impressions.

### 5. Deferred, explicitly, until the log has data

- **Removing the double validation** (worker finish check + lander running the whole Tier 1). It needs (3) wired and the log to show what the second pass actually buys.
- **Moving the scale smoke and the ratchet self-tests to run only when their inputs change.** Both are the largest fixed costs in a run, and both are exactly the checks whose inputs are least well declared today; the class table (2) must be right and the log (4) must exist before either moves.

Neither is done here, and neither may be done by weakening the check: the smoke and the self-tests keep running on every change whose inputs they read.

## Consequences

- A docs-only landing stops paying for a Lean build, a 20,000-agent smoke and 69 test scripts it cannot affect; the 255 to 290 s floor is the number this decision exists to cut.
- A second pass after an unrelated landing is usually not needed (3), which removes the `tier1 256s` twice pattern from the log of a one-line edit.
- The proof obligation is real: the class table is only as good as its proofs, and an unproved row is a dropped check. That is why the table lives in `spec/` and why "unknown" means "run everything".
- Someone must own the table's inputs. Every check in `scripts/tier1.sh` has to declare what it reads; a check with no declaration is conservatively "always runs".
- The lander keeps printing only a total until **OWNER** slice 7 changes it; until then the class and the stage table are visible only in the log.

## Slices

Each slice is small, spec first, unwired, then wired behind a flag **default off**.

1. **The path predicates** (spec first, unwired, small): one boundary per path test — `docs/**`, `*.md`, `spec/`, `impl/`, `scripts/`, `pool/`, `substrate/`, lakefile, `.github/workflows/` — each a function in `spec/LungSpec/ChangeClass.lean` (`isDocsOnlyPath`, `isInfraPath`, ...) with its proofs, and a path-listing script that only lists and calls them. No behaviour changes: nothing calls it yet.
2. **`spec/LungSpec/ChangeClass.lean`** (unwired, imported by no `impl/`): the four classes, `classify : List Path → Class`, and its theorems (docs-only iff every path is `docs/**` or `*.md`; infra if any path is infra; mixed otherwise; total and deterministic). Proofs only, no caller.
3. **`spec/LungSpec/CheckPlan.lean`** (unwired): the class → required-check-set table of §2, with theorems `infra_runs_everything`, `mixed_runs_everything`, and `docs_only_keeps` (the forbidden-construct scan, link and path checks and determinism lint are always in a docs-only plan). A table row without a proof does not exist.
4. **The classifier wired behind a flag** (`LUNG_TIER1_PLAN=class`, default off): the plan of §2 is computed and **printed** for every Tier 1 run, and nothing is skipped yet; a conformance suite feeds it path lists and compares against the spec's `classify`. This is the slice that makes the table observable before it is believed.
5. **`spec/LungSpec/Revalidate.lean`** (unwired): `mustRevalidate` with the §3 theorems (empty intersection → `false`; intersection → `true`; unknown → `true`).
6. **The time log** (wiring, flag off): `scripts/tier1.sh` appends its existing `tstage` table to `LUNG_TIER1_TIMES` (default `~/.lung/tier1-times.log`) when `LUNG_TIER1_TIMES_LOG=1`; a reader prints per-stage seconds and trend and reports a stage past its recorded budget. Report only.
7. **OWNER — the lander's class-aware Tier 1**: `scripts/land-direct` (protected; the owner changes it by hand) invokes the plan of §2 for the diff's class behind `LUNG_TIER1_PLAN=class`, default off, and prints the class and the stage table beside the total.
8. **OWNER — overlap-aware re-validation in the lander**: behind `LUNG_REVALIDATE=overlap`, default off, using `mustRevalidate` of slice 5 for the "main moved during Tier 1" path; the fallback stays "re-run in full".
9. **OWNER — flag flips** for 7 and 8, after the log of slice 6 shows the floor moving, as their own change.

Changes to `scripts/land-direct`, `scripts/land-revert` and `scripts/protected-paths.txt` are the owner's alone (AGENTS.md, "What is protected"; `scripts/land-direct` refuses such a landing with exit 12). Slices 1 to 6 are ordinary changes an agent lands like any other.
