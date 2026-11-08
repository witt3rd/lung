# 0027 One validation, and the worker owns the job

## Status

decided (docs only; nothing is wired by this change, no flag is flipped). Every number below is **as measured on 2026-11-08**; nothing here is estimated, and no other measurement is claimed. Items marked **OWNER** touch a protected file (`scripts/land-direct`; `scripts/protected-paths.txt`, AGENTS.md "What is protected") and are the owner's to land by hand, with exit 12 refusing an agent's landing of them. This decision builds on 0025 (proportional Tier 1), 0024 (the worker layer) and 0022 (nothing gates but the checks themselves), and **weakens no gate**: the invariant of 0025 stands unchanged.

## Context

### The same tree is validated about three times

**MEASURED, 2026-11-08:** one landed change is validated about **three** times. "Validated" here means the gate of record, `scripts/tier1.sh` (AGENTS.md, "Tier 1"), run on the checkout, plus the finish check that precedes it.

1. **The worker's finish check.** `scripts/task` runs the in-jail gate and the outside `gate-finish` with *selected* tests before the lander is reached. For a docs-only change that is **0 tests**; but it is **68 of 69** for a *deleted* file, because `scripts/select-tests.py:114` selects everything for an unmapped path — a conservative rule doing its job, at full price.
2. **The lander, `scripts/land-direct`.** It runs the whole Tier 1 on the rebased tip, and again whenever main moves. Across **15 recent landings** it ran Tier 1 **once for 7, twice for 3, three times for 4 and five times for 1**: **30 Tier 1 runs for 15 landings, 2.0 on average**, each about **250 s with 90 percent of it in the test stage**. The cause is in its own log: `main moved during Tier 1: rebasing and checking again (attempt N)`.
3. **CI on the push to main.** `.github/workflows/ci.yml` runs the same `mise exec -- scripts/tier1.sh` on the same tree, on the fleet runners, **190 to 265 s** each — and its header says so: "Tier 1 runs on every push to main (scripts/land-direct runs the same script before it lands)". The fleet runners are the hosts the workers use.

### So the hosts overload themselves

Because (2) and (3) run on the same machines, the fleet validates the same tree while also validating the next one. **MEASURED:** **chef had 7 `tier1.sh` and 3 `land-direct` processes at once**, with two worker items per host. That is not one slow gate, it is a queue of gates behind the same cores — the state this decision exists to end.

### The priority of the owner, in order

**1 correctness, 2 efficiency.** Nothing below trades a check for a second. Efficiency here means: do the same check once, on the right tree, and keep the number.

## Principles

1. **A tree is validated ONCE by the gate of record, on the exact tree that will land.** Not a near neighbour, not "the tree plus whatever main did since" — the tree that lands. One validation, one gate, one number.
2. **Validation is proportional** (0025's invariant, restated as a rule): every check that *can* read a changed path still runs; a check that cannot is skipped; **unknown means run everything**. A skip is a proved claim about a check's inputs, never a permission.
3. **THE WORKER OWNS THE WHOLE JOB.** The worker sees the change through to `main`. When validation, the lander or a later audit shows a problem, the worker fixes it and iterates until converged, **within a repair budget**, and only then reports a typed outcome. Nothing is handed back to a person, and nothing is handed to a revert watchdog **as the normal path**: the watchdogs stay as the net, not the plan.
4. **Every run is measured and the numbers are kept, and read regularly.** A number nobody reads is not telemetry; telemetry feeds a report, and the report feeds a decision.

## Decision

### A. `tier1.sh` becomes proportional, by a pure change-class function

`scripts/tier1.sh` computes the change class from the changed paths — the slices and the table of 0025, `classify : List Path → Class` in `spec/` — and runs only the checks that class requires. The base is `TIER1_BASE`, default `origin/main`; **an unknown base means full**. The docs-only input set is exactly `docs/gate-inputs.md` (the document that says which docs a gate actually reads); a doc not listed there is read by no gate, so it selects nothing. This one change cuts **both** the lander run and the CI run, because both execute this script. Unwired spec first, then the wiring behind a flag default off (0025 slices 1-6); the lander's use of it is OWNER (0025 slice 7).

### B. The lander validates once per attempt, and re-validates only the overlap

`scripts/land-direct` runs Tier 1 **once per attempt**. When main moves during that run it does not re-run everything: it re-validates only what the new commits can affect (0025 §3, `mustRevalidate` in `spec/LungSpec/Revalidate.lean`; empty intersection of the moved set with the diff and the checks' declared inputs → the earlier pass stands; unknown → full re-run). **OWNER**: `scripts/land-direct` is protected.

### C. CI does not repeat a validation the lander already did on the same tree

The lander **attests the pushed tree**: a git note on the pushed commit carrying the tree hash, the result, the seconds and the host. The Tier 1 job of a push to main (`.github/workflows/ci.yml`) skips when the note matches the tree it checked out and runs in full otherwise — a push by anyone else has no note, so it runs in full. The lander side is **OWNER**; the `ci.yml` side is an ordinary change an agent lands. The `ci.yml` header's claim ("land-direct ran it already") becomes a fact the job can check instead of a reason to repeat it.

### D. A periodic full audit of main replaces the per-push repeat

Tier 1 on **main** moves to the Tier 2 cadence (the existing `schedule` cron `17 */12 * * *`, plus `workflow_dispatch`), validating main's tip in full. A red audit is owned by the workers whose commits fall in the bisect range, through the repair loop of E — the watchdog stays the net (AGENTS.md "Red and freeze"), not the plan.

### E. The Worker spec (0024) gets a repair loop

`LungSpec.Worker` gains the loop: a landing or a check **refused with a fixable reason returns the run to `running`** with the failure as an inbox message, bounded by a **repair budget** (`LungSpec.Deadline`), terminating in a **typed outcome** (exhausted budget = its own outcome kind, not a silent retry). Spec first, unwired (0024 slice 1 grows this obligation; imported by no `impl/`). This is principle 3 made into a law instead of a habit.

### F. One lander per host at a time, until Tier 1 is fast

A host runs at most one `land-direct`, and worker items per host stay bounded so a lander and its own tests do not queue behind another item's. This is a stopgap by construction: it exists to stop the chef measurement (7 + 3) from recurring while A to D remove the reason for the second and third run.

### G. Telemetry: the numbers are kept, and one number is the target

One JSON line per item appended to `LUNG_HOME/items.jsonl`: item, host, timestamps, the stage and per-script times already printed by `tstage`, the lander's attempts and per-attempt seconds, the outcome kind, the landed sha. A regular report reads it back (in the spirit of 0025 slice 6), and it is read, not merely written: principle 4 is about reading. It carries **one owner-visible number: validations per landing**, which today is about 3 and **must trend to 1**.

## Consequences

- A docs-only change stops paying ~3 × 250 s of gate for a diff that cannot compile anything; the deleted-file case (68 of 69 tests for an unmapped path) becomes a *correct* selection instead of a full suite.
- The CI Tier 1 job stops being the third run of the same script on the same tree; the independent check does not disappear, it changes *when* it happens (D).
- The lander's "main moved" path stops re-running the whole suite for an unrelated landing, which is where 15 landings became 30 runs.
- `main` can be red for up to a schedule period instead of at once. That is the cost of D, paid for by A to C making each landed tree already validated; the watchdog and the bisect-owner rule are what keep it bounded.
- The repair loop (E) means a worker can spend more of its budget fixing than producing; the repair budget and the exhausted-budget outcome are what make that a typed end, not an unbounded loop.
- The class table becomes load-bearing for the landing path, not just for the finish check: it needs an owner and proofs, and an unproved row is a dropped check.
- **Nothing new is gated.** No number here refuses a landing (0022): the ratchets and the times are printed and reported, and `LUNG_SELECT` stays default off where 0022 left it. The savings come from running the same checks once, not from running fewer of them than a change can reach.

## Slices

1. **The class table, unwired and printed** (0025 slices 1-5): `classify`, `CheckPlan`, `Revalidate` in `spec/`, and the plan printed on every Tier 1 run behind `LUNG_TIER1_PLAN=class`, default off. Agent-landable.
2. **The time log and the report** (0025 slice 6): `LUNG_TIER1_TIMES`, read back and printed. Agent-landable.
3. **`scripts/tier1.sh` proportional behind the flag**, base `TIER1_BASE` default `origin/main`, unknown base = full. Agent-landable; the flag flip is its own change.
4. **`ci.yml` trusts the attestation** (C): read the note, skip on a match, run in full otherwise, header updated. Agent-landable, after 5 exists.
5. **OWNER — the attestation note in `scripts/land-direct`**, and the single-attempt semantics of exit 17 (main moved faster than the lander could validate: with one validation per attempt the message must say what was and was not validated), and **attempts and per-attempt seconds in its JSON line**. Owner's to land.
6. **OWNER — the class-aware and overlap-aware lander** (0025 slices 7-9): the plan and `mustRevalidate` in the lander, both default off, then the flips. Owner's to land.
7. **OWNER — one lander per host** (F), a marker or a flock outside the protected list if the owner prefers; and the flag flips of 3.
8. **The Worker repair loop** (E, 0024): spec first, unwired, with its theorems (`refused-with-fixable-reason → running`, budget exhaustion → typed outcome); then a conformance suite; the wiring behind a flag default off. Agent-landable.
9. **The item JSON line and the validations-per-landing report** (G). Agent-landable.
10. **Tier 1 off the push to main** (D): the audit on the Tier 2 cron and the bisect-owner rule in `AGENTS.md`. Agent-landable, last, on the numbers of 2 and 9.

OWNER summary: slices 5, 6 and 7 (`scripts/land-direct`, and whatever marker F lands in) are the owner's by hand; 1-4, 8-10 are ordinary changes an agent lands like any other.
