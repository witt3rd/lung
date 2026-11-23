# 0058: the scoreboard as a library, `vbm-scoreboard`

Status: accepted (2026-11-18); the repository `witt3rd/vbm-scoreboard` exists (private; skeleton landed through the lander the same day). The owner asked whether the scoreboard should be formalised as a vbm library. Answer: yes. Builds on 0047 (the scoreboard), 0048 (reuse and the release-candidate audit), 0053/0055 (stewards, charters, the console), 0054 (metrics are proved functions).

## What it is today
`scripts/scoreboard.sh` (42 lines of shell) and `scripts/scoreboard-baseline.txt`: for each shipped binary the specified share and the deciding glue (from `scripts/ClosureGate.lean`), a baseline of FLOORS that only move toward better, `--check` (refuse a regression), `--write` (bank an improvement, never a worse number), wired to the release-candidate audit (`LAND_RC_CMD`). It has been the steward's objective function in practice (the numbers I report first), and it drove the campaign that took deciding glue from 17,789 to 0.
Two faults show that it wants to be a library: its RATCHET is decided in shell (`[ "$s" -ge "${bshare[$n]}" ]`, which our own rule puts in a proved spec), and it knows only our metric (the Lean closure gate), while every project that vendors lung needs ratchets on ITS metrics (coverage, bundle size, lint warnings, latency, cost per landing, block rate). The lessons are already paid for: bank only after a fresh build (a stale mutant was once banked as the floor); a share can wobble while the deciding mass falls, so a floor is reset by hand only as a recorded, reasoned event.

## What a scoreboard is, generally
A set of named METRICS, each with a DIRECTION (higher or lower is better), measured by PROVIDERS (commands that print typed readings), a FLOOR per metric (the ratchet: the worst value ever allowed again), a TARGET per metric (where the project wants to be: a goal), and a HISTORY (an append-only series, so trends and the console need no second store). The floor is the gate; the target is the steward's work; the history is the console's chart.

## The library (Lean, proved, in the family's mould)
- CORE (`Metric`, `Reading`, `Baseline`): `check` passes iff no metric regressed past its floor, and a metric that was not measured FAILS CLOSED as unmeasured; `bank` records improvements only (monotone, idempotent); `reset` is an explicit typed event with a reason and an author, so a floor cannot be loosened silently; `history` is append-only; `progress` is the distance to a target. Theorems for each, with non-vacuity witnesses.
- PROVIDER PROTOCOL: one JSON object per line, `{"metric": name, "value": n, "unit": u}`, versioned; any language can be a provider. Providers worth having: the Lean closure gate (ours today), coverage, bundle size, lint and warning counts, latency percentiles, cost per landing and block rate (the metrics of `LungSpec.Metrics`, 0054).
- FORMATS: baseline and history files with decoders and round-trip proofs.
- CLI: a static binary (`check`, `bank`, `reset`, `report`, `history`), consumed the way vbm-land is: vendored at a signed release; the release-candidate audit and the lander call it.

## Where it connects
The lander's RC audit and fast gate; the steward (a charter goal is a metric and a target; "scoreboard first" in every report); the console (`FleetView` rows, trends); telemetry (a reading is an event with the correlation fields of 0054); the portfolio (the same schema across projects, so a manager can compare them).

## Every project keeps its own scorecard (owner, 2026-11-18)
Each vbm-* project, and lung itself, maintains its OWN scorecard: how well the project is doing against ITS OWN goals, which will evolve. It is not a central dashboard of ours; it is a file of the project, derived from what the project says it is for. It is also how the project's caretakers, its stewards, judge its health, measure its progress and set its priorities: the steward reads the scorecard (0053 duties 1, 2 and 9) before anything else, and the portfolio manager compares projects through the same schema.
- WHERE THINGS LIVE: the FLOORS and the HISTORY are the repository's (they are what the lander enforces and what the project has done); the TARGETS and the goals' weights are the owner's mutable DATA (the charter, 0055), so a goal can change without a commit. A scorecard view joins the two.
- THE STANDARD AND THE OWN: every project may carry the family's common measures (for the Lean libraries: the proof ledger's gaps, vectors, warnings, the contract and trust ledgers, the gate's time), and it adds only what ITS goals call for.
- FIRST STEP: each repository gets a draft `docs/scorecard.md` derived from its own documents (a worker reads the repository, cites where each goal is stated, runs the cheap commands, records real values, and lists the targets only the owner can set). `LungSpec.Health` states what is code in reading it: health (a regression dominates; an unmeasured metric fails closed), progress, stalls over a window the charter sets, and the ORDER of the unreached goals by the owner's weights. What to build to move a metric stays a judgment.

## Decided (owner, 2026-11-18)
- **A common core across the family.** Every library carries a small set the release-candidate audit checks, so the portfolio stays comparable: warnings, proof-ledger gaps, vectors present, contract- or trust-ledger gaps, gate seconds. Each project adds its own on top, from its own goals.
- **The repository** `witt3rd/vbm-scoreboard` is created (private until the owner publishes it; the public-readiness checklist of the vbm-land skill applies). S0 is its skeleton and the direction order; S1 (the core) is the first pool item for it, extracted from `LungSpec.Scoreboard`; S2 (the wire library) and S3 (the tool) follow.
- **Goal changes are proposals.** When a steward judges that a goal should change (a target reached, a metric that no longer reflects the aim) it SENDS the owner a proposal as an item and never edits the charter itself.
- **Draft scorecards** for every repository of the family are produced by the pool (docs/scorecard.md in each), the first foreign-repository items it has run; ten of eleven were queued within the hour, three had landed verified at about $0.25 to $0.52 each.

## How we build it
Incubate in lung (`LungSpec.Scoreboard`, fleet-parallel, known-good gates), then EXTRACT to `witt3rd/vbm-scoreboard` (Apache-2.0, signed releases, vendored back by pin) at the first stable point, as the other family members were. The shell script is deleted when the Lean binary replaces it (a new thing deletes an old one). The Lean closure gate stays a PROVIDER; whether it becomes its own library (`vbm-closure`) is decided later.

## Order of work
1. `LungSpec.Scoreboard` (the core, unwired). 2. `LungSpec.ScoreboardFormat` (providers, baseline and history files, with round trips). 3. The binary and the closure provider, replacing `scripts/scoreboard.sh` (item deletes it). 4. The history series from the RC audit (telemetry audit item 9). 5. Extraction, release, pin. 6. A second provider outside Lean, to prove the protocol (a project that is not ours).

## Not decided here
Metric naming and units; whether a target is part of the baseline file or the charter (I lean to the charter: it is the owner's mutable data, the floor is the repository's); the repository's creation (on the owner's word).

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
