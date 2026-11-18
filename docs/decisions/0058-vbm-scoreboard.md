# 0058: the scoreboard as a library, `vbm-scoreboard`

Status: proposed (2026-11-18). The owner asked whether the scoreboard should be formalised as a vbm library. Answer: yes. Builds on 0047 (the scoreboard), 0048 (reuse and the release-candidate audit), 0053/0055 (stewards, charters, the console), 0054 (metrics are proved functions).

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

## How we build it
Incubate in lung (`LungSpec.Scoreboard`, fleet-parallel, known-good gates), then EXTRACT to `witt3rd/vbm-scoreboard` (Apache-2.0, signed releases, vendored back by pin) at the first stable point, as the other family members were. The shell script is deleted when the Lean binary replaces it (a new thing deletes an old one). The Lean closure gate stays a PROVIDER; whether it becomes its own library (`vbm-closure`) is decided later.

## Order of work
1. `LungSpec.Scoreboard` (the core, unwired). 2. `LungSpec.ScoreboardFormat` (providers, baseline and history files, with round trips). 3. The binary and the closure provider, replacing `scripts/scoreboard.sh` (item deletes it). 4. The history series from the RC audit (telemetry audit item 9). 5. Extraction, release, pin. 6. A second provider outside Lean, to prove the protocol (a project that is not ours).

## Not decided here
Metric naming and units; whether a target is part of the baseline file or the charter (I lean to the charter: it is the owner's mutable data, the floor is the repository's); the repository's creation (on the owner's word).
