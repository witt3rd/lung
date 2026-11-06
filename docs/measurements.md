# Measurements

## M1 — walking skeleton, idle/active memory (2026-11, Lean 4.35.0, x86_64, single thread)
`lake build skeleton && .lake/build/bin/skeleton N` (`impl/Lung/Skeleton.lean`): N stub actors
(chief + 100 stewards + crew ring per steward), state = {next, n}, mailbox = `List Envelope`,
sends gated by the spec's `MayTalk`. Each crew actor gets one token with 20 hops.

| N | messages handled | RSS/actor after build | RSS/actor after run | wall |
|---|---|---|---|---|
| 10,000 | 207,858 | ~210 B (allocator noise) | ~217 B | — |
| 100,000 | 2,097,858 | ~42 B | ~84 B | 0.25 s total (~8 M msg/s incl. setup) |

Reading: idle cost is ~40-50 B/actor (boxed state object + array slot) — far under the
256 B target. Run growth (+~40 B/actor) is allocator retention, steady-state stable.
**Not zero-alloc**: each message allocates (envelope, list append, effect list, tuple). The
hot path needs FBIP/arena work before the zero-alloc claim in 0001 can be made. The skeleton runs `Lung.runOne` (impl/Lung/Runtime.lean), which is **proven to refine** the
spec's `runOne` (`Lung.runOne_refines`); numbers above were re-taken on that verified code
(10k: 216 B, 100k: 83 B per actor after run; 0.42 s for 2.1 M messages). Next: ring-buffer
mailbox + in-place step to remove per-message allocation, re-proving refinement.

## M2 — write reservations: would the last 20 glue PRs have conflicted? (2026-11, agentic-delta-proofs section 5)
The last 20 merged PRs that touched `impl/` or `spec/` (b955568 back to 5fe5b55), 190 pairs. Each pair is replayed as two PRs developed concurrently from the older one's parent: per shared
file, the newer change is ported onto that base by 3-way merge and then merged with the older change (`git merge-file`); a file conflicts if either step leaves markers.
Before this change nine of the 20 hand-edited `impl/Lung/Check.lean` (suite registration) and nine `spec/LungSpec.lean` (umbrella import), always an append at the same spot. Now both are generated
(`scripts/gen-aggregates.sh`: a spec module or a `def selfTest : IO UInt32` suite is registered by existing) and merge by union (`.gitattributes`).

| | file-sharing pairs | textually conflicting pairs |
|---|---|---|
| before, every file | 143 | 135 |
| before, files `scripts/land` regenerates (baselines, proof-ledger) not counted | 112 | 88 |
| after, same counting | 88 | 52 |

Remaining conflicts by file (after): `Fleet.lean` 24, `Chief.lean` 16 (real code: a glue row moves one handler's logic, the same functions), `spec/LungSpec/Ledger.lean` 10 (the obligation list), `scripts/tier1.sh` 5 (one `par`
line per test script), `docs/HANDOFF.md` 4. `lung-check` runs the same 25 suites before and after (its output, sorted, is identical but for one new summary line); Tier 1 fails if the count it ran, the count it lists
and the count the tree defines differ.

## M3 — per-agent footprint, the efficiency yardstick (2026-11, Lean 4.35.0, x86_64; the scout's report is the source of the budget)
Swarms are the goal, so efficiency is the cost of ONE MORE AGENT, never an allocation-site count (`scripts/cgate.py` stays a diagnostic).
`scripts/fgate.sh` (Tier 1, ~2 s, `--selftest` adds the negative self-tests) and `scripts/fgate-slow.sh` (Tier 2, ~10 s) measure it; the baselines
`scripts/footprint-baseline.txt` and `scripts/footprint-slow-baseline.txt` may only fall (`--update` lowers, never raises); the budget below is the owner-adopted ceiling
for the number and for its baseline. Counting allocator: `scripts/fgate-shim.c` (linked by the `lung-footprint` target and into a scratch copy of `lung-agent`; never shipped).

| metric | what | budget | measured | tolerance |
|---|---|---|---|---|
| m1 | live bytes of one parked agent (commissioned, call in flight), 20,000 distinct agents (`impl/Lung/Footprint.lean`) | 600 B | 512 B | 0% |
| m2 | live bytes one tool turn adds | 140 B | 126 B | 0% |
| m3 | allocations of one pure tool turn at depth 0 / 50 / 200 (bytes are ratcheted too) | 1,300 | 62 / 356 / 1,256 | 0% |
| m4 | driver allocations per turn at depth 0 (c0) and growth per unit of depth (b), `lung-agent` + mock, `recall` turns, from runs of 0/20/40 turns | 3,600 / +560 | 3,347 / +396 | 1% |
| m5 | minor page faults of `lung-agent models` (min of 5-30 runs: floor plus load noise) | 2,100 | ~2,005 | 1% |
| m6 | PSS-anon of a parked `lung-agent`, min of 3 | 14.5 MB | 14.08 MB | 15% |
| m7 | extra PSS of a tool-using agent (bwrap + python guest) | 16 MB | 13.3 MB | 15% |

m1-m3 are exact (one thread, no clock): m3's counts are the probe's own reads removed (an empty window is measured and subtracted; the scout's 66/359/1,260 include them). m4's
init noise is +-5 allocations of 416,000. The probe is imported by nothing (`lung-agent` never reaches it): it adds no executed or handler mass.

## Per-call numbers (lung-agent usage)
`lung-agent usage JOURNAL` opens the journal read-only and prints a table (one row per call, each row also showing `t_s`,
seconds since the first response, and the route that served the call), the totals, **the one number: the share of wall
time in model inference**, and the split of the rest. Each model call appends one `usage` record (about 200 bytes,
never expired; a failed call too, `ok=false`, no tokens) and each verifier (finish gate) run a `gatetime` record (`ms`
wall) that belongs to the call that finished; a row is one step — tools + harness + wait + model latency between the
previous response and this one — so the rows add up to the wall time of the run plus the gates (all times whole ms of
the harness's monotonic clock; the first call's `h` is 0). The `usage` fields:
- `p` prompt, `c` cached, `o` completion, `r` reasoning (null when the provider does not report it) tokens, `u` cost
  units, `m` model latency ms (request sent to response complete), `h` harness ms, `w` retry-wait ms, `n` tool calls in
  the reply;
- `at` the wall clock at the response (ms since the Unix epoch), `mo` the monotonic clock at the response (ms, so the
  request was sent at `mo - m`), `pv` the route, the backend that served the call (null where the provider names none);
- `t` the tools that ran **before** this call, since the previous response: `{ms wall, conc ran concurrently, per
  [(tool, ms)]}` (`conc` is false today: a batch runs one after another).
