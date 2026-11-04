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
