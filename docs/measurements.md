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
