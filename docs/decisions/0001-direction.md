# 0001 — Direction: a verified bare-metal agent harness

Status: accepted (captain, 2026-11). Supersedes the "port rung's ladder" framing.

## Decision
lung is a **verified bare-metal agent harness**, rebuilt from rung's *agent*
(`rung-agent-core`, `rung-std::agent`), not from rung's formalism.
Lean 4 is the proof/control plane; C23 the substrate (lean4c.md).

- **Goal:** correctness first; scale to 1000s of concurrent agents (swarm), each
  mostly waiting on an LLM; rock-solid uptime; small per-agent memory.
- **Not goals:** porting `ladder!`/`theory!`/rung-ct. The state-machine guarantee
  comes from Lean's indexed types; the category-theory vocabulary stays in rung's notes.
- **Kept from rung (as design rules, not machinery):** (1) evidence is not
  constructible outside the transition that earns it; (2) decidable vs judgmental
  claims — Lean settles the former, the spec-diff council the latter.

## Verification surface (everything, in priority order)
| Area | Properties to prove (sketch) |
|---|---|
| Agent loop | total step function; iteration/budget cap holds; every tool call paired with exactly one result; cancel/interrupt reaches a terminal state |
| Context / ambient memory | bounded size; compaction preserves protected suffix + call/result pairing; provenance retained; redaction: no secret survives; prefix-stability for cache |
| Tool calling | capability-gated (proof-carrying actions); args parsed by a total verified parser; timeout => typed failure |
| Errors | closed failure taxonomy (no unclassified failure); retry bounded; no panic on the hot path |
| Uptime | crash-only: each transition journaled; replay of the journal reconstructs state; per-agent arena isolation |
| Fleet | lease/ownership of agents as a protocol with proved safety (no agent run by two nodes); conservation of budget |

## Architecture seams
- Agent = explicit state machine `step : State -> Event -> State x List Effect`
  (Lean has no coroutines; this is the stackless-coroutine shape of lean4c §5.1).
  Pure core, effects interpreted by the C substrate. Settle effect typing on the first real ladder.
- Per-agent resident state tiny (target < 256 B); context lives out-of-line (mmap / SQLite WAL).
- LLM output and tool args are adversarial input: parsers (JSON, SSE) are in-scope proof targets.
- TLS/HTTP2 stay behind `@[extern]` and are recorded in `docs/trust-boundary.md`.

## Risks (to answer early, not late)
1. Lean's runtime allocates (RC, boxing): FBIP/zero-alloc on the hot path must be shown, not assumed.
2. Memory per idle agent at 1000s: measure with a stub agent before proving anything big.
3. Spec vacuity: the loop spec is the thing humans/council must get right.
4. The unverified shell (TLS, sockets) bounds real uptime; supervision/restart is the answer, not proof.

## Staging (each step lands alone)
1. Toolchain (elan, lake) + Tier 1 gate.
2. Walking skeleton: stub agent (`Idle -> AwaitLLM -> Done`) in Lean, extracted to C, N=10k in one arena; measure bytes/agent.
3. Loop spec: events, effects, budget/pairing invariants. Then `LlmCall` retry kernel.
4. Context + compaction + redaction. 5. Journal/replay. 6. Tools/capabilities. 7. Fleet leases.
Rung stays the reference implementation; claims port by need, via the triage of rung props (G1-G15, ct) as we reach them.
