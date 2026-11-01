# 0001 — Direction: a verified bare-metal agent harness

Status: accepted (captain, 2026-11). Supersedes the "port rung's ladder" framing.

## Decision
lung is a **verified bare-metal agent harness** built around the **agent**
(from rung's `rung-agent-core` / `rung-std::agent`), not rung's formalism.
Lean 4 = proof/control plane; C23 = substrate (lean4c.md).

- **Goals:** correctness first; 1000s of concurrent, mostly LLM-waiting agents;
  rock-solid uptime; small per-agent memory; verification of everything
  mechanical: loop, context/memory, tools, errors, fleet coordination.
- **Not goals:** porting `ladder!`/`theory!`/rung-ct. Lean's indexed types give the
  state-machine guarantee; CT vocabulary stays in rung's notes.
- **Kept from rung as rules:** (1) evidence is not constructible outside the
  transition that earns it; (2) decidable vs judgmental claims — Lean settles the
  former, a separate-model spec/behavior council the latter (Het: judge != author).

## Prime abstraction: the verified actor
An agent is an **actor**: runtime-assigned identity, mailbox, private state, a pure
total `step : State -> Event -> State x List Effect` (the state machine is its
*behavior*, not the whole system). Effects are requested, never performed, by the core;
the C substrate interprets them.

Borrowed models:
- **Erlang/OTP:** share-nothing, supervision trees, crash-only recovery. Crashes come
  only from the substrate (TLS, OOM, node loss) since `step` is proven total.
- **Orleans virtual actors:** identity outlives memory; activate on demand, passivate
  when idle (an agent awaiting an LLM costs a mailbox slot); placement and leases.
- **Thread-per-core, share-nothing scheduling** (lean4c §2.1): each core owns its actors.
- **Delta threads (Zed):** the durable unit = conversation + isolated workspace in one
  ordered history; revert/fork/share are journal operations.

## Journal (context = fold over an event log)
Journal entries are **observations** (messages, tool results) and **effects**
(writes to the world), each effect typed **reversible / irreversible**. Every entry
carries sender identity, provenance and a trust label from the first version.
- Replay of the journal reconstructs state (crash-only; passivation is invisible).
- Rewind consistency: for any index i, conversation prefix and workspace snapshot agree.
- Revert states what it does with irreversible effects (refuse / compensate / past point of no return).
- Fork = journal prefix + new identity; a crewmate is commissioned from a snapshot.
- Workspaces are isolated until an explicit sync; merge semantics deferred.

## Composition: supervision tree + typed protocols
firstmate -> secondmates -> crewmates is a supervision tree **enforced by the runtime**
(hierarchy only in a prompt does not hold — Anthropic multiagent study). Commission is a
message; reports (`succeeded`, `failed`, `blocked`, `needs-decision`) are messages up;
restart policy is part of the spec. The work-item lifecycle (commissioned, working,
blocked, failed, succeeded, needs-decision) is a typed protocol **between two actors**,
separate from an agent's own control state. Fleet = the same structure across nodes
with leases (no agent runs on two nodes).

## Swarm threat model
Every agent is potentially adversarial; every channel is an attack surface.
(Teleport swarm-security lessons; Anthropic multiagent systems.)
Mechanism-level, provable:
| Concern | Property |
|---|---|
| Identity | runtime stamps sender; `Send` has no agent-settable sender; per-actor identity; never read from agent text |
| Isolation != independence | all channels declared and typed; noninterference modulo declared channels; no ambient shared state |
| Shared memory as collective | every shared read carries writer provenance + trust label, retained in context |
| Capability composition | authority is a graph; transitive closure bounded; no amplification by message passing; least privilege via proof-carrying actions |
| Correlated floods | per-actor quotas/admission control and jittered backoff in the runtime, not prompts; budget conservation |
| Name/resource collisions | runtime-namespaced resources by identity |
| Incompatible goals | exclusive ownership (<=1 writer per resource); conflicts escalate as `needs-decision`, bounded |
| Audit | complete tamper-evident journal of messages and effects |
Not provable (judgmental, monitored): collusion, conformity/correlated judgment, trust
calibration, purely semantic pooling across legitimate channels. Policy: bound blast radius,
make observable (journal), review with a different model than the author. Information-flow
labels require explicit declassification to combine sensitive items; the policy is judgmental.

## Verification surface
| Area | Properties (sketch) |
|---|---|
| Agent loop | step total; iteration/budget cap holds; each tool call paired with exactly one result; cancel/interrupt reaches a terminal state |
| Context / memory | bounded; compaction preserves protected suffix + pairing; provenance retained; no secret survives redaction; prefix-stable for cache |
| Tools | capability-gated; args via total verified parser; timeout => typed failure |
| Errors | closed failure taxonomy; bounded retry; no panic on hot path |
| Uptime | journal replay = state; per-agent arena isolation |
| Fleet | lease safety; budget conservation; supervision/restart bounds |

## Risks (answer early)
1. Lean allocates by default (RC, boxing): zero-alloc hot path must be measured.
2. Idle memory per agent at 1000s: measure a stub actor before proving big things.
3. Spec vacuity: the loop/actor spec is what everything trusts; council attention goes there.
4. Unverified shell (TLS, sockets) bounds uptime: supervision + crash-only restart.
5. Actor specs are easy to state loosely: fix a small delivery contract (ordered per sender/receiver pair, at-least-once, idempotent handling).
6. Irreversible effects cannot be rewound; the type must say so.
7. Rung-style TLS/HTTP/OAuth stay Rust/C behind `@[extern]` and are listed in `docs/trust-boundary.md`.

## Staging (each step lands alone)
1. Toolchain (elan, lake) + Tier 1 gate.
2. Walking skeleton: **two actors (commission/report) under a supervisor** with runtime-stamped
   identity, in Lean, extracted to C; 10k stub actors in one arena; measure bytes/actor.
3. Loop spec (events, effects, budget/pairing invariants); `LlmCall` retry kernel.
4. Journal + replay (observation/effect entries, reversibility). 5. Context, compaction, redaction.
6. Tools/capabilities and channels. 7. Fleet leases and placement.
Rung stays the reference implementation; claims port by need.
