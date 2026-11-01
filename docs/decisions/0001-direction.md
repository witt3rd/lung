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
- Fork = journal prefix + new identity; a crew member is commissioned from a snapshot.
- Workspaces are isolated until an explicit sync; merge semantics deferred.

## Composition: supervision tree + typed protocols
Hierarchical topology: **principal** (external root of trust) -> **chief** -> **stewards**
(one per project/domain, supervised by a chief) -> **crew** (elastic specialists, supervised by a steward). The tree is **enforced by the runtime** (hierarchy only in a
prompt does not hold — Anthropic multiagent study).

**Channel rule (a theorem of the runtime, not a convention):** actors `a` and `b` may
exchange messages iff they are **parent/child or siblings** (same parent). Hence:
- chief <-> its stewards; stewards <-> each other (siblings under the chief);
- steward <-> its own crew; crew <-> each other (siblings under one steward);
- **crew never talk across steward branches**, and crew do not talk to the chief
  directly: cross-branch needs go up to the steward, sideways between stewards, and down.
Nothing else is routable; a channel is created by the runtime from the tree, never by an agent.
Cross-branch crew access to the same resource is mediated by exclusive ownership (below).

**Principal, chief, mandate.** A *principal* is a human (the captain) or external authority:
outside the runtime, no `step`, authenticated by credentials agents cannot forge. A **chief is an
actor holding a mandate directly from a principal**. Chiefs are the principal's children, so they
are **peers automatically** by the same rule (peer chiefs may coordinate; across nodes they are
siblings under one principal, or under peer principals via an explicit grant). A chief differs from
a steward in what it holds, not in the channel rule: (1) a **mandate**: bounded authority (budget,
capabilities, resource ownership) granted by the principal; everything below is an *attenuation* of
it (no amplification; disjoint across chiefs unless the principal says otherwise); (2) the only
principal-facing interface (takes commissions from, reports to, a principal); (3) last-resort
supervision of its subtree. A chief is a unit of **authority delegation, not location**: placement
and leases decide the node; one chief's subtree may span nodes.
**Root supervisor:** a small fixed runtime component, not an agent (no model, no untrusted-text
`step`), that restarts chiefs and enforces mandates. It is the most heavily verified component.
Tree depth is not fixed: roles are named types (distinct spec obligations) but channel and mandate
rules are written over a tree of any depth.

Commission is a message down; reports (`succeeded`, `failed`, `blocked`, `needs-decision`)
are messages up; restart policy is part of the spec. The work-item lifecycle (commissioned,
working, blocked, failed, succeeded, needs-decision) is a typed protocol **between two
actors** (delegator, delegatee), separate from an agent's own control state. Fleet = the same
structure across nodes with leases (no agent runs on two nodes).

## Swarm threat model
Every agent is potentially adversarial; every channel is an attack surface.
(Teleport swarm-security lessons; Anthropic multiagent systems.)
Mechanism-level, provable:
| Concern | Property |
|---|---|
| Identity | runtime stamps sender; `Send` has no agent-settable sender; per-actor identity; never read from agent text |
| Isolation != independence | all channels derived from the tree (parent/child or sibling only) and typed; noninterference modulo declared channels; no ambient shared state |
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

## Bounding the loop (decision, 2026-11)
No iteration-count cap. The studies (pi, Codex: none; rung, opencode: a soft cap) show caps are a proxy for
the real bounds. lung bounds an agent by: (1) a **token-denominated budget** that every model reply must debit
by at least one unit, with a final text-only call once the budget is down to its reserve and a one-shot grace
call (`loop_call_spends`: each loop-issued call strictly lowers what is left to spend, so termination follows from
the budget); (2) a **progress requirement** on repetition (rung's doom-loop watch, prime-agent's
"failing gate not re-run over an unchanged workspace"), added with tools; (3) **wall-clock** bounds that come from
per-call deadlines, bounded retry and the budget, plus mandate deadlines; (4) the **mandate's subtree budget**
(Codex's shared rollout budget). A host may still impose its own limits as `budgetExhausted`.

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
2. Walking skeleton: **a principal stub, a chief (with mandate), two sibling stewards and a crew member under each, plus a root supervisor (commission/report, sibling and parent/child channels, a refused cross-branch send)** with runtime-stamped
   identity, in Lean, extracted to C; 10k stub actors in one arena; measure bytes/actor.
3. Loop spec (events, effects, budget/pairing invariants); `LlmCall` retry kernel.
4. Journal + replay (observation/effect entries, reversibility). 5. Context, compaction, redaction.
6. Tools/capabilities and channels. 7. Fleet leases and placement.
Rung stays the reference implementation; claims port by need.
