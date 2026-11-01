# Study: OpenAI Codex (`~/src/ext/codex`)

The path given, `sdk/python/src/openai_codex`, is a **client** of the Codex app-server (JSON-RPC). It shows
the public protocol; the loop itself is `codex-rs/core/src/session/turn.rs` (3.6k lines) plus
`responses_retry.rs`, `tools/{parallel,orchestrator}.rs`, `session/input_queue.rs`, `protocol/src/error.rs`
and the agent/multi-agent code under `core/src/agent`. Read: the SDK (`api.py`, `_run.py`, `retry.py`,
`errors.py`, `_goal.py`, `_message_router.py`, `_approval_mode.py`, `_sandbox.py`) and the core files above.

## Shape
`run_turn` loops over **sampling requests** ("steps"). Each step captures a `StepContext` once, so the
advertised tools, context and call resolution agree for that request; tool calls stay bound to the step that
advertised them. The loop ends when the model needs no follow-up (no tool calls, no pending input). Like pi, there is **no
iteration cap**; the bounds are **token-denominated**: context-window rollover (compaction), a **shared rollout
token budget** across the agent tree, and account usage limits.

## What Codex does that lung's spec does not yet say

1. **Hierarchical budget and depth/concurrency quotas, enforced by the runtime.** `record_usage` charges every
   agent's usage to one shared rollout budget (`SessionBudgetExceeded`, non-retryable); a *reminder* with remaining
   tokens is injected into context when low; `agent_max_depth` bounds spawn depth; `agent_execution_limiter`
   bounds concurrent threads (`max_threads`); agents have path identities (`AgentPath`). This is lung's
   mandate/attenuation and the Teleport/Anthropic swarm lessons as shipped code. Property: *the sum of a
   subtree's usage never exceeds its mandate; depth and live-agent count never exceed their caps.*
2. **Mailbox as a first-class input path.** Inter-agent messages and user steering share an `InputQueue` with
   *delivery phases* (deliver into the current turn, or defer to the next), *trigger* mail (starts a turn when idle)
   versus *queue-only* mail, and a rule that steering takes precedence. A steer arriving mid-sampling fires a
   `preempt` token that cancels the in-flight request so the input is not delayed; the loop then continues. After a
   compaction the drain is deliberately deferred. Properties: *no input is lost; delivery order is the acceptance
   order; a notification never wakes an idle agent unless it is trigger mail.*
3. **Input is durable before it is sampled, on every failure path.** The user's input is recorded (`PersistContext`:
   `TurnStart`, `Standard`, `SteeredUserInput`) even when pre-sampling compaction, MCP startup or abort fails;
   a failed *post-turn* compaction preserves the completed answer. Properties: *a failure after acceptance never
   drops the accepted input or a completed answer.*
4. **A per-variant retry table over ~45 error kinds.** Never retry: aborted, interrupted, budget, quota, usage limit,
   invalid request/image/prompt, context window exceeded (handled by compaction instead), model not found, policy
   (cyber/bio/misalignment), sandbox, auth refresh failed, tool collision, fatal. Retry only per **server advice**:
   server overloaded, policy capacity, retry-limit. Retry with backoff: stream, content filter, in-stream rate
   limit, timeouts, unexpected status, connection, 5xx, io/json. Details lung must copy: a server `Retry-After`
   **deadline is never undercut** (even when falling back WebSocket -> HTTPS, "a transport change must not bypass
   the server's retry deadline"); a content-filter retry **changes the context** (developer guidance is appended)
   instead of replaying the same request; exhausted retries keep the server's advice, scoped by turn id, for the next
   attempt; an opt-in unbounded connection retry exists (5 s doubling to 60 s) but never for internal sessions.
5. **Compaction has phases and invariants.** `PreSampling`, `MidTurn`, `PostTurn`, `StandaloneTurn`; reasons;
   *background* compaction prepared while the model works (`take_ready`); remote (server-side) compaction;
   a token-budget **reset** that rolls to a new window without summarizing. `ContextWindowExceeded` is terminal for the
   sampling layer and recovered by the turn loop **once per model step** ("so ineffective compaction cannot loop").
6. **Tool runtime.** A reader/writer gate: tools that support parallel calls take a shared lock, all others an
   exclusive one, so non-parallel tools serialize against everything. Results come back in call order
   (`FuturesOrdered`). Each call carries a cancellation token; a cancelled call yields an explicit
   `AbortedToolOutput` so **the model always sees a result** (pairing holds under abort). Some handlers declare
   `finishes_on_cancellation` (must complete, e.g. a commit). Errors split into *fatal* (abort the turn) and
   *recoverable* (returned to the model as a failure result). **Duplicate effective tool names are a hard error**
   (`ToolCollision`), not last-wins.
7. **Approval and sandbox orchestrator.** Per call: approval requirement from policy (`never` | `on-request` |
   ...) and a sandbox from presets (`read-only`, `workspace-write`, `full-access`; filesystem and network policy,
   protected metadata paths). The first attempt runs sandboxed; **on a sandbox denial, escalation needs a fresh review**
   ("approval applies to the reviewed authority"). Network access is approved per host. `auto_review` is an LLM
   **guardian** with its own token budget that **fails closed** and is retired when its budget is exhausted;
   `deny_all` is `never`. This is lung's capability gate plus a judgmental gate (Het's judge) in one place.
8. **Hooks at loop boundaries.** Session start/stop, pre/post tool use, async hooks drained at boundaries. A *Stop*
   hook may block stopping and inject a continuation prompt; `stop_hook_active` is passed back so the hook cannot
   re-block forever (continuation by hook is bounded to one round per stop). Unattended internal loops reject Stop-hook
   blocks.
9. **Replay.** `rollout_reconstruction` rebuilds state from the persisted rollout; `daemon_recovery` resumes. Same
   idea as lung's journal; the reconstruction logic is the property target.
10. **SDK-visible semantics.** A turn is `TurnHandle{steer, interrupt, stream}` with status
    `completed | interrupted | failed`. Assistant items carry a **phase** (`commentary` vs `final_answer`); the result's
    `final_response` is the last `final_answer`, else the last message with unknown phase. Overload retry helper: 3
    attempts, 0.25 s doubling to 2 s, +-20% jitter, only for overload errors. A **goal** spans multiple turns with a
    status machine `active | paused | blocked | usage_limited | budget_limited | complete`; interrupting a goal
    operation pauses it. These statuses are a vocabulary check for lung's chief/steward/crew work-item lifecycle:
    add `paused`, `usage_limited`, `budget_limited` to commissioned/working/blocked/needs-decision/failed/succeeded.
11. **Multi-agent tools.** `spawn_agent`, `send_input`, `wait_agent`, `interrupt_agent`, `close_agent`,
    `resume_agent`, `list_agents`, `followup_task`; a shared **message board** as a coordination plane whose
    adapter "never starts or restores recipients and never queues a notification for an idle agent".

## Requirements this adds (see `loop-coverage.md`)
A. Subtree budget accounting, reminder, hard stop; depth and live-agent caps.
B. Mailbox delivery phases, trigger vs queue-only mail, steering precedence, preemption of an in-flight call.
C. Accepted input and completed answers survive any later failure.
D. Per-class retry policy (add: server deadline never undercut; content-filter retry alters context; advice kept per turn).
E. Compaction phases; once per step; summaries preserve call/result pairs; background and reset variants.
F. Tool gate: parallel-capable vs exclusive; abort yields an explicit result; fatal vs recoverable; name collision hard error.
G. Approval + sandbox: policy x preset, first attempt sandboxed, escalation = fresh review, per-host network approval,
   guardian budget fail-closed.
H. Bounded hook continuation (one round per stop).
I. Phase on assistant output; final-answer selection rule.
J. Goal/mission statuses incl. paused, usage_limited, budget_limited.
