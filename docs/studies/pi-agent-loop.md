# Study: pi's agent loop (`~/src/ext/pi/packages/agent`, `coding-agent/src/core`)

Read in full: `agent/src/agent-loop.ts` (959 lines), `agent.ts`, `types.ts`; in
`coding-agent/src/core`: the retry and compaction paths of `agent-session.ts` and `compaction/compaction.ts`;
in `ai/src/utils`: `retry.ts`, `overflow.ts`. Purpose: find behaviours lung must cover and
properties worth proving. Comparison columns: rung (`rung-std/src/agent.rs`) and lung's current spec.

## Shape
Two layers. The **loop** (`agent-loop.ts`) is small: outer loop (follow-up messages) over inner loop
(tool batches + steering). Retry, overflow recovery and compaction are **outside** it, in the session
layer that reacts to a finished run (`_handlePostAgentRun`). The loop ends on `error` or `aborted`;
the session decides to retry. rung does the reverse: retry lives in the single-call ladder.

## What pi does that lung's spec does not yet say

1. **Two input queues for messages arriving mid-run.** `steer()` is delivered at the next turn
   boundary (between tool batches); `followUp()` is delivered only when the agent would otherwise
   stop. Each has a mode (`one-at-a-time` | `all`) so one steering poll never delivers two messages
   in one turn. **lung gap (a real bug):** `agentStep` handles a `deliver` outside `idle` as `(s, [])`,
   i.e. the message is consumed and silently dropped. Messages arriving while awaiting a call must be
   buffered in the agent and delivered at the next turn boundary. Property: *no delivered message is lost*.
2. **Tool batches.** An assistant message may hold several tool calls. Parallel by default, sequential
   if the config says so or any called tool is marked sequential. Results are emitted **in call order**
   regardless of completion order. Property: *every tool call in an assistant message gets exactly one
   result before the next model request*. pi's sequential path `break`s on abort and leaves later calls
   without results (harmless there because the run ends, but lung must not rely on that).
3. **Never execute tool calls from a truncated message.** On `stopReason == "length"` pi fails *all*
   calls in the message with an explanatory error result, because its best-effort JSON salvage can
   produce arguments that parse and validate but are silently incomplete. Property: *no tool executes
   from a message whose stop reason is `length`*.
4. **Per-call pipeline that never throws.** unknown tool -> error result; argument preparation; schema
   validation -> error result; `beforeToolCall` may block with a reason (permission check); execute;
   `afterToolCall` may rewrite the result. Every failure becomes an `isError` tool result the model
   sees. `terminate` on a result ends the loop only if **all** results in the batch terminate.
   `runToolCall` lets a tool that invokes other tools re-run the same hooks, so permission checks
   apply to nested calls. lung: this is the capability gate; nested = the `task` tool.
5. **Retry is classification + bounded policy.** Non-retryable (quota, billing, subscription limits)
   is tested *first*, then a retryable pattern table (overloaded, 429, 5xx, network). Delay
   `base * 2^(attempt-1)` capped at 60 s, abortable sleep, counter reset on success. The failed
   attempt stays in raw history but is **omitted from the projection** (tombstone, not deletion).
6. **Overflow recovery is one compact-and-retry per turn.** Detection: ~20 provider error patterns
   plus *silent* overflow (`usage.input > window` on a successful stop) and *length-stop with zero
   output and input >= 99% of window*. Also "recoverable length" (stopped below the desired output
   limit). Guards: skip if the message came from a different model; skip if older than the latest
   compaction (stale usage); `_overflowRecoveryAttempted` allows exactly one attempt per turn, then
   a final error. Property: *overflow recovery runs at most once per turn*.
7. **Compaction** triggers when `contextTokens > window - reserve (16384)`; keeps `keepRecent` (20000)
   tokens; cut points only at valid message boundaries and split-turn aware (a cut never separates a
   tool call from its result); structured summary format; **a summarization that stopped on `length`
   is rejected** (partial text must never become a checkpoint); summarization has its own retry;
   a prompt submitted during compaction is rejected.
8. **Session = append-only tree; context = projection.** Compaction and context edits are entries;
   the model context is built by `buildSessionProjection`. This is exactly lung's journal-as-source and
   context-as-fold. Tool *loadout changes* are declared in the transcript (`toolsAdded`/`toolsRemoved`
   on system messages) so replay reproduces exactly the executable tool set. lung: the tool set must
   be a journaled input.
9. **Hooks as turn boundaries.** `prepareNextTurn` (swap model/thinking level, compaction),
   `prepareRequest`, `finishTurn` (`end` | `continue`), `agent_before_settle`. Credentials are resolved
   **per request** (`getApiKey`) so expiring tokens refresh.
10. **No iteration cap, no budget, no doom-loop detection in the core loop.** The inner `while` ends
    only when the model stops calling tools, a tool terminates, or the user aborts. Supervision is
    the human. For an autonomous swarm this is the missing bound; rung (cap + budget + grace + doom
    watch) and lung (cap + budget + grace) are stricter.

## Requirements this adds to lung (tracked in `loop-coverage.md`)
A. Buffer messages arriving mid-run; steering vs follow-up delivery; one-at-a-time/all modes. (bug fix)
B. Tool-batch pairing invariant and result ordering; parallel/sequential per tool.
C. Refuse to execute any call from a `length`-truncated message.
D. Pre-execution pipeline as total: unknown tool / bad args / blocked -> error result.
E. `terminate` semantics (all-results).
F. Overflow: detection classes incl. silent and zero-output length; exactly-once recovery per turn;
   stale-usage and model-change guards.
G. Compaction: reserve-based threshold, valid cut points never split a call from its result, partial
   (length) summaries rejected, prompt during compaction rejected.
H. Tombstones: failed attempts omitted from projection, kept in the journal.
I. Tool set is journaled; credentials resolved per request.
J. Provider `Retry-After`: pi's agent-level `retryDelayMs` ignores it (the provider layer in
   `provider-retry.ts` handles it); lung honours it (done).
