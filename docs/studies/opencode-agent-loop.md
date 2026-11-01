# Study: opencode (`~/src/ext/opencode`)

Read: `packages/ai/src/loop.ts`; `packages/core/src/session/{runner/step.ts, runner/llm.ts, runner/retry.ts,
run-coordinator.ts, execution.ts, inbox.ts (head), compaction.ts (design, constants)}`; `core/src/{model-retry.ts,
permission.ts, usage-limits.ts}`. Effect-TS, SQLite-backed. Of the three harnesses studied so far this is the one most
explicit about **durability and recovery**, and its step loop is a small closed ADT.

## Shape
Three nested layers. A **coordinator** serializes one execution per session key. An **execution** drains the
session's inbox until idle (`drain`), one **step** at a time (`runStep`). A **step attempt** (`SessionStep.attempt`)
streams one model response, runs its tools, and returns an `Outcome`:

`Completed{needsContinuation} | Retry | Continue | RecoverFull | Compacted | OutputLimit`

`runStep` is a loop over outcomes with two **one-shot recovery flags** (`recoverOverflow`, `recoverContinuation`),
so no recovery can repeat.

## What opencode does that lung's spec does not yet say

1. **Write-ahead claim + settle-on-restart.** Starting a turn records a durable "in flight" claim in the same
   transaction as the started event. A normal terminal releases it; a *shutdown* interruption deliberately keeps it so
   the next server start resumes the turn. A claim with no terminal is "the signature of a process that died without
   teardown ... recovery is a property of the database, never of a shutdown hook". On the next drain, `settleStaleCompactions`
   marks any compaction still `running` as failed (`compaction.interrupted`) and `settleStaleToolCalls` marks any tool
   call still `streaming`/`running` as aborted ("Tool execution interrupted"). **lung gap:** replay rebuilds the
   world, but an agent that was `awaitLlm` at the crash has its call lost. Recovery must *settle* every in-flight
   request (fail it as `interrupted`/`transport` or re-issue it deliberately), or Live is false after recovery.
2. **Run coordinator = one execution per key, with a doorbell.** `wake` on an idle key starts an execution; on an
   active key it records `pendingWake`, widest scope winning (`input` subsumes `steer`), and the execution drains
   again instead of ending ("the doorbell closes the gap between a drain's last eligibility check and the idle
   transition, since those cannot be one atomic step"). `interrupt` acknowledges immediately, clears the doorbell, and
   lets cleanup finish asynchronously; a late wake starts a successor. This is the scheduler-level twin of lung's
   no-lost-wakeup invariant. Properties: *at most one execution per actor; a wake is never lost; an interrupt claims
   only the wakes recorded before it.*
3. **Inbox with delivery classes.** Items are `user`, `media`, `synthetic` (runtime-injected user text),
   `compaction`, `move`. Delivery is `queue` (picked up at the idle boundary) or `steer` (promoted at a step boundary
   mid-work). `promote` takes steers first, and one queued input only when none wait. Controls (manual compaction,
   session move) travel through the same inbox, serialized per session by a keyed mutex. Same shape as Codex's input
   queue; opencode adds *controls as inbox items*.
4. **The idempotence boundary: has durable output started?** Before any output: a transient failure **replays the
   whole request** (`Retry`); overflow triggers compaction (`Compacted`). After output started: replaying would
   duplicate, so the loop inserts a synthetic "previous response was interrupted, continue without repeating" message and
   starts a **new** assistant message (`Continue`). If the provider says the request must be resent in full
   (`retry-full`), continuation is disabled for the rest of the step (`RecoverFull`). Property: *no recovery replays
   after output began; each recovery kind happens at most once per step.*
5. **Output-limit handling is bounded continuation.** On `finish == length` the loop injects "do not recap; break the
   remaining work into smaller pieces" and continues; **three consecutive assistant length-finishes fail the step**
   (`output-limit`): at most two continuations. Tool calls from a `length` response are not executed (as pi).
6. **Retry schedule.** Exponential from 2 s capped at 10 s, 10 retries, jittered. A provider `Retry-After` is a **floor**
   (`max(schedule, retryAfter)`), itself capped at **15 min** "so a hostile or buggy retry-after cannot stall a call for hours".
   Timeouts get only 3 retries ("a timed-out attempt already waited minutes"). A plugin hook may override the decision;
   the result is **sanitized** (non-finite or negative delay falls back to the schedule): hook output is untrusted
   input. **One-shot calls billed per attempt** (title, summaries) retry only when the provider clearly did not run
   them: rate limit, 503/529, connection refused/not found, with an `x-should-retry` header override; at most 3.
7. **Tools run while the response streams.** Each tool call starts in its own fiber as soon as its call event is
   published, not after the response ends; results are gathered at the end. A user **decline** (permission) interrupts
   the step: other running tools are interrupted and every unsettled call is failed with "The user declined this tool
   call"; on location shutdown the message says so. A provider-executed tool whose result never arrives is failed
   `tool.result-missing`. Tool output is truncated before it enters context. Typed `Tool.Error` becomes a tool failure;
   defects fail the step. Invalid-JSON arguments become an error result (call replayed with empty input) so every call
   still has a result.
8. **Max steps** (agent setting): at the limit the request keeps its tool definitions (to preserve the provider's
   cached prefix) but sets `toolChoice: none` and appends a max-steps prompt; any tool call is rejected with "Tools are
   disabled after the maximum agent steps". Cf. rung's final text-only call.
9. **Permission rules.** `evaluate(action, resource, rulesets...)` takes the **last matching** rule (wildcard match on
   action and resource); effects `allow | deny | ask`. A multi-resource request is allowed only if *every* resource is
   allowed and denied if *any* is. `Unattended` rules settle requests that would ask when nobody is present: anything
   not allowed is denied; configured denies still win. User replies can carry feedback (`CorrectedError`: the feedback
   becomes the tool error text). v1 had `doom_loop` as a permission action (ask/allow/deny), i.e. repeated identical calls
   asked the user; v2 core has no doom-loop detector.
10. **Per-step snapshots.** A workspace snapshot is captured concurrently at step start (it only has to exist before a
    local tool runs) and again at step end; the changed file list is recorded on `Step.Ended`; sessions can revert.
    Cf. Delta's rewind.
11. **Compaction design.** Trigger from an estimate = provider-measured usage at the latest response + estimated text
    since. Reserve = max(15% of window, 16k). Keep a tail of recent tokens verbatim (15k) referenced by `keepID`.
    **Background pre-compute** at 85% of the window (min 64k tokens), at most 2 consecutive background failures, with a
    tail-size limit so a swapped-in summary does not leave the context near the threshold. The summarizer's own overflow is
    handled by **shrink steps** (0.85, 0.7, 0.5, 0.35 of the transcript) and a **degradation ladder** for the transcript
    (clip outputs, remove outputs, user text only, omitted). Outcome `skipped | completed | failed`; a failed
    compaction **fails the step** (contrast Codex, which preserves the turn). Overflow compaction runs only before
    durable output and only once.
12. **Background work and idle hook.** Outstanding background jobs are tracked; when a session would go idle a plugin
    hook (`experimental.idle`) may admit input to keep it working. Subagents are child sessions; a stale-tool
    message names the child session id.
13. **Cost.** Usage is summed across steps (context size is the *latest* call, not a running total) with cost from model
    pricing; workspace budgets (per scope, per period, dollars) and rolling/weekly/monthly meters can mark a user
    rate-limited.

## Requirements this adds (see `loop-coverage.md`)
A. On recovery, settle in-flight LLM calls, tool calls and compactions (fail as interrupted); proof that Live holds
   after recovery. Write-ahead claim; shutdown keeps it, crash is detected by claim-without-terminal.
B. Scheduler doorbell: one execution per actor, coalesced wakes with widest scope, interrupt claims earlier wakes.
C. Inbox delivery classes `queue`/`steer`; controls through the inbox.
D. Replay-vs-continue boundary at "durable output started"; one-shot recovery flags per step.
E. Retry-after as a floor with a 15-min cap; timeout retry cap; hook decisions sanitized; billed one-shot calls retry
   only when provably not run.
F. Output-limit continuation bounded (2); no tool execution from `length` responses.
G. Tool pipelining during streaming; decline interrupts the step with explicit aborted results; result-missing.
H. Permission ruleset semantics: last-match-wins, all-allow / any-deny, unattended mode, user correction text.
I. Per-step workspace snapshot and revert.
J. Compaction: estimate = measured + estimated; reserve and tail; background pre-compute with failure cap; shrink ladder;
   decide whether failed compaction fails the step or preserves it.
