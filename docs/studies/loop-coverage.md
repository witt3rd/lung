# Loop coverage matrix

One row per behaviour an agent tool loop must get right. Columns: how rung and pi handle it, and lung's
status. Status: **spec+proof** (in `spec/`, proved), **impl** (runs, not proved), **todo**, **n/a**.
One column per harness studied (see `docs/studies/`): rung, pi, codex, opencode.

| Concern | rung | pi | codex | opencode | lung |
|---|---|---|---|---|---|
| Iteration cap | yes (`max_iterations`) | none | none (token-bounded) | `steps` per agent; at limit tools off + prompt | spec+proof |
| Call budget + grace + final text-only call | yes | none | shared rollout token budget + reminder | max-steps final step; cost/budget meters | spec+proof |
| Failure taxonomy (closed) | `FailureKind` 12, `ProviderClass` 11 | string patterns on `errorMessage` | ~45 `CodexErrorDetails`, typed per-variant retry table | `AIError` reasons (RateLimit, ProviderInternal, Transport, InvalidProviderOutput, ...) + `SessionError` | spec+proof (rung's) |
| Retry transient provider errors | in LlmCall, 3 attempts, Retry-After, jitter | session layer, `maxRetries`, 60 s cap, no jitter | per-variant policy; server deadline never undercut; transport fallback | 2s..10s x10 jittered; retry-after floor, 15 min cap; timeouts <=3; hook override sanitized | spec+proof (3 attempts, delay bound); jitter in runtime |
| Non-retryable limits (quota/billing) tested first | by class | regex list first | by variant (quota, usage limit, budget) | by reason; `x-should-retry` header | by class |
| Cancellation | shared flag checked before call and around tools | `AbortSignal` through loop and tools; abortable retry sleep | `CancellationToken` per turn/call; aborted call returns explicit output | coordinator `interrupt` acks at once, cleanup async; tools interrupted, results aborted | **todo** (design: sticky flag + HTTP abort) |
| Messages arriving mid-run | n/a (one turn) | steer / followUp queues, modes | input queue: phases, trigger vs queue-only, steer precedence, preempt | inbox: `queue` vs `steer`, doorbell, controls via inbox | **todo, current behaviour drops them (bug)** |
| Tool batch: every call gets one result, in order | yes | yes (parallel path ordered; sequential path breaks on abort) | yes (`FuturesOrdered`, `AbortedToolOutput`) | yes (aborted / result-missing / invalid-args results) | **todo** |
| Parallel vs sequential tool execution | sequential | parallel default, per-tool override | shared/exclusive gate per tool | pipelined: start as call events stream in | todo |
| No execution from truncated (`length`) message | not found | yes (fail all calls) | not found | yes (`pendingCalls` returns none on length) | **todo** |
| Tool pipeline total (unknown/invalid/blocked -> error result) | yes | yes | recoverable vs fatal split | yes (typed Tool.Error; defects fail step) | todo |
| Permission/capability hook, also for nested calls | roster scopes | `beforeToolCall`, `runToolCall` | approval policy x sandbox preset; guardian | ruleset last-match-wins, all-allow/any-deny, unattended deny | todo (capabilities) |
| `terminate` from tools | no | all-results rule | stop hook (bounded, one round) | `answerTool` ends the loop | todo |
| Doom-loop detection | streak 3, warn then stop, wait floor | none | not found | v1: permission action `doom_loop`; v2 none | todo (needs tools) |
| Overflow recovery | elide oldest tool results, progress-guarded; then fail | one compact-and-retry per turn | compact once per step, 4 phases, background/remote/reset | compact before durable output, once per step | todo |
| Overflow detection incl. silent / zero-output length | classification string | patterns + silent + length-zero | typed `ContextWindowExceeded` | `isContextOverflowFailure` | todo |
| Compaction threshold | 80% window | window - reserve | per-scope token limit, post-turn threshold % | reserve max(15%,16k); precompute at 85% | todo |
| Cut points never split call/result | yes (user-message boundary) | yes (valid cut points, split turns) | in compaction code (not read) | keep tail by `keepID` | todo |
| Partial summary rejected | `Refused` outcome | length-stop summary rejected | not read | not read | todo |
| Redaction at every door | `redact.rs` | n/a found | not read | not read | todo |
| Session/journal as source, context as projection | JSONL lines replayed | session tree + projection | rollout + reconstruction | SQLite events + projector | spec+proof (journal replay); projection todo |
| Failed attempts tombstoned, not deleted | n/a | yes | n/a | `RetryScheduled` events; failed assistant kept | todo |
| Tool set journaled for replay | n/a | system-message deltas | step context snapshot | instruction state / tools per step | todo |
| Credentials resolved per request | env/OAuth refresh | `getApiKey` per call | auth manager, refresh | integration connection resolve | todo |
| Nested agent as tool | `task`, depth 1 | `nested-tool-calls.ts` | `spawn_agent` family, depth cap, thread cap | subagent child sessions | todo (crew commission) |
| Usage accounting | accumulated on result | per message | per-thread + shared budget | summed per step, cost, context=latest | todo |
| Subtree budget accounting, low-budget reminder, hard stop | per-turn budget only | none | shared rollout budget across the agent tree | workspace dollar budgets, meters | **todo** (mandate attenuation) |
| Depth cap and live-agent cap | depth 1 | n/a | `agent_max_depth`, `max_threads` | not read | **todo** |
| Accepted input / completed answer survive later failures | n/a | partial | recorded before sampling on every path; post-turn compaction failure preserves answer | durable inbox; write-ahead claim; resume on restart | **todo** |
| Server retry deadline never undercut | `retry_after` honoured | not at agent level | yes, also across transport fallback | retry-after is a floor (capped 15 min) | spec+proof (delay uses retry-after); deadline invariant todo |
| Retry that changes context (content filter) | no | no | developer guidance appended | continue-after-interruption prompt (new assistant msg) | todo |
| Approval + sandbox; escalation needs fresh review | n/a | `beforeToolCall` | orchestrator, guardian, per-host network | permission ask/allow/deny + saved rules | todo (capabilities) |
| Guardian (LLM reviewer) budgeted, fail-closed | n/a | n/a | yes | n/a | todo (judgmental gate) |
| Bounded hook continuation | n/a | `finishTurn` continue | Stop hook once per stop (`stop_hook_active`) | idle hook may admit input | todo |
| Assistant phase (commentary vs final answer) | n/a | n/a | yes; final = last `final_answer` | n/a | todo |
| Goal/mission statuses | n/a | n/a | active/paused/blocked/usage_limited/budget_limited/complete | execution: succeeded / interrupted(user|shutdown) / failed | todo (work-item lifecycle) |
| Tool name collision | n/a | n/a | hard error | not read | todo |
| Shared coordination board never wakes idle agents | n/a | n/a | yes | n/a | todo (channels) |
| Settle in-flight calls on recovery (crash-only) | n/a | n/a | rollout reconstruction | **write-ahead claim; stale tools/compactions settled aborted** | **todo (Live after replay)** |
| One execution per actor; wake never lost (doorbell) | n/a | `isStreaming` guard | session task | run coordinator, coalesced wake scope | todo (scheduler) |
| Replay vs continue boundary (durable output started) | n/a | `omitRecoveryAttempt` | n/a | yes (`Retry` vs `Continue`) | todo |
| One-shot recovery flags per step | n/a | `_overflowRecoveryAttempted` | `guardian_budget_compacted` | `recoverOverflow`, `recoverContinuation` | todo |
| Output-limit continuation bounded | n/a | recoverable-length 1 retry | n/a | <=2 continuations, 3rd length fails | todo |
| Hook/plugin decisions treated as untrusted | n/a | extension runner | hooks | delay sanitized | todo (trust boundary) |
| Billed one-shot calls retry only if provably not run | n/a | n/a | n/a | yes | todo |
| Per-step workspace snapshot and revert | n/a | n/a | turn diff tracker | yes | todo (journal effects) |
| Compaction shrink ladder for the summarizer itself | n/a | n/a | n/a | 0.85/0.7/0.5/0.35 + transcript degradation | todo |
| Failed compaction: fail step vs preserve turn | `Refused` returns lines | error | preserve answer/input | fails the step | decide |
