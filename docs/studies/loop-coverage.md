# Loop coverage matrix

One row per behaviour an agent tool loop must get right. Columns: how rung and pi handle it, and lung's
status. Status: **spec+proof** (in `spec/`, proved), **impl** (runs, not proved), **todo**, **n/a**.
One column per harness studied (see `docs/studies/`): rung, pi, codex, opencode, prime-agent.

| Concern | rung | pi | codex | opencode | prime-agent | lung |
|---|---|---|---|---|---|---|
| Iteration cap | yes (`max_iterations`) | none | none (token-bounded) | `steps` per agent; at limit tools off + prompt | autonomous: max turns 12 | **dropped by decision (2026-11)**: bounded by budget, progress and time instead |
| Call budget + grace + final text-only call | yes | none | shared rollout token budget + reminder | max-steps final step; cost/budget meters | autonomous: max tokens 80k, 30 min, 3 continuations | spec+proof: token budget, every reply debits >= 1, grace call, final call at reserve; `loop_call_spends` is the termination argument |
| Failure taxonomy (closed) | `FailureKind` 12, `ProviderClass` 11 | string patterns on `errorMessage` | ~45 `CodexErrorDetails`, typed per-variant retry table | `AIError` reasons (RateLimit, ProviderInternal, Transport, InvalidProviderOutput, ...) + `SessionError` |  | spec+proof (rung's) |
| Retry transient provider errors | in LlmCall, 3 attempts, Retry-After, jitter | session layer, `maxRetries`, 60 s cap, no jitter | per-variant policy; server deadline never undercut; transport fallback | 2s..10s x10 jittered; retry-after floor, 15 min cap; timeouts <=3; hook override sanitized | +-20% jitter; failover chain; quota park | spec+proof (3 attempts, delay bound); jitter in runtime |
| Non-retryable limits (quota/billing) tested first | by class | regex list first | by variant (quota, usage limit, budget) | by reason; `x-should-retry` header |  | by class |
| Cancellation | shared flag checked before call and around tools | `AbortSignal` through loop and tools; abortable retry sleep | `CancellationToken` per turn/call; aborted call returns explicit output | coordinator `interrupt` acks at once, cleanup async; tools interrupted, results aborted | abort raced at every await; supervised abort + grace | spec+proof: sticky flag, highest priority, never lost, idempotent, ends `interrupted` whatever the call returns; HTTP abort and tool abort todo (S8 / tools) |
| Messages arriving mid-run | n/a (one turn) | steer / followUp queues, modes | input queue: phases, trigger vs queue-only, steer precedence, preempt | inbox: `queue` vs `steer`, doorbell, controls via inbox | steering / follow-up / continuation ladder | spec+proof: buffered in `pending`, delivered at the next turn boundary, never lost (`deliver_accounted`, `pending_kept`); steer (commissioner) vs follow-up (others) classes done |
| Tool batch: every call gets one result, in order | yes | yes (parallel path ordered; sequential path breaks on abort) | yes (`FuturesOrdered`, `AbortedToolOutput`) | yes (aborted / result-missing / invalid-args results) |  | **todo** |
| Parallel vs sequential tool execution | sequential | parallel default, per-tool override | shared/exclusive gate per tool | pipelined: start as call events stream in | parallel default, per-tool sequential (pi port) | todo |
| No execution from truncated (`length`) message | not found | yes (fail all calls) | not found | yes (`pendingCalls` returns none on length) |  | **todo** |
| Tool pipeline total (unknown/invalid/blocked -> error result) | yes | yes | recoverable vs fatal split | yes (typed Tool.Error; defects fail step) |  | todo |
| Permission/capability hook, also for nested calls | roster scopes | `beforeToolCall`, `runToolCall` | approval policy x sandbox preset; guardian | ruleset last-match-wins, all-allow/any-deny, unattended deny |  | todo (capabilities) |
| `terminate` from tools | no | all-results rule | stop hook (bounded, one round) | `answerTool` ends the loop |  | todo |
| Doom-loop detection | streak 3, warn then stop, wait floor | none | not found | v1: permission action `doom_loop`; v2 none | failing gate suppressed on unchanged workspace | todo (needs tools) |
| Overflow recovery | elide oldest tool results, progress-guarded; then fail | one compact-and-retry per turn | compact once per step, 4 phases, background/remote/reset | compact before durable output, once per step | drop error turn, compact once, re-issue; reset on new prompt | todo |
| Overflow detection incl. silent / zero-output length | classification string | patterns + silent + length-zero | typed `ContextWindowExceeded` | `isContextOverflowFailure` |  | todo |
| Compaction threshold | 80% window | window - reserve | per-scope token limit, post-turn threshold % | reserve max(15%,16k); precompute at 85% |  | todo |
| Cut points never split call/result | yes (user-message boundary) | yes (valid cut points, split turns) | in compaction code (not read) | keep tail by `keepID` |  | todo |
| Partial summary rejected | `Refused` outcome | length-stop summary rejected | not read | not read |  | todo |
| Redaction at every door | `redact.rs` | n/a found | not read | not read |  | todo |
| Session/journal as source, context as projection | JSONL lines replayed | session tree + projection | rollout + reconstruction | SQLite events + projector | recovery journal + session files | spec+proof (journal replay); projection todo |
| Failed attempts tombstoned, not deleted | n/a | yes | n/a | `RetryScheduled` events; failed assistant kept |  | todo |
| Tool set journaled for replay | n/a | system-message deltas | step context snapshot | instruction state / tools per step |  | todo |
| Credentials resolved per request | env/OAuth refresh | `getApiKey` per call | auth manager, refresh | integration connection resolve |  | todo |
| Nested agent as tool | `task`, depth 1 | `nested-tool-calls.ts` | `spawn_agent` family, depth cap, thread cap | subagent child sessions | `rlm.spawn`, own worker process, depth limit, ledger | todo (crew commission) |
| Usage accounting | accumulated on result | per message | per-thread + shared budget | summed per step, cost, context=latest |  | todo |
| Subtree budget accounting, low-budget reminder, hard stop | per-turn budget only | none | shared rollout budget across the agent tree | workspace dollar budgets, meters |  | **todo** (mandate attenuation) |
| Depth cap and live-agent cap | depth 1 | n/a | `agent_max_depth`, `max_threads` | not read | depth limit (admission), ledger bounds | **todo** |
| Accepted input / completed answer survive later failures | n/a | partial | recorded before sampling on every path; post-turn compaction failure preserves answer | durable inbox; write-ahead claim; resume on restart | queue snapshots in recovery journal | **todo** |
| Server retry deadline never undercut | `retry_after` honoured | not at agent level | yes, also across transport fallback | retry-after is a floor (capped 15 min) |  | spec+proof (delay uses retry-after); deadline invariant todo |
| Retry that changes context (content filter) | no | no | developer guidance appended | continue-after-interruption prompt (new assistant msg) |  | todo |
| Approval + sandbox; escalation needs fresh review | n/a | `beforeToolCall` | orchestrator, guardian, per-host network | permission ask/allow/deny + saved rules |  | todo (capabilities) |
| Guardian (LLM reviewer) budgeted, fail-closed | n/a | n/a | yes | n/a |  | todo (judgmental gate) |
| Bounded hook continuation | n/a | `finishTurn` continue | Stop hook once per stop (`stop_hook_active`) | idle hook may admit input | goal/autonomous continuation, bounded by limits | todo |
| Assistant phase (commentary vs final answer) | n/a | n/a | yes; final = last `final_answer` | n/a |  | todo |
| Goal/mission statuses | n/a | n/a | active/paused/blocked/usage_limited/budget_limited/complete | execution: succeeded / interrupted(user | goals (active, ...), continuation deferred behind descendants | shutdown) / failed | todo (work-item lifecycle) |
| Tool name collision | n/a | n/a | hard error | not read |  | todo |
| Shared coordination board never wakes idle agents | n/a | n/a | yes | n/a |  | todo (channels) |
| Settle in-flight calls on recovery (crash-only) | n/a | n/a | rollout reconstruction | **write-ahead claim; stale tools/compactions settled aborted** |  | **todo (Live after replay)** |
| One execution per actor; wake never lost (doorbell) | n/a | `isStreaming` guard | session task | run coordinator, coalesced wake scope |  | todo (scheduler) |
| Replay vs continue boundary (durable output started) | n/a | `omitRecoveryAttempt` | n/a | yes (`Retry` vs `Continue`) |  | todo |
| One-shot recovery flags per step | n/a | `_overflowRecoveryAttempted` | `guardian_budget_compacted` | `recoverOverflow`, `recoverContinuation` |  | todo |
| Output-limit continuation bounded | n/a | recoverable-length 1 retry | n/a | <=2 continuations, 3rd length fails |  | todo |
| Hook/plugin decisions treated as untrusted | n/a | extension runner | hooks | delay sanitized |  | todo (trust boundary) |
| Billed one-shot calls retry only if provably not run | n/a | n/a | n/a | yes |  | todo |
| Per-step workspace snapshot and revert | n/a | n/a | turn diff tracker | yes |  | todo (journal effects) |
| Compaction shrink ladder for the summarizer itself | n/a | n/a | n/a | 0.85/0.7/0.5/0.35 + transcript degradation |  | todo |
| Failed compaction: fail step vs preserve turn | `Refused` returns lines | error | preserve answer/input | fails the step |  | decide |
| Turn-end ladder: steer > follow-up > goal > autonomous | n/a | steer, follow-up | steering, mailbox | inbox steer/queue | yes + continuation | todo |
| Verifier gates the agent cannot end; progress required to re-run | n/a | n/a | stop hook (once) | n/a | shell gates, snapshot-suppressed | todo (decidable gate) |
| No continuation past unsettled descendants | n/a | n/a | n/a | background jobs outstanding | yes (goal deferral) | todo (structured concurrency) |
| Provider failover chain; permanent failures never walk it | n/a | n/a | transport fallback | n/a | yes, restore primary | todo |
| Quota park (wait exceeds cap) | n/a | n/a | usage limit stop | n/a | yes | todo |
| Supervised abort with grace + synthetic terminal | n/a | abort controller | cancellation token | interrupt acks, async cleanup | yes (compaction) | todo |
| One owner per identity; lease with pid + start id; stale reclaim | n/a | n/a | n/a | claim in DB | `owner.json` rename, guard lock | todo (fleet leases) |
| Process isolation per child agent | n/a | n/a | sub-agent threads | child sessions | worker process per child | design (arena/actor) |
| Revival gate: stopped never revives; uncertainty never revives | n/a | n/a | n/a | claim + restart resumes | 4 vetoes, skew bound | **todo (recovery spec)** |
| Recovery fan-out paced | n/a | n/a | n/a | n/a | yes | todo |
| Journal durability: fsync, atomic batch, truncated tail skipped | n/a | n/a | rollout | SQLite | yes | spec+impl: fsync per record, hash chain, torn tail dropped, chain break fails closed (`replay_prefix_good`); signed chain head todo |
| Orphan-process journal and reap | n/a | n/a | n/a | n/a | yes | todo (tool processes) |
| Backpressure: typed refusal, never queued; internal waits | n/a | n/a | channel caps | n/a | yes (128/4096/32K) | spec+proof: typed `RefuseReason` (noChannel/full), refusal leaves no trace, a send never duplicates; completions use a reserved slot |
| Single-use short-TTL burn-before-check grants for peer channels | n/a | n/a | n/a | n/a | yes (10 s) | todo (channels) |
| Topology from an append-only bounded ledger; admission checks | n/a | n/a | thread registry | n/a | spawn ledger (32 MiB / 100k) | todo (supervision tree) |
| Tool-runtime protocol: order, one `done`, parked interrupt, caps | n/a | n/a | n/a | n/a | RLM kernel v3 | todo (tool spec) |
| Immutable base + gated, rollbackable supplements | n/a | n/a | n/a | n/a | continual harness | spec lock (spec/) analogue |
| Graceful drain, then force | n/a | n/a | n/a | shutdown keeps claim | yes (signal drain) | todo |
| Tool result bounded at admission, immutable after | caps; elide in one batch | 2000 lines / 50 KB per tool | token/byte `TruncationPolicy`, middle-out | `toolOutput.truncate` | output caps (1 MiB result, 6000 chars gates) | partial: inputs admitted only within `admitCap` (typed `oversized` refusal), sizes fixed at admission in `Payload.ref`; tool results todo |
| Full output kept out of line; live window truncated only | n/a | temp file + path | rollout keeps full payload | blob store | session files | design (journal + `Payload.ref`) |
| Request extends previous byte for byte (prefix invariant) | measured, defects fixed | affinity, retention, miss stats | incremental delta; named non-incremental reasons | identical values render identical bytes | n/a | spec+proof for the agent loop: `step_ctx_extends`, `request_extends` (context append-only; retry reissues the same context); `CacheBreak` events and journal-level `prompt_extends` todo; runtime check logs it each call |
| Context diffs not re-injection | tail-only volatile text | n/a | `WorldState` updates | n/a | n/a | todo |
| Prompt projection leaves history untouched | n/a | n/a | strip images, drop orphans in projection | n/a | n/a | todo |
| Cache-aware idle / warming / miss telemetry | probe scripts | cache warmer, miss accounting (1024 noise floor) | n/a | n/a | n/a | todo (M2) |
| Persist system text and tool definitions with the session | fixed (C1/C2 fixes) | n/a | instruction state | n/a | n/a | todo |
| Heavy exploration delegated, only a bounded result returns | `task` tool | n/a | sub-agents | subagent sessions | `rlm.spawn` | design (crew under steward) |
