# Loop coverage matrix

One row per behaviour an agent tool loop must get right. Columns: how rung and pi handle it, and lung's
status. Status: **spec+proof** (in `spec/`, proved), **impl** (runs, not proved), **todo**, **n/a**.
One column per harness studied (see `docs/studies/`): rung, pi, codex.

| Concern | rung | pi | codex | lung |
|---|---|---|---|---|
| Iteration cap | yes (`max_iterations`) | none | none (token-bounded) | spec+proof |
| Call budget + grace + final text-only call | yes | none | shared rollout token budget + reminder | spec+proof |
| Failure taxonomy (closed) | `FailureKind` 12, `ProviderClass` 11 | string patterns on `errorMessage` | ~45 `CodexErrorDetails`, typed per-variant retry table | spec+proof (rung's) |
| Retry transient provider errors | in LlmCall, 3 attempts, Retry-After, jitter | session layer, `maxRetries`, 60 s cap, no jitter | per-variant policy; server deadline never undercut; transport fallback | spec+proof (3 attempts, delay bound); jitter in runtime |
| Non-retryable limits (quota/billing) tested first | by class | regex list first | by variant (quota, usage limit, budget) | by class |
| Cancellation | shared flag checked before call and around tools | `AbortSignal` through loop and tools; abortable retry sleep | `CancellationToken` per turn/call; aborted call returns explicit output | **todo** (design: sticky flag + HTTP abort) |
| Messages arriving mid-run | n/a (one turn) | steer / followUp queues, modes | input queue: phases, trigger vs queue-only, steer precedence, preempt | **todo, current behaviour drops them (bug)** |
| Tool batch: every call gets one result, in order | yes | yes (parallel path ordered; sequential path breaks on abort) | yes (`FuturesOrdered`, `AbortedToolOutput`) | **todo** |
| Parallel vs sequential tool execution | sequential | parallel default, per-tool override | shared/exclusive gate per tool | todo |
| No execution from truncated (`length`) message | not found | yes (fail all calls) | not found | **todo** |
| Tool pipeline total (unknown/invalid/blocked -> error result) | yes | yes | recoverable vs fatal split | todo |
| Permission/capability hook, also for nested calls | roster scopes | `beforeToolCall`, `runToolCall` | approval policy x sandbox preset; guardian | todo (capabilities) |
| `terminate` from tools | no | all-results rule | stop hook (bounded, one round) | todo |
| Doom-loop detection | streak 3, warn then stop, wait floor | none | not found | todo (needs tools) |
| Overflow recovery | elide oldest tool results, progress-guarded; then fail | one compact-and-retry per turn | compact once per step, 4 phases, background/remote/reset | todo |
| Overflow detection incl. silent / zero-output length | classification string | patterns + silent + length-zero | typed `ContextWindowExceeded` | todo |
| Compaction threshold | 80% window | window - reserve | per-scope token limit, post-turn threshold % | todo |
| Cut points never split call/result | yes (user-message boundary) | yes (valid cut points, split turns) | in compaction code (not read) | todo |
| Partial summary rejected | `Refused` outcome | length-stop summary rejected | not read | todo |
| Redaction at every door | `redact.rs` | n/a found | not read | todo |
| Session/journal as source, context as projection | JSONL lines replayed | session tree + projection | rollout + reconstruction | spec+proof (journal replay); projection todo |
| Failed attempts tombstoned, not deleted | n/a | yes | n/a | todo |
| Tool set journaled for replay | n/a | system-message deltas | step context snapshot | todo |
| Credentials resolved per request | env/OAuth refresh | `getApiKey` per call | auth manager, refresh | todo |
| Nested agent as tool | `task`, depth 1 | `nested-tool-calls.ts` | `spawn_agent` family, depth cap, thread cap | todo (crew commission) |
| Usage accounting | accumulated on result | per message | per-thread + shared budget | todo |
| Subtree budget accounting, low-budget reminder, hard stop | per-turn budget only | none | shared rollout budget across the agent tree | **todo** (mandate attenuation) |
| Depth cap and live-agent cap | depth 1 | n/a | `agent_max_depth`, `max_threads` | **todo** |
| Accepted input / completed answer survive later failures | n/a | partial | recorded before sampling on every path; post-turn compaction failure preserves answer | **todo** |
| Server retry deadline never undercut | `retry_after` honoured | not at agent level | yes, also across transport fallback | spec+proof (delay uses retry-after); deadline invariant todo |
| Retry that changes context (content filter) | no | no | developer guidance appended | todo |
| Approval + sandbox; escalation needs fresh review | n/a | `beforeToolCall` | orchestrator, guardian, per-host network | todo (capabilities) |
| Guardian (LLM reviewer) budgeted, fail-closed | n/a | n/a | yes | todo (judgmental gate) |
| Bounded hook continuation | n/a | `finishTurn` continue | Stop hook once per stop (`stop_hook_active`) | todo |
| Assistant phase (commentary vs final answer) | n/a | n/a | yes; final = last `final_answer` | todo |
| Goal/mission statuses | n/a | n/a | active/paused/blocked/usage_limited/budget_limited/complete | todo (work-item lifecycle) |
| Tool name collision | n/a | n/a | hard error | todo |
| Shared coordination board never wakes idle agents | n/a | n/a | yes | todo (channels) |
