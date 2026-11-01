# Loop coverage matrix

One row per behaviour an agent tool loop must get right. Columns: how rung and pi handle it, and lung's
status. Status: **spec+proof** (in `spec/`, proved), **impl** (runs, not proved), **todo**, **n/a**.
Add a column per harness studied (see `docs/studies/`).

| Concern | rung | pi | lung |
|---|---|---|---|
| Iteration cap | yes (`max_iterations`) | none | spec+proof |
| Call budget + grace + final text-only call | yes | none | spec+proof |
| Failure taxonomy (closed) | `FailureKind` 12, `ProviderClass` 11 | string patterns on `errorMessage` | spec+proof (rung's) |
| Retry transient provider errors | in LlmCall, 3 attempts, Retry-After, jitter | session layer, `maxRetries`, 60 s cap, no jitter | spec+proof (3 attempts, delay bound); jitter in runtime |
| Non-retryable limits (quota/billing) tested first | by class | regex list first | by class |
| Cancellation | shared flag checked before call and around tools | `AbortSignal` through loop and tools; abortable retry sleep | **todo** (design: sticky flag + HTTP abort) |
| Messages arriving mid-run | n/a (one turn) | steer / followUp queues, modes | **todo, current behaviour drops them (bug)** |
| Tool batch: every call gets one result, in order | yes | yes (parallel path ordered; sequential path breaks on abort) | **todo** |
| Parallel vs sequential tool execution | sequential | parallel default, per-tool override | todo |
| No execution from truncated (`length`) message | not found | yes (fail all calls) | **todo** |
| Tool pipeline total (unknown/invalid/blocked -> error result) | yes | yes | todo |
| Permission/capability hook, also for nested calls | roster scopes | `beforeToolCall`, `runToolCall` | todo (capabilities) |
| `terminate` from tools | no | all-results rule | todo |
| Doom-loop detection | streak 3, warn then stop, wait floor | none | todo (needs tools) |
| Overflow recovery | elide oldest tool results, progress-guarded; then fail | one compact-and-retry per turn | todo |
| Overflow detection incl. silent / zero-output length | classification string | patterns + silent + length-zero | todo |
| Compaction threshold | 80% window | window - reserve | todo |
| Cut points never split call/result | yes (user-message boundary) | yes (valid cut points, split turns) | todo |
| Partial summary rejected | `Refused` outcome | length-stop summary rejected | todo |
| Redaction at every door | `redact.rs` | n/a found | todo |
| Session/journal as source, context as projection | JSONL lines replayed | session tree + projection | spec+proof (journal replay); projection todo |
| Failed attempts tombstoned, not deleted | n/a | yes | todo |
| Tool set journaled for replay | n/a | system-message deltas | todo |
| Credentials resolved per request | env/OAuth refresh | `getApiKey` per call | todo |
| Nested agent as tool | `task`, depth 1 | `nested-tool-calls.ts` | todo (crew commission) |
| Usage accounting | accumulated on result | per message | todo |
