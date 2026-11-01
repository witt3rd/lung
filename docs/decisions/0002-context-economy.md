# 0002 — Context is golden: economy and cache coherence

Status: accepted (captain, 2026-11). Cross-cuts every stage; raised to the top of `docs/plan.md`.

## Why
The context window decides answer quality, cost and latency. A provider caches the **byte prefix** of a request and bills only the
bytes a later request shares with an earlier one, from the first byte on. So each request must **extend the one before it, byte for
byte**; any change to an earlier byte repriced everything after it. pi and Codex are cache-efficient because they (1) never dump large
tool results into history, (2) never rewrite what an earlier request already sent. rung measured this the hard way
(`~/src/witt3rd/rung/docs/rung-agent-cache.md`: each of its cache misses was a place where it changed bytes an earlier request had sent).

## Evidence (what the harnesses do)
| Practice | pi | codex | opencode | rung |
|---|---|---|---|---|
| Bound a tool result **at admission** | per tool: 2000 lines / 50 KB; grep 100 matches, 500 chars/line; read has offset/limit | `TruncationPolicy` (tokens or bytes), middle-out, header with original size; `tool_output_token_limit` | `toolOutput.truncate` before context | caps; elide oldest results in one batch |
| **Full output kept out of line** | saved to a temp file, path in the notice | live history truncated, **full payload kept in the rollout** | blobs in the session store | n/a |
| Paged retrieval hint | "Showing lines X-Y of N. Use offset=K" | n/a | n/a | n/a |
| Request is an **incremental extension** | session affinity, cache retention, miss accounting | websocket sends only the delta; names why it cannot (model, tools, tool_choice, reasoning, service tier, cache key, text, input shortened/mismatch); exhaustive destructuring forces a reuse decision for every new request field | "identical values render identical bytes"; keep tool definitions on the final step (toolChoice none) to keep the prefix | measured: every miss traced to changed bytes |
| Context **diffs**, not re-injection | n/a | `WorldState` updates, reference context item | n/a | volatile text only at the tail |
| Prompt projection without touching history | n/a | strip unsupported images, add missing outputs, drop orphans in the projection only | n/a | n/a |
| Cache-aware idle | cache warmer (refresh at 90% TTL when savings >= $0.05), miss telemetry with a 1024-token noise floor | prompt cache key derived from the session, kept unchanged across retries | n/a | `session_id` for routing |

## Decisions

1. **Prefix invariant (a theorem, not a hope).** The prompt for step n+1 extends the prompt for step n byte for byte. The only events that may
   break it are explicit `CacheBreak` journal entries: compaction, model change, tool-set change, settings change, system-text change. Each
   break is recorded with its cost, and the runtime never causes one implicitly.
2. **Admission control.** Every observation (tool result, error text, injected note) is bounded at admission by a deterministic function of its
   content and the policy in force: head, tail or middle cut, with a header stating original size and what was cut. The admitted bytes are
   **immutable thereafter**: never re-truncated or edited later (rung B2: cutting a result *after* it had been sent cost the whole suffix).
3. **Context holds handles and bounded excerpts; the journal holds everything.** Full content stays out of line (journal / content store, the
   `Payload.ref` handle we already have); the model can page it back through bounded, paginated tools. Truncation applies to the live
   window only (Codex).
4. **What is sent is what is stored.** No send-only decoration of earlier items (rung B3/B4). Tail-only items are allowed, only at the very end
   of the request, and cost one call.
5. **Stable prefix components, persisted.** System text, tool definitions (order, names, schemas), model and settings are fixed for a session,
   **persisted with the session** so a restart rebuilds the same bytes (rung C1/C2), and serialized deterministically: no timestamps, counters,
   request ids, nondeterministic key order. Volatile text (time, retrieved notes) goes at the tail.
6. **Diffs, not re-injection.** Environment and world-state changes are appended as deltas.
7. **Compaction is the only sanctioned prefix break besides a model/tool change.** Do it rarely and in one batch (the cache loses its prefix
   once), with a verbatim recent tail, ahead of need (background pre-compute), and with hysteresis so it cannot thrash. Prefer cheaper
   moves first (elide oldest bulky results in one batch) when that frees enough.
8. **Heavy exploration lives outside the parent's window.** Delegate to a child agent and take back a bounded result (prime-agent's RLM:
   context as variables, children as function calls; codex/opencode sub-agents). A crew member's transcript is not the steward's context.
9. **Cost is measured, not assumed.** Per call: prompt tokens, cached tokens read, written, output, and the first byte at which this request
   stops extending the previous one (rung's `cache_probe`). Cache misses above a noise floor are telemetry with a cause (idle past TTL, model
   changed, break event). Budget accounting should become cost-weighted (cached reads are cheaper) rather than raw tokens.
10. **Tools are bounded by construction.** No tool may return unbounded output: every tool declares a cap and a paging contract
    (offset/limit and a continuation hint), and the runtime enforces the cap regardless.

## Properties to prove (Lean)
- `prompt_extends`: for a journal with no break event in the suffix, `prompt (l1 ++ l2)` has `prompt l1` as a prefix (each emitted block is immutable).
- `admitted_le_cap`: every block admitted from an observation has estimated size at most the cap in force; `admit` is deterministic and idempotent.
- `request_fits`: every issued request has estimated size at most window minus reserve, or a compaction/elision precedes it.
- `break_is_explicit`: if `prompt (l ++ [e])` does not extend `prompt l`, then `e` is a `CacheBreak`.
- `store_matches_sent`: the stored context equals the sent context except for tail-only items, which occur only after all stored items.
- Trust assumption, measured not proved: the provider's cache hits on any shared byte prefix (M2 below checks it).

## Measurements to add
- **M2 cache coherence:** a recorded-request check on every run: each request extends the previous one; report first divergence index and
  cached/prompt tokens per call; run it in Tier 2 against a mock and in a periodic live probe.
- **M3 context economy:** peak and mean context tokens per task, tokens admitted vs. tokens kept out of line, compactions per hour.

## Consequences for the plan
Context economy moves ahead of the tool runtime (`docs/plan.md`): admission control is part of every tool's pipeline, so the context model and the
prefix invariant must exist first. The agent's `prompt : Payload` becomes a context (an append-only list of blocks with immutable bytes and size
estimates). Journal entries gain size metadata and `CacheBreak` kinds.
