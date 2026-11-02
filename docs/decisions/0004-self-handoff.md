# 0004 — Compaction is a self handoff

**Decision.** When the context must shrink below what elision can reach, the agent writes its own
handoff note and the context is rebased onto `[commission, handoff note]` with the epoch bumped.
There is no separate summarizer.

**Why.** The agent holds the full context and knows what it will do next. A handoff is an ordinary
call with an ordinary budget debit and ordinary failure handling (bounded retry), so the compaction
failure policy (fail the step vs preserve the turn), the summarizer shrink ladder, partial-summary
rejection and background pre-compute all disappear. It is the same explicit cache break as elision
(decision 0002); the journal keeps every old block.

**Spec (`Agent.lean`).** `Agent.rebase`: `rebase_epoch` (a break is always visible), `rebase_commission`,
`rebase_small` (two blocks), `rebase_wf` (well-formedness preserved when no call is in flight and the
note fits the admission cap). `ctx_kept` still describes ordinary steps; a rebase is the one sanctioned
replacement of the whole context, and the journal is what keeps the old text.

**Trigger.** Elision first (cheap, local). When nothing elidable remains and the request still does not
fit, or the context passes a high-water mark, ask for a handoff instead of failing with `overflow`.

**Open.** Wiring the trigger and the handoff call into the loop (a `handoff` request type, size-capped by
intake); a tool call must never be split from its result by the rebase (rebase only at a turn boundary).
