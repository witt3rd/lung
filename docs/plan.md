# Build order

Derived from the evidence in `docs/studies/loop-coverage.md` (rung, pi, codex, opencode, prime-agent) and the
direction in `docs/decisions/0001-direction.md`. Ordered by dependency and by cost of getting it wrong later. Each stage
lands as small commits, each with its theorems; "done" means spec + proofs + runtime refinement + a demo.

## Done
Topology and channel rule; actor core with runtime-stamped sends; bounded mailboxes; runtime events; one in-flight call per
agent; agent loop (token budget with per-reply debit, grace and final call, bounded retry, closed failure taxonomy);
no-lost-wakeup invariant `Live`; write-ahead journal with replay and refinement; C23 HTTP/TLS client; real model call.

## S1 — Repair what exists (defects and gaps the studies exposed)
1. ~~**Mid-run messages are dropped.**~~ **Done** (pending buffer, `deliver_accounted`, `pending_kept`; steer vs follow-up classes remain in S2-6). `agentStep` consumes a `deliver` outside `idle` and discards it. Add a pending buffer to the
   agent; classes **steer** (delivered at the next turn boundary) and **follow-up** (delivered only at would-stop); one-at-a-time
   vs all. *Theorem: no delivered message is lost.* (pi, codex, opencode)
2. ~~**Recovery must settle in-flight work.**~~ **Done** (`Recovery.lean`: `settle_clears`, `settle_good`, `settle_notifies`, `recover_idempotent`; `lung-agent --recover`; lost calls fail as `interrupted`, never retried). After replay, an agent that was `awaitLlm` has lost its call. Define `settle`: every
   outstanding request is failed as `interrupted`/`transport` (or re-issued by explicit policy), then prove `Live` holds after
   recovery. Write-ahead claim: shutdown keeps it, crash is a claim without terminal. (opencode, prime-agent)
3. ~~**Drop is silent when a mailbox is full.**~~ **Done** (typed `RefuseReason` noChannel/full on the `refused` event; `injectOutcome` for external injects; `perform_send_all_or_nothing`, `inject_refused_unchanged`, `inject_delivered`). Replace by a typed `overloaded` refusal that is never queued; internal traffic waits.
   *Theorem: a refused send leaves no trace; a retry cannot duplicate.* (prime-agent)
4. ~~**Journal durability.**~~ **Done** (C substrate: one write + fsync per record, dir fsync on create; hash chain over every record; torn tail dropped and truncated before appending; chain break fails closed; `replay_prefix_good`). fsync per record, all-or-nothing batch, truncated tail skipped on load, hash chain. *Theorem:
   replay of any valid prefix of the file is a valid journal.* (prime-agent)

## S2 — Scheduling and input model
5. ~~**Scheduler:**~~ **Done for the single-threaded core** (`Schedule.lean`: `Quiescent`, `WellScheduled` (quiescent at every blocking completion), `drain` with `drain_replay`, `drain_quiescent`, `drain_wellScheduled`; the driver runs ready actors to quiescence before it ever blocks and asserts it). The concurrent **doorbell** (coalesced wakes, widest scope, interrupt claims earlier wakes) belongs with worker threads / `io_uring` in S8. (opencode)
6. ~~**Inbox semantics:**~~ **Done**: input mid-run is a **steer** (from the commissioner: buffered, delivered all at the next turn boundary, keeps the loop going) or a **follow-up** (from anyone else: buffered, delivered only when the agent would stop); steers take precedence; an idle agent's first input is the commission (trigger); nothing is lost (`pending_kept`, `deliver_accounted`). **Ruled:** a steer does *not* preempt the in-flight call (it waits, as opencode; preemption can be added later). Controls through the inbox remain with cancellation.
7. ~~**Cancellation:**~~ **Done in the spec and runtime** (a sticky per-actor cancel flag checked first by `runOne`, so it can neither be lost to a full queue nor wait behind queued work; `Action.cancel` is journaled; `cancelled_issues_no_call`, `cancelled_reports_interrupted`, `cancel_idempotent`, `cancel_step`; `Live`, soundness, boundedness and the refinement proofs all carry over). **Open:** real abort of the in-flight HTTP call (the driver simulates it by completing the call as `interrupted`); that needs the `io_uring`/worker layer in S8. The original design note follows.
   Design: design: a cancel is a runtime event with a reserved queue slot (like the completion) so it cannot be lost to a full queue; while awaiting it sets a flag so no further call is issued and the agent ends `interrupted` when the call settles; the HTTP call is aborted by the substrate and settled as `interrupted`; idle agents refuse later commissions. Needs the reserve rule in `pushRefusal` widened by one slot and `Live` re-proved. sticky cancel flag checked first; abort of the in-flight HTTP call; acknowledge now, settle later;
   a parked interrupt is delivered when its request starts. *No lost interrupt; Live preserved.* (all)

## S3 — Context economy (decision 0002; precedes the tool runtime)
- Context model: an append-only list of blocks with immutable bytes and size estimates; the prompt is a fold of the journal. **First cut done:** the agent's `ctx : List Block`, `request_extends`, admission cap, sizes in `Payload.ref`; per-call prefix and cached-token log.
- **Prefix invariant** `prompt_extends` and explicit `CacheBreak` entries; `break_is_explicit`.
- **Admission control** with deterministic, idempotent truncation and out-of-line full content; `admitted_le_cap`.
- Paged retrieval contract for bounded tools; tool results never exceed their declared cap.
- Persisted, deterministic stable prefix (system text, tool definitions, model, settings); volatile text at the tail only.
- `request_fits`; compaction and elision as the only sanctioned breaks; hysteresis; background pre-compute.
- M2 cache-coherence check and M3 context-economy measurements; cost-weighted budget.

## S4 — Tool runtime
8. Tool call/result **pairing invariant** (exactly one result per call before the next request, in call order), including under abort,
   decline, missing result, invalid arguments. (pi, codex, opencode)
9. **Never execute from a truncated (`length`) message.** (pi, opencode)
10. **Total pipeline:** unknown tool / bad arguments / denied -> error result; fatal vs recoverable; duplicate tool name is a hard error.
11. **Capabilities and permissions:** last-match-wins ruleset, all-allow/any-deny, unattended = deny, escalation needs fresh review,
    authority attenuation down the tree. *Theorem: no tool runs without a capability.* (opencode, codex)
12. **Parallel/exclusive gate;** pipelined start while streaming; results in order. (codex, opencode)
13. **Reversible/irreversible effect typing** in the journal; per-step workspace snapshot and revert. (opencode, Delta)
14. **Tool-runtime protocol** (if tools run in a language runtime): ordering, exactly-once done, caps, handshake, untrusted
    host requests. (prime-agent RLM kernel)

## S4b — Context lifecycle (remaining items after S3)
15. **Projection:** context = fold of the journal; tombstones for failed attempts; tool set journaled.
16. **Overflow and compaction:** once per step, before durable output only; reserve + verbatim tail; cut points never split call/result;
    partial (length) summaries rejected; shrink ladder for the summarizer; background pre-compute with a failure cap.
    *Decide:* failed compaction fails the step (opencode) or preserves the turn (codex).
17. **Redaction** at every door: linear time, replaces never drops, idempotent. (rung)
18. **Accepted input and completed answers survive any later failure.** (codex)

## S5 — Supervision, mandate, fleet
19. **Work-item lifecycle** between actors (commissioned, working, blocked, needs-decision, paused, usage/budget-limited, failed,
    succeeded) as a typed protocol; supervisor restart policy; root supervisor.
20. **Mandate and subtree budget:** usage of a subtree never exceeds its mandate; low-budget reminder; depth and live-agent caps;
    spawn ledger as the source of topology (append-only, bounded, admission checks). (codex, prime-agent)
21. **Leases and revival:** one owner per identity (pid + start id), stale reclaim; revival gate with "stopped never revives" and
    "uncertainty never revives"; paced recovery; graceful drain then force. (prime-agent)
22. **Peer channels:** single-use, short-TTL, burn-before-check grants; shared board that never wakes idle agents. (prime-agent, codex)

## S6 — Bounded autonomy
23. **Progress requirement** on repetition (doom-loop watch; gates not re-run over an unchanged workspace). (rung, prime-agent)
24. **Continuation ladder** steer > follow-up > goal > autonomous, with bounded hook continuation and no continuation past
    unsettled descendants (structured concurrency). Verifier gates the agent cannot end. (prime-agent, codex)

## S7 — Provider layer
25. **Failover chain** with restore; permanent failures never walk it; server retry deadline never undercut; quota park;
    replay-vs-continue at "durable output started"; one-shot recovery flags per step; output-limit continuation bounded;
    billed one-shot calls retry only when provably not run. (prime-agent, codex, opencode)
26. Credentials resolved per request; classification table tested against recorded provider responses.

## S8 — Assurance and scale
27. **Tier 2 gate:** `leanchecker --fresh`, axiom export, symbol gate, FBIP/zero-alloc check; CI and merge queue; push the repo.
28. **Allocation-free hot path** (ring mailbox, flat envelopes), refinement re-proved; **completion-driven I/O** (`io_uring`) and a mock-LLM
    swarm test at 1,000s of agents; measure bytes/agent, calls/s, recovery time.
29. **Council** roles on the spec diff; fleet leases and placement across nodes.

## Open decisions (need a ruling before the stage that depends on them)
- Failed compaction: fail the step or preserve the turn (S4-16).
- ~~In-flight call at recovery~~ **Ruled (2026-11):** fail as `interrupted`, not retried (the provider may have billed it); the commissioner decides whether to commission again. Re-issue stays possible later for calls known not to be billed per attempt.
- ~~Whether a steer preempts the in-flight call~~ **Ruled (2026-11):** waits for it; revisit with `io_uring` abort.
- Whether tools run in a language runtime (prime-agent) or as typed functions (S3-14).

## S3 progress (context economy)

Done: append-only context with explicit breaks (`request_extends_or_break`, `fit_unchanged_or_break`);
intake (`LungSpec.intake`: deterministic, idempotent head/tail excerpt, `intake_rendered_le`) and paging
(`pages_cover`); fitting by elision as the one sanctioned cache break (`Context.lean`, `Agent.fit`,
`fit_noop`: no needless break; the decision is the pinned `vbm-context` library's, over a fixed working budget, not the window). The commission (first block) and the latest
4 turns are protected: a live run showed that eliding the commission makes the model lose the task.
A request over the model's window (the hard ceiling) is refused by the runtime as `overflow`
rather than sent. `LUNG_CTX_BUDGET` sets the working-context budget (tokens), `LUNG_WINDOW` the ceiling.
Remaining: elision with a summary (compaction) and its failure policy, hysteresis, cache-coherence and
context-economy measurements, cost-weighted budget.

## S4 progress (tool runtime)

`spec/LungSpec/Tools.lean`: total dispatch (unknown tool, bad args, denied, failed all yield a result),
`dispatchAll_paired` (one result per call, in order), `truncated_runs_nothing`, `ok_requires_grant`,
default-deny (`no_rules_no_run`), last-match-wins (`verdict_last`), transcript `Settled` (`turn_settled`: every call has its result). Not yet wired into `Agent`
(tool-call/result blocks in the context, effect typing, doom-loop progress requirement) or the driver.
Wiring decided in `docs/decisions/0003-tools-as-actors.md`: tools are child actors, results are ordinary
envelopes; `Agent` is unchanged. Next: a tool actor in the driver (one real typed tool, e.g. read-file with
a page contract) and the settle-at-recovery rule for a tool actor.
Done (retired 2026-11-02 with the text protocol; native tool calls replaced it): `impl/Lung/ToolRead.lean` + `lung-agent --tool FILE`: read_file with a paging contract run through
the spec's `dispatch`; denied, unknown-tool and past-the-end calls have no effect (nothing is read unless
the pure decision says ok). Open: the model-facing protocol (how a reply names a call; `continues` is still
a stub, and needs payload content, so the tool actor parses it), the tool actor in the live loop, recovery
settle for a crashed tool actor, effect typing, doom-loop requirement.
Done: tools in the live loop with no spec change. The driver (steward + tool proxy) executes a call named
on the first line of a reply (`TOOL read_file PATH N`) and steers the result into the agent's pending
buffer before applying the reply; the agent's existing append-only merge puts assistant(call) then
result in the context, and the token budget bounds the loop. Verified live (two requests, second extends
the first, answer correct) and by replay. Limits: result is a user-role block; paths confined to relative
non-`..`; one tool; no recovery settle for a crash between tool run and reply yet.
Done: doom-loop guard. `dispatchGuarded` refuses an identical call already made `limit` (3) times as `repeated`
(`guarded_no_run`, `guarded_id` keeps pairing, `guarded_ok_sound`: it only removes executions). Wired in the
driver (live: three identical reads pass, a fourth would be refused). The driver keys calls by a path hash,
so a collision can only make the guard stricter. Still open: effect typing, crash-between-tool-and-reply settle.
Done: crash between a tool run and the reply (`LUNG_CRASH=tool`): the steered result is journaled before the
call completes, so recovery settles the agent as `interrupted` with nothing lost and nothing re-run;
re-recovery is a no-op (verified live). Safe because read_file is idempotent; an irreversible tool needs
effect typing (next) so its result is journaled before it is acted on and never re-run on replay.
Done (spec): effect typing. An irreversible tool logs its intent before running (`begin`), so it can never
run twice (`irreversible_once`, `intent_persists`); after a crash an intent with no `done` is settled as
`failed` and still pairs (`settleTools_paired`, `unresolved_never_rerun`). Not wired: no irreversible tool
exists in the driver yet (the first one, write_file, will go through `begin` + a journaled intent entry).
Done: cost-weighted budget (`impl/Lung/Cost.lean`): uncached prompt 1, cached 1/10, completion 4;
`cost_cached_mono` (more cache never costs more); the spec still charges `max 1 cost`, so termination is
unchanged. Live (no cache hit on these short prompts, so the weighting is exercised only by the output term).
Done: redaction (`spec/LungSpec/Redact.lean`, `impl/Lung/Redact.lean`): replaces never drops
(`redact_length`), no secret survives (`redact_clean`), idempotent (`redact_idempotent`), non-secrets untouched.
Applied at `put`, the single door into the store and journal (prompt, tool results, replies). The detector is a
word-level heuristic (`sk-`, `ghp_`, `AKIA`, `xox`, `eyJ`, length >= 20): it can miss a secret that does not look
like one, and over-redacts; it is listed in the trust boundary as an assumption.
Done: `ctx_kept` (Agent.lean): accepted input and completed answers survive any later step, failure and
cancel included: every block already in the context is still there or replaced by an elision marker
(the full text stays in the journal; `Wf`/`replay` keep the store append-only).

Compaction ruled: **self handoff** (decision 0004), not a summarizer. Done in the spec: `Agent.rebase`
(`rebase_epoch`, `rebase_commission`, `rebase_small`, `rebase_wf`). This retires the compaction failure-policy
decision, the summarizer shrink ladder, partial-summary rejection and background pre-compute. Still to do:
wire the trigger and the handoff call into the loop (replaces the `overflow` refusal when elision is stuck),
hysteresis on the high-water mark.
Done: self handoff wired (decision 0004). `Agent.issue` asks for a handoff request (`LlmReq.handoff`) past the
high-water mark (3/4 of the limit; the headroom holds the instruction and the note); `agentStepH`
(Handoff.lean) is the runtime's step: the reply to a handoff request rebases the context onto
`[commission, note]` with the epoch bumped. Proved: `stepH_wf`, `handoffReply_epoch` (always a visible
break), `handoff_spends` (repeated handoffs are bounded by the budget). Live (limit 700, one tool read): the
request after the handoff has 2 blocks at epoch 1 and the answer is correct; replay reproduces it.
Findings: (1) the note is truncated to a quarter of the limit, so a too-small limit loses detail; (2) a model
reply with `content: null` is a hard `output` failure (seen once; should be treated as empty text and retried);
(3) `ctx_kept` describes ordinary steps; a rebase is the one replacement of the context, the journal keeps the rest.
Not yet proved: hysteresis; that the rebase never splits a call from its result (handoff happens at a turn
boundary, and a result is steered in before the next request).
Fixed finding (2): `output` (empty or malformed reply, e.g. `content: null`) is now retryable like other transient
classes, still bounded by the 3-attempt rule; all proofs unchanged.

Done: verbatim tail and two compaction strategies (decision 0004 amendment): `tailOf`, `rebase_size_le`,
`Agent.bySummary`, `LUNG_COMPACT`. Live, both strategies compact and replay. Findings: with a 1600-token limit
the tail (<= 400 tokens) never fit a 600-token page, so the tail was empty in these runs; the summary strategy
lost the read-sequence and re-read (a tool-using task wants the handoff style); a final (text-only) call can
still come back as a `TOOL` line, since the prompt never says the last call must be an answer.
Fixed: the final (text-only) call now carries "answer in plain text" and is never parsed for a tool call;
`max_tokens` default raised 1024 -> 4096 (`LUNG_MAX_TOKENS`): the repeated "bad reply: String expected" was a
reasoning model spending its whole output budget thinking, so `content` came back null. After the change a
three-page read with compaction runs without a single bad reply.

## S5 progress
Done (spec): `Mandate.lean`, the spawn ledger. `Fleet.spawn` is admission-checked (grant fits what the parent
has not yet given away, depth cap, live-agent cap, child created once). `spawn_sound`: nobody ever grants
more than it was given, so a subtree never exceeds its root's mandate; `spawn_refused` (typed refusal, no
trace), `spawn_ledger_bounded`, `spawn_depth_bounded`, `spawn_ledger_extends` (append-only). Not yet wired:
the driver has a fixed five-actor topology; the spawn ledger as the source of topology and a low-budget reminder
are next, then the work-item lifecycle, leases and revival.
Done (spec): `WorkItem.lean`, the typed work-item lifecycle (commissioned, working, blocked, needs-decision,
paused, budget-limited, failed, succeeded): `wterminal_absorbing`, `succeed_only_from_working`,
`waiting_needs_parent` (a waiting child resumes only by a parent event), `fail_always_possible` (nothing is
stuck forever). Not wired: the agent's report is still a bare reply or failure; mapping it onto these states
(reply -> succeeded, failure kinds -> failed/budget-limited) and the restart policy are next.
Done (spec): `Supervisor.lean`. `reportEvent` maps a child's report onto the lifecycle (reply -> succeed,
budget exhausted -> exhaust, others -> fail). `supervise`: only a transient provider failure is restarted, only
within a restart budget (`restart_only_transient`, `restart_bounded`); a lost call and permanent failures are
escalated, never restarted (`interrupted_never_restarted`, `permanent_never_restarted`); `mayRestart`: a
succeeded or live item is never restarted ("stopped never revives": `succeeded_never_restarted`,
`live_never_restarted`). Not wired into the driver (no supervisor actor yet; the steward is a stub sink).
Remaining in S5: leases and revival (one owner per identity, stale reclaim), peer channels, root supervisor,
low-budget reminder, spawn ledger as the topology in the driver.
Done (spec): `Lease.lean`. Leases: `acquire_exclusive` (a live lease held by another cannot be taken),
`acquire_owner`, `takeover_raises_gen` (fencing generation rises on takeover, so a stale owner's late write is
recognisable), `acquire_other`. Revival gate `mayRevive`: `stopped_never_revives`, `uncertainty_never_revives`,
`alive_never_revives`, `revival_paced`. Not wired: no lease table or revival loop in the driver (single
process). Remaining in S5: peer channels (single-use grants), root supervisor, low-budget reminder, spawn
ledger as the driver topology.
Done (spec): `PeerGrant.lean`, peer-channel grants: single-use, expiring, burned before checked
(`redeem_burns`, `redeem_single_use`, `redeem_ok_valid`, `burn_keeps_others`). `Supervisor.lean`: the low-budget
reminder is sent at most once and only when a fifth or less of the budget is left (`remind_once`,
`remind_only_when_low`). S5 spec is now complete except the root supervisor (the principal already is the
root: `supervise` escalates to the parent and the principal has none); all of S5 is spec only, not wired into
the driver (single process, fixed five-actor topology).

## S6 / S7 progress (spec)
`Continuation.lean` (S6): the ladder steer > follow-up > goal > autonomous (`steer_first`, `followUp_beats_lower`,
`goal_beats_autonomous`), bounded autonomy (`autonomous_bounded`), and `mayFinish`/`turnEnd`: no finish with
unsettled descendants or before a required verifier passes (`finish_needs_settled`, `finish_needs_verifier`,
`finish_is_safe`). `Provider.lean` (S7): failover only on transient classes (`walksChain`;
`permanent_never_walks`, `walks_implies_retryable`), chain position in bounds and at most +1 (`failover_in_bounds`,
`failover_step`), restore, quota parks (`quota_parks`), permanent failures fail fast (`permanent_fails_fast`),
replay-vs-continue (`durable_never_replayed`, `recovery_one_shot`). `retryDelay_honours_server`: the server's
retry deadline is never undercut up to the 120 s cap (the non-rate-limit cap was 10 s; fixed). None of it is wired
into the driver yet (one provider, no continuation ladder beyond steer/follow-up, no supervisor actor).
Still open in S7: credentials resolved per request; classification table tested against recorded provider
responses.
Done (S7-26, partly): the provider-error classification table is tested against 19 recorded substrate errors
(`impl/Lung/ClassifyTest.lean`, `lung-agent --selftest`, run by Tier 1). The errors are authored to match what the
substrate emits, not captured wire traffic; capturing real responses into the table is still to do.

## S8 progress
Done: mock-LLM swarm (`lung-sim --swarm N ROUNDS`, smoke-tested in Tier 1 at 20,000 agents). The real verified
agent step, topology and scheduler against an instant mock model, all agents reporting to one steward:
1,000,000 agents x 3 rounds = 3,000,000 model calls in 2.0 s (~1.5M calls/s, single thread), all finished;
memory grows ~460-550 bytes per agent including each agent's context (about eight blocks after three rounds).
Caveats: the mock does no I/O (so this measures the actor/agent core, not HTTP), contexts hold handles not text,
the journal is off, and the array runtime is not yet the allocation-free ring mailbox.
Done (S8-27, mostly): Tier 2 gate, `scripts/tier2.sh`: Tier 1; `leanchecker --fresh` over LungSpec and Lung;
the axiom gate (`scripts/AxiomGate.lean`: 2,318 constants, only propext/Classical.choice/Quot.sound); and an
independent external kernel, nanoda, over the `leanexport` of both libraries (69,372 declarations, no
errors). Correction: `leanexport`, `leanchecker`, `nanoda_bin` and `lean4lean` ARE in the toolchain (the earlier
note that lean4export was missing was wrong). Still to do: the C-substrate symbol gate, the FBIP / zero-alloc
check, CI and the merge queue, pushing the repo.
Done: C substrate symbol gate (`scripts/symbols.deny`, in Tier 2). It found a real weakness: `http.c` used
`strcpy` (each call was preceded by a length check, but unbounded by construction); replaced with a bounded
`copy_into`. Remaining in S8-27: the FBIP / zero-allocation check, CI and the merge queue, pushing the repo.
Done: hysteresis (`issue_handoff_shrinks`, `handoff_shrinks`): a handoff is only requested when the largest possible
rebased context (commission + a note of an eighth + a tail of a quarter of the limit) is smaller than the current
one, and then the rebase provably shrinks it; compaction cannot thrash on a context it cannot shrink.
Done (spec): authority attenuation (`attenuated`: a child needs its own allow and its parent's;
`attenuated_le_parent`, `attenuated_le_child`) and tool-name collision as a hard error (`register`,
`register_unique`, `register_collision`). Not wired (the driver has a fixed two-tool function).
Done (wired, S5): the steward is a real supervisor in the driver. A child that fails with a transient provider
failure (after its own 3 attempts) is restarted by `Agent.restart` (fresh state, exactly the budget it had left:
`restart_conserves_budget`, `restart_wf`, `restart_fresh`), at most twice (`supervise`: `restart_bounded`); any
other failure, or exhausted restarts, is the final report (escalated to the principal). Journaled as
`Entry.restart`, so replay reproduces it. Live against an unreachable provider: 2 restarts, then the failure is
reported; replay gives the same result. Remaining wiring: lease/revival across processes, spawn ledger topology.
Done (S3, stable prefix): the system text (tool instructions) is no longer folded into the commission; it is
persisted as the journal's first record (handle 0) and every request begins with it as a `system` message, byte
for byte, across crashes and restarts (recovery uses the persisted text, not the current environment or code).
The commission is now just the user's prompt, so the volatile part is at the tail. Journals written before this
change are not replayable (handle 0 was the commission). Not yet: tool definitions and model/settings in that
record, and a check that the provider's reported cached-token count actually covers the system prefix (M2).
Done (M2/M3 measurement): the driver prints `[metrics]` at the end: model calls, prompt tokens, cached tokens (%),
explicit cache breaks, store size. First measurement (deepseek-v4-flash via OpenRouter, three requests of 171, 745
and 1279 prompt tokens, each extending the last): **0% cached**. The prefix invariant holds (every request extends the
previous one), so the miss is the provider's: this route shows no automatic prefix caching at ~1.3k tokens (a
minimum prefix and/or per-provider cache controls are needed). Still to do: find a route and size where the cache
engages, then record the hit rate as the baseline.
Bug found live and fixed: a permanent `invalid` failure (HTTP 404 for an unavailable model) was reported as the
kind `provider` and so restarted twice by the steward. `ProviderClass.invalid` now reports as `config`, and
`kind_provider_is_transient` proves the link that was missing: the only class reported as `provider` is a
transient one, so the supervisor can never restart a permanent failure.
Done (S2-7, real abort): an in-flight HTTP call is now truly abortable. The substrate polls a cancel eventfd
alongside the socket (`Lung.Cancel.new/fire/close`); firing it fails the call as `interrupted` within a poll tick.
`LUNG_CANCEL=real:MS` runs the call on its own thread and cancels it MS into the call: the aborted call returns in
~0.3 s instead of the full completion, the agent ends `interrupted` (existing proofs), replay agrees. The one stage
it cannot interrupt is the blocking `getaddrinfo`. Still simulated: tool abort (tools are in-process reads).
Done (S8-27, CI as code): `.github/workflows/ci.yml` runs Tier 1 on every pull request and in the merge queue and
Tier 2 on main after merge. It has never run: there is no remote yet. To activate: create `witt3rd/lung`, push `main`,
enable "require merge queue" and the `tier1` check on `main`. (Not done by me: creating a repo and pushing are
outward-facing actions that were never explicitly authorised.)
Done (spec, S4-12): `Gate.lean`, the parallel/exclusive gate. `gate` groups a turn's flagged calls into batches;
`gate_flatten` (the batches in order are exactly the calls: nothing lost, repeated or reordered, so results can
be returned in call order) and `gate_good` (an exclusive call is always alone in its batch). Not wired: the driver
runs at most one tool call per reply.
Done (S8, concurrency demo): `lung-sim --fleet N PROMPT` runs N real agents with their model calls all in
flight at once (one thread per call; completions applied as they arrive, through the same verified step).
Live (deepseek-v4-flash via OpenRouter): 1 agent 1.1 s; 20 agents 3.9 s wall (sequential would be ~22 s); 100
agents 20.8 s, all finished. The tail is the provider's (first reply at 0.7 s, last at 20.8 s). Caveats: no
journal, no tools, a polling loop (5 ms) instead of completion-driven I/O, a thread per call (not `io_uring`).

Done: the repo exists, private, at github.com/witt3rd/lung (`main` pushed). CI ran green on the second push
(Tier 1 and Tier 2 on the runner). The first run failed because the runner's gcc 13 does not accept `-std=c23`;
the substrate now builds with `-std=c2x`. Merge-queue and required-check branch protection are not enabled yet
(they need repo settings; a private repo on this plan may not offer a merge queue).

Done (S7-26, credentials per request): GitHub Copilot as an OAuth credential, the rung/pi approach
(`impl/Lung/Copilot.lean`). The substrate gained a general request (`lung_http_request`: method GET/POST, validated extra
headers, content type). `lung-agent auth login` (device code, works over SSH), `auth import-pi` (reads pi's GitHub token,
read-only), `auth status`. `LUNG_PROVIDER=github-copilot [LUNG_PROFILE=p]` resolves the bearer and API host *per request*
(minted on demand, renewed 5 minutes ahead, stored 0600), adds the editor and `X-Initiator`/`Openai-Intent` headers, and a
stale bearer (401, or a malformed Authorization header) forces one refresh and one retry, never a loop. Live: a pi login
imported, `claude-haiku-4.5` through Copilot answered, a tool-using run worked, and a deliberately corrupted stored bearer
was recovered by the refresh. Redaction now knows GitHub token prefixes and `tid=`. Not done: model-list fetch and policy
enabling (pi does it at login), enterprise domains, a lock across processes (one process is assumed), and a terms decision.

## From the super-agent study (docs/studies/super-agent.md), in priority order
1. **`recall` tool + handle-carrying elision markers** (fixes a real gap: elided content cannot currently be fetched).
2. **Async tool protocol**: `start` returns "Started" (the paired result), completion arrives as an event, `stop` cancels.
3. **Ingress**: deterministic admission policy (never wakes an agent for an ignored event) and thread subscriptions with
   pass-through (runtime-routed, parent-granted).
4. **Tick events + watchdog actor** (observe and cancel/steer only).
5. **Speculative execution** limited to reversible effects under a speculation budget.
6. Router capability attenuation (a chief holds only dispatch); model per role; outbound caps per channel.
Done (super-agent item 1): `recall` tool. `Block.elided` now carries the store handle of the content it replaced
(`Block.elided user src`; the Context/Agent proofs were updated, all theorems unchanged in meaning: the existential is
now "some elision marker (with some handle) stands in for it"); the driver renders an elision marker as
"handle H: reply TOOL recall H 0 to read it", and `TOOL recall H N` pages a stored record through the same total
dispatch (tool 2, read-only, granted), never the system text (handle 0). Live: a recall worked, and when the model
re-issued the same recall (the recalled record was itself an instruction) the doom-loop guard refused the third
repeat. Not yet: the handoff note does not list handles of the blocks it replaced, so content dropped by a handoff
is recallable only if the agent wrote the handle in its note.
Done: a compaction request now lists the handles of the messages it is about to drop (appended at the tail of the
instruction, so the cached prefix is untouched). Live: the handoff note cited them ("page 0 (handle 2) and page 1
(handle 4)"), so dropped content stays recallable.
Done (super-agent item 2): asynchronous tools. Spec `Async.lean`: `finish_once` (a completion is delivered exactly once),
`stopped_never_delivers`, `stop_idempotent`, `stop_keeps_finished`, `start_fresh_only` (ids never reused),
`finish_needs_jobs_done` (an agent may not finish while a job runs). Driver: `TOOL start wait MS` is answered at once
("started job J", the paired result) and the job runs on its own thread; its outcome is steered into the agent's pending
buffer at the next reply boundary; `TOOL stop J` cancels it (the wait polls for cancellation) and its late result is
dropped; a model about to stop with jobs still running gets their results first, so it never finishes past them. No new
agent phase and no change to `Agent`. Live: the agent started a 4 s job, read a file while it ran, then reported both;
a 60 s job stopped by the agent let the run finish in 4.5 s; replay agrees. The only async tool is a timer; real jobs
(builds, tests) are the next tools to add. Job results are journaled as messages, so replay never re-runs a job.
Done (super-agent item 3, spec + routing function): `Ingress.lean`. A deterministic admission policy per source
(ignore / explicit-only / candidate; `ignored_source_wakes_nobody`, `unadmitted_wakes_nobody`), thread subscriptions
(many-to-many) with pass-through (`subscribed_never_routes_to_router`, `route_targets`), and subscriptions granted only by
the subscriber's parent (`subscribe_needs_parent`, `subscribe_adds`). `lung-sim --ingress N` runs the spec's `route`
over N synthetic events (5 sources, 50 threads, 12 owned): 1,000,000 events routed in 39 ms; 73% dropped with no model
and no wake, 6% passed straight to subscribers, 20% reached the router, so 80% of router decisions were avoided. The
event mix is invented (it shows the mechanism, not a real workload). Not wired: no real event sources, and a delivered
event is not yet injected into an agent mailbox (the runtime-stamped sender for environment events needs an `env` actor).
Done (super-agent item 4, spec + demo): `Watchdog.lean`, a control loop outside the supervision tree driven by a paced tick
(`ticks_paced`). `judge`: a worker that is running with no progress for `stallMs` is steered up to `maxNudges` times, then
cancelled, then only escalated (`healthy_untouched`, `action_needs_stall`, `escalates_after_cancel`,
`action_targets_observed`); its tool authority is empty (`watchdog_has_no_tools`). `lung-sim --watchdog N` (Tier 1):
1,000 mock agents, every fifth hung; the hung 200 were each steered twice then cancelled and ended `interrupted`, the 800
healthy ones untouched (virtual clock). Not wired: no real clock event in the driver (the tick is simulated), and progress
is approximated by context length; a real watchdog actor with a model to judge "drift" is the next step.
Done (super-agent item 5, spec + demo): `Speculation.lean`. A speculative run uses only reversible effects
(`spec_never_irreversible`), is paid from a separate budget that is never overdrawn (`spec_never_overdrawn`,
`spec_admit_within_budget`), and discarding it restores the world exactly (`discard_restores`,
`discarded_leaves_no_trace`). `lung-sim --speculate N` (Tier 1) runs the real functions over 900 runs: 200 delivered, 400
discarded with the world unchanged, 300 refused for budget, 100 irreversible attempts refused, 0 violations. Limitation: `Rev`
demands an exact inverse for every state, which counters and toggles have but a file write does not; real speculative tools
must be expressed as writes into a scratch area the discard removes. Not wired into a live agent (needs speculative workers
triggered by ingress events).
Done (super-agent item 6, partly): `Roles.lean`, separation of duties by role, enforced by the ruleset, not a prompt:
`router_cannot_execute` (principal, chief and steward are denied every execution tool), `crew_cannot_dispatch`,
`crew_can_execute`, `no_role_does_both`. Not done: a model per role and an outbound size cap per channel (the driver
has no router LLM or channels yet; both are configuration once they exist).

## Self-hosting: the toolset (from pi, codex, opencode, grok-build, and rung's Python executor)
Chosen design: **one general tool, the Python executor** (rung's idea: the model writes Python, a jailed stock-CPython
guest runs it, the namespace persists), carrying a small helper library whose names and caps come from pi's tools
(`read` with an optional offset for a caller that asks for a range and no page limit: a long file comes back whole and the admission
mechanism keeps it out of line as a pointer (decision 0034), `read_many` for many files in one call, `edit` as exact unique replacement as in pi/opencode,
`grep`/`find`/`ls` over ripgrep honouring .gitignore, `sh` with tail-truncated output and the full text spilled to a file as
in pi's bash). It needs no tool schema, so any model can use it, multi-line arguments are natural, and one block can do a
whole read-edit-test step. Containment is the jail (see trust-boundary), not a permission prompt.
Done: `Lung/Python.lean` + `guest.py`: strike with a wall-clock timeout (kill, respawn, the namespace survives), jail
checks in `--selftest` (state survives a kill, home hidden, host read-only, no network, env cleared, output capped,
runaway killed). Driver: `LUNG_PYTHON=1` (+ `LUNG_WORKDIR`, `LUNG_JAIL_RO`, `LUNG_JAIL_PATH`, `LUNG_PY_TIMEOUT_MS`,
`LUNG_BUDGET`), a doom-loop guard on identical blocks, and the **verifier gate** `LUNG_VERIFY=cmd`: the agent may not
finish until the command passes in the jail (`finish_needs_verifier`, now wired).
First self-edit: lung's own agent, in a throwaway git worktree with the Lean toolchain mounted read-only and
`LUNG_VERIFY='lake build Lung.Cost'`, added and proved `weightedCost_completion_mono` in `impl/Lung/Cost.lean`
(5 model calls, 69% of prompt tokens cached); an independent `lake build` of its diff passes. A run without the gate had
reported the work done while the proof did not build, which is why the gate matters.
Next for self-hosting: the task flow (issue -> worktree -> commit on a branch -> push a PR), a path policy
(now only the lander's own files read-only to the agent), `apply_patch`-style multi-file edits, blue/green promotion of a built binary.

## Worktree discipline (Worktrunk), adopted across lung
`wt` is pinned in `mise.toml`; `scripts/wt` runs it with lung's layout (`~/src/witt3rd/lung.wt/<branch>`, no squash so the
Conventional Commits survive). `.config/wt.toml`: `post-start` copies the `.lake` build cache (a new worktree builds in 2 s
instead of minutes), `pre-merge` runs Tier 1, `post-merge` pushes `main` and runs Tier 2 in the background. The primary
clone stays on `main`; every change lands through `scripts/wt merge` (docs/worktrees.md, AGENTS.md).
Dogfooded: since adopting it, every change (including the two fixes the dogfooding found) landed this way. `scripts/task <id>
"<prompt>" [--land]` runs lung's own agent on a task in such a worktree, jailed, with the lander's own files (`scripts/protected-paths.txt`) mounted read-only (`LUNG_JAIL_PROTECT`, itself written by lung's
agent: 32 model calls, 79% cached, landed through the Tier 1 pre-merge hook), the verifier gate (`LUNG_VERIFY`) and
`LUNG_REQUIRE_CHANGE`; the harness, not the agent, commits. End to end with `LUNG_PROVIDER=github-copilot
LUNG_MODEL=claude-haiku-4.5`: a README task ran, committed, rebased, passed Tier 1 and landed.
Findings from the dogfooding (each fixed through a worktree): a verifier that only checks "the tree builds" passes on an
unchanged tree, so the agent could "finish" having done nothing (-> `LUNG_REQUIRE_CHANGE`); an empty model reply was
accepted as an answer (-> a failed call); python output over the admission cap crashed the scheduler assertion (-> output
cap and draining ready work before blocking); `scripts/wt` operated on the primary clone from inside a worktree (-> runs in the
caller's directory). Model dependence: deepseek-v4-flash via OpenRouter emitted its own `DSML` pseudo-tool syntax instead of a
python block and got nowhere; claude-haiku-4.5 via Copilot followed the protocol. Native tool calling would remove that
sensitivity.

Done (Tier 2, FBIP / zero-allocation gap, honestly; superseded by `scripts/cgate.py`, decision 0008): `scripts/alloc_ratchet.py` scans the compiled C of the hot path
(`.lake/build/ir`: the runtime's push/perform/complete/runOne/cancel/inject/apply and the agent step, issue and fit, with the
lambdas and specialisations Lean splits them into) and counts allocation sites (constructors, closures, array growth and copies,
strings). `scripts/alloc-baseline.txt` recorded 76 at the time (the agent step alone 43). The script and its
baseline are retired (decision 0022): no gate compares the counts any more, so this is a measurement of the past, not a
ratchet. It was never a proof anyway: the array runtime still allocates and the target is 0, reached with the ring mailbox.

Done (this stretch): per-role models and drift (`Lung/Models.lean`, `lung-agent models`), `steer_task` / `steer_steward` over a durable
idempotent inbox (`Lung/Inbox.lean`), the allocation ratchet (Tier 2), and the signed journal head (`Lung/Sign.lean`). Each is
tested offline in Tier 1 (`test_models.sh`, `test_steer.sh`, `test_journal_sig.sh`) or Tier 2 (`alloc_ratchet.py`).
