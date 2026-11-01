# Study: prime-agent (`~/src/ext/prime-agent`)

A Rust port ("pa-*" crates) of Prime Intellect's TypeScript harness: a **Recursive Language Model (RLM)** agent whose
one built-in tool is a persistent Python REPL, with child agents as function calls (`rlm.spawn`), plus a **continual
harness** that refines supplemental prompts/skills/memory. Read: `pa-agent/src/agent_loop/*`; in `pa-core`:
`autonomous/*`, `goals.rs`, `session_engine/{auto_retry,provider_failover,rlm_host,...}`, `kernel/*`; in `pa-daemon`:
`lease, ownership, journal, boot_reap, revival_gate, recovery_pacing, backpressure, hold_refusal, peer,
rlm_ledger, rlm_children, agent_messaging, overflow_compaction, compaction_supervision, goal_continuation,
autonomous_continuation, signal_drain`; `prime-agent-runtime/src/rlm/repl.md` (kernel protocol v3).

## Shape
Not a new loop: `pa-agent`'s `run_loop` is a **direct port of pi's loop** (same steering / follow-up queues, parallel
tool batches, abort racing) with two additions at the natural turn end: `should_stop_after_turn` / `should_stop_before_turn`
hooks and a third queue, **continuation messages**. What is new is everything *around* the loop, which is the part lung's
chief/steward/crew runtime has to specify: a **supervisor daemon with one worker process per session**, leases, journals,
revival rules, backpressure, a spawn ledger, and bounded autonomy.

## What prime-agent does that lung's spec does not yet say

1. **Turn-end priority ladder.** After a turn: steering > follow-up > continuation. Continuation itself has a ladder:
   an active **goal** (exclusive priority) before **autonomous** continuation. Post-turn hooks are raced with abort; an
   abort during a hook collapses to a clean stop (`settle_post_turn`).
2. **Bounded autonomy, with an external verifier.** Autonomous mode (no human available) has hard limits: 3 continuations,
   12 turns, 80k tokens, 30 min; **gates** (shell commands) run after each turn, retried at most 3 times, each with a 5 min
   timeout and output capped (6000 chars to the model, 1 MiB per child). A passing gate stops the run. **A failing gate is not
   re-run over an unchanged workspace**: a workspace snapshot (git status + HEAD diff + hash of untracked files) is compared
   to the last failed run, so repetition without change is suppressed (a progress requirement, cf. rung's doom loop). The agent
   "must not end the session itself; the verifier/evaluator decides completion". The continuation prompt tells the model to
   assume-and-verify rather than ask, and to prove blockage with host-observable evidence.
3. **Structured concurrency for goals.** A goal's continuation is **deferred behind unsettled RLM descendants and live
   background `bash()` handles** until they settle. Parents do not continue past outstanding child work.
4. **Provider failover chain.** A turn that fails is retried quickly on the current provider (jittered +-20%, the port's
   deliberate divergence from the TS original); a spent per-provider budget routes to the **next provider serving the same model**,
   and the **primary is restored** after success. Permanent/deterministic failures (rejected request, context overflow,
   unsupported tool) **never walk the chain**: "it fails the same way on every provider". A whole-episode ceiling binds first. When
   a server-requested wait exceeds the policy cap the session is **parked** (quota park) instead of giving up or busy-waiting.
5. **Overflow compaction.** The overflowing error turn is dropped from the loop context, the context is compacted **once**, and
   the turn is re-issued; one attempt per overflow, reset by a new prompt or a settled non-error turn. Compaction **abort is
   supervised**: abort acknowledges immediately; a worker too wedged to answer its own abort gets a durable terminal declaration and a
   synthetic `compaction_end` after a grace period, so no loader hangs.
6. **Leases: one owning daemon, one owning worker.** A session file's lease is `owner.json` (token, pid,
   `process_start_id`, session path) acquired by atomic rename, with a guard lock serializing updates; stale owners are
   reclaimed (pid + start id defeat pid reuse). A refused create reports the holder. Each RLM child runs in **its own supervised
   worker process** (isolation, not threads).
7. **Boot recovery with a revival gate.** Four vetoes in order decide whether a dead worker is relaunched at boot: it was given up
   on (`failed`, a durable verdict); its session is `archived` (**stopped sessions never come back through automatic paths**); a live
   lease holds the file; the newest `busy` journal record is stale (>30 min). Clock skew is bounded (60 s) and a far-future stamp does
   not zero the age: **"uncertainty never revives"**. Recovery fan-out is **paced** so a huge sessions dir cannot relaunch everything
   at once. Boot also **reaps same-socket predecessors**, and a kernel's `bash()` process groups are written to an **orphan journal**
   so the host can reap them when a killed kernel could not.
8. **Recovery journals.** Append-only JSONL, one `fsync` per record; batch append is all-or-nothing; the loader **skips a partial
   write's truncated trailing line**. Records: latest busy/operation state and queue snapshots (what was in flight, what was queued).
9. **Backpressure with typed refusal.** Bounds: 128 in-flight requests per worker, 4096-slot event ring (a slow reader drops on lag: the
   defined backpressure), 32K outbound per client, a dispatch permit acquired *before* spawning a task so a saturated connection stops
   reading its socket (transport flow control). A **client request** to a saturated worker is answered immediately with typed
   `worker_overloaded` and **never queued, so a retry cannot duplicate it**; **supervisor-internal traffic waits** (inside its own
   timeout), never refused. A compile-time assert keeps outbound capacity above in-flight capacity.
10. **Peer transport.** Worker-to-worker direct delivery with supervisor-routed fallback. A client never learns a worker's bootstrap
    token: the supervisor issues a **single-use grant, TTL 10 s, burned on first use before the token is even checked**, so a leaked or
    replayed ticket is worthless. Roster is keyed by agent id with indexes on active session and canonical session file, so lookups
    converge across restarts.
11. **Spawn ledger.** Topology (parent/child edges, depth, names) is an **append-only ledger**, one file per sessions dir, records
    spawn / rename / delete **admissions**, read back instead of re-derived from session files, so non-resident (passivated) children stay
    visible. Bounded: 32 MiB / 100,000 records (**refuses to read beyond the bound**); depth >= 1 validated; a depth limit and name
    uniqueness are admission checks; replay **logs and skips a malformed line** instead of failing the read; appends are single small
    `O_APPEND` writes relied on for cross-process atomicity.
12. **RLM kernel protocol (a tool as a language runtime).** The model acts by writing Python cells into one persistent namespace;
    context is variables, children are `await rlm.spawn(...)`. The kernel is a JSON-lines subprocess with a version handshake
    (`ready`, protocol 3). Properties worth proving: requests run strictly in order except `interrupt`/`host_reply`/`bash_activity`; **exactly one
    `done` per id, after all its other events**; **an interrupt that arrives before its request starts is parked and delivered when it
    becomes active** (no lost interrupt); a request stays interruptible until its `done`; a malformed line yields an `error` event and the
    runtime keeps serving; output is size-capped (1 Mi chars for results, 16 Mi for displays/host requests, 64 Ki per frame); fd 0 is
    rebound to `/dev/null` so user code cannot eat protocol frames; the kernel calls the host through **typed `host_request`s that the host
    validates**. State survives resume via a **per-variable best-effort snapshot** (an unpicklable object is skipped and reported, never
    aborting the snapshot).
13. **Continual harness / self-improvement boundary.** Supplemental prompts, skills and memory are durable state refined by
    **small, evidence-backed updates**, gated and triggered automatically, with snapshots for rollback; **the base system prompt is
    immutable**. This is the lean4c-sdlc split in practice: locked specification, free implementation. `/refine` and its gate are the
    agent-facing analogue of the spec lock.
14. **Graceful drain, then force.** First SIGTERM/SIGINT begins a drain (work refused at the gates, running turns settled by a routed
    shutdown flush barrier); a later signal forces exit and skips teardown ("runtime teardown can wait forever on blocked worker I/O").

## Requirements this adds (see `loop-coverage.md`)
A. Turn-end priority ladder (steer > follow-up > goal > autonomous), abort-collapsing hooks.
B. Autonomy bounds (continuations, turns, tokens, wall time) and verifier gates that cannot be ended by the agent; failing gate
   suppressed on an unchanged workspace (progress requirement).
C. No continuation past unsettled descendants (structured concurrency).
D. Failover chain + restore, permanent failures never walk it, whole-episode ceiling, quota park.
E. Supervised abort with grace and synthetic terminal event; compaction once per overflow.
F. Lease: one owner per actor identity; pid + start-id; stale reclaim; guard lock. Isolation per child (process or arena).
G. Revival gate with the four vetoes and "uncertainty never revives"; recovery fan-out pacing; stopped is durable.
H. Journal: fsync per record, all-or-nothing batch, truncated tail skipped, orphan-process journal.
I. Typed refusal on saturation, never queued; internal traffic waits; flow control by acquiring a permit before work.
J. Single-use, short-TTL, burn-before-check grants for direct peer channels; roster indexes.
K. Spawn ledger as the source of topology: bounded size, append-only, admission checks (depth, name), replay skips bad lines.
L. Tool-runtime protocol: ordering, exactly-once `done`, parked interrupt, caps, handshake, untrusted host requests.
M. Immutable base + gated, evidence-backed, snapshot-rollbackable supplements.
N. Graceful drain then force.
