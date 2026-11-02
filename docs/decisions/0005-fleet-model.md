# 0005 — The fleet model is rung-fleet's, built on lung's verified core

**Status: proposed (owner to confirm the items marked ?).** Source: `~/src/witt3rd/rung/docs/rung-fleet-props.md`
(normative) and `rung-fleet-notes.md`. Lung replaces rung, so lung keeps the *paradigm* (chief, stewards, crew; the
record as truth; a typed brief; completion judged apart from its author; a restart that loses nothing) and replaces the
*implementation* with its own verified kernel. Not read: `paradigm-port.md` and `rung-fleet-r1/result.md` (they live in the
firstmate agent's home on another machine).

## Where lung stands against the props
| rung-fleet prop | lung today |
|---|---|
| 2.x roles; tree of depth three; crew cannot start crew; the principal talks to one chief | **Spec'd and proved** (`Topology`, the channel rule, `Roles`). Runtime: a fixed five-actor demo; the steward is a stub sink |
| 3 typed ladder (spawned, assigned, active, done, retired; held, stalled) | `WorkItem` has a *different* ladder (commissioned, working, blocked, needsDecision, paused, budgetLimited, failed, succeeded) and `succeed` comes from the worker itself. **To reconcile** |
| 3.3 typed brief (what, how it is done, how delivered, autonomy) | **Missing**: a commission is a bare string |
| 3.5 done only on the verdict of a validator disjoint from the author | **Missing as a role.** Tier 1/2 and the verifier gate are machine validators run by the harness; no reviewer agent, and `succeed` is not gated on a validator |
| 3.6 retire only by consuming proof the work landed | **Missing** (the worktree flow lands work, but no spec ties retirement to it) |
| 3.4 same obstacle twice escalates one level; stalled is a transition | Partly: `supervise`, the watchdog (`judge`), the doom-loop guard |
| 4 the durable record is the delivery; receipts consumed once; idempotent by correlation id | The journal is durable and replayable. **Missing:** typed receipts, and **correlation ids** (an `Envelope` has none, so a retried delivery is not deduplicated) |
| 5 verbs spawn, assign, steer, read, list, stop; read/list for a read-only role | steer (inbox, buffered), stop (cancel) exist. **Missing:** spawn/assign/list/read as *agent-callable verbs* and an observer role |
| 6 authority tokens for merge/discard/irreversible; policy a subset of the parent's; no model downgrade without authority | Subset: `attenuated` (spec'd). Irreversible effects typed (`irreversible_once`). **Missing:** an authority token only the principal's channel can produce |
| 7 the host's own record is the queue; an issue tracker is the ledger, a reference, never the queue; a decision is a held item with a key | The journal is the record. **Missing:** keyed holds; any link to GitHub issues |
| 8 restart is a non-event; escalation one level at a time; away state is a record fact | Recovery (`settle_*`), `supervise` escalation: have. **Missing:** away state |
| 9 model resolved in one place (default, role, instance); drift check; hard spend cap | Budget/mandate (`spawn_sound`): have. **Missing:** model per role, the drift check |
| 10 local first, same verbs remotely | local only |

## Decisions (proposed)
1. **The queue is the journal.** A chief's and a steward's work items live in their own journals and survive restart; GitHub
   issues (the fleet-charter convention: charter, ask, work item with *Intent* and *Done when*) are the **ledger**, referenced
   by an item and never required to resume (props 7, 7.2). Losing GitHub loses a link, not the work. ?
2. **A reviewer is a role, not a gate.** The validator is a read-only crew kind with a fresh context (a different model by
   preference); `succeed` becomes an event only a validator (or the harness's gates) can produce, disjoint from the author
   (props 3.5). It is judged against the brief's *how it is done*. ?
3. **Reconcile `WorkItem` with the ladder**: add `spawned`, `assigned`, `done`, `retired`; `held` is `needsDecision` plus a
   key; `stalled` is the watchdog's transition; `retired` consumes landed proof. One lifecycle, proved.
4. **Typed brief** replaces the bare commission string: goal, definition of done (the verifier command and the validator's
   criteria), delivery (branch/PR/none), autonomy (what the crew may do). The machinery refuses a missing field.
5. **Correlation ids and receipts** in the envelope: delivery is idempotent by id and a receipt is consumed exactly once.
6. **Authority tokens** produced only at the principal's channel gate merge, discard and anything irreversible; a standing
   grant is scoped to a project and an original request.
7. **The chief's instructions are consumer text**, not part of the kernel (props 1.4): how a chief intakes, escalates and
   reports is a system text supplied when it starts; the kernel supplies the verbs, the ladder and the records it relies on.
8. **Native tool calling is required** for chiefs and stewards (they act by verbs, not by writing Python): verbs are typed
   tool definitions dispatched through the total `dispatch` (capability by role, `Roles.lean`). Not built yet: lung has the
   text `TOOL` protocol and the Python action channel only. Crew coders keep the Python channel.

## Order of work
L1 spec: the reconciled ladder, brief, correlation ids and receipts, authority tokens, the validator rule (all proved).
L2 runtime: native tool calling; verbs `spawn/assign/steer/read/list/stop` as tools; a steward actor that spawns crew in
worktrees (today's `scripts/task`, but inside the verified kernel); the chief/steward system texts.
L3 the validator crew kind and the landed-proof retirement. L4 the GitHub ledger adapter (issues in, status out) as a
consumer extension. L5 model per role, drift check, away state.

## L1 done (specs, all proved)
`Delegation.lean`: the ladder as a total `Task.step` (a skipped transition is `none`): `assign_needs_complete_brief`,
`done_needs_disjoint_validator`, `author_cannot_complete`, `coder_cannot_complete`, `retire_needs_proof`,
`retire_only_from_finished`, `retired_absorbing`, `active_from_assigned_or_back`, `hold_then_resolve`,
`wrong_key_keeps_hold` (only the right key closes a hold), `stall_then_recover`, `held_has_exit`, `stalled_has_exit`,
`live_can_fail`; authority: `only_principal_mints`, `no_token_only_ordinary`, `token_does_not_widen`.
`Delivery.lean`: `deliver_idempotent`, `deliver_many` (any number of retries leaves one line), `receipt_names_the_line`,
`deliver_append_only`, `deliver_fresh`, `consume_once`, `consume_needs_issue`.
`Validator.lean`: `validator_cannot_write`, `validator_attenuated` (strictly less authority than a coder),
`crew_kinds_cannot_dispatch`. `WorkItem.lean` stays as the per-agent-run status; the fleet-level ladder is `Delegation`.
Not yet: the runtime (L2): native tool calling, the verbs as tools, a steward actor that spawns crew, and nothing reads
`Brief`, `Msg` or `Token` yet.
