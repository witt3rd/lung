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

## L2 done (first cut): native tool calling, the steward, crew, validator, authority
- **Native tool calling** (`Lung/Native.lean`): the provider's own `tools`/`tool_calls`, stored in the append-only text context
  as small JSON envelopes and rendered back deterministically, keeping every call paired with its result (an orphan becomes
  plain text; a missing result is synthesised). Crew coders get one tool, `python` (the jailed executor); `LUNG_FENCED=1`
  keeps the fenced-block channel. Works with `claude-sonnet-5.5` via Copilot and `deepseek-v4.1-flash-1017` via OpenRouter.
- **The steward** (`Lung/Fleet.lean`, `LUNG_ROLE=steward`): verbs `delegate`, `validate_task`, `rework_task`, `land_task`,
  `list_tasks`, `read_task`, `stop_task` as native tools. Every state change goes through the spec's `Task.step`, so a
  missing brief field, an unvalidated "done", an unlanded retirement are refused by the proved function. The queue is the
  steward's own append-only ledger (`tasks.jsonl`); members' output is kept as logs; the steward may not finish with open
  work (`finish_needs_settled`) nor repeat a read-only call forever.
- **Crew and validators are separate `lung-agent` processes** (`scripts/task`, `scripts/validate`): isolated members with
  their own journals. The validator's workspace is mounted **read-only** (it cannot write what it judges), it must end with a
  `VERDICT:` line (`LUNG_REQUIRE_PATTERN`), and it is a different actor from the author (`done_needs_disjoint_validator`).
- **Authority**: `land_task` is refused unless a token for (project, request, merge) exists. Tokens are minted only by the
  principal's CLI (`lung-agent grant PROJECT REQUEST merge`, `mint .principal`), stored in `~/.lung/authority`, which the
  agent's jail cannot see; `permittedB_iff` ties the runtime check to the spec.
- Live, end to end (Copilot `claude-sonnet-5.5`): delegate -> crew coder edits `docs/worktrees.md` in its own worktree and
  commits -> a disjoint read-only validator PASSES it -> `land_task` is refused without a token; the steward reports
  "validated, not merged".

### Incident: a recursive steward (and the guard it produced)
The first live run used a binary that did not clear `LUNG_ROLE` for its members, so every crew process started as a
steward and delegated again: **584 worktrees, 584 journals and several hundred model calls on the Copilot subscription**
before I killed it (main was never touched; the worktrees were removed). Causes: members inherited the steward's
environment, and nothing enforced "a crew member cannot start crew". Fixes: members are started with `LUNG_ROLE` and the
steward's state cleared; a member runs at `LUNG_DEPTH` one deeper and **steward mode is refused at depth >= 1**
(`spawn_depth_bounded`, and Tier 1 now checks it); a live-task cap per steward (`LUNG_MAX_TASKS`); a repeat guard on
read-only verbs. Lesson: a spec theorem about depth is worthless until the runtime enforces it at the process boundary.

Still open: `steer_task` to a running member (needs an inbox for members), keyed holds and the principal-facing chief
(L2c), the GitHub ledger adapter (L4), model per role.

## L2c / L4 done (first cut): the chief and the ledger
- **The chief** (`Lung/Chief.lean`, `LUNG_ROLE=chief`, fleet depth 0; steward is depth 1, crew 2). It does no project work.
  Verbs (native tools): `list_asks`, `take_ask`, `start_steward`, `verify_ask`, `ask_principal`, `close_ask`, `list_items`,
  `read_item`. Its **queue is its own record** (`items.jsonl`); the ledger is a reference (props 7, 7.2). Every transition
  goes through `Task.step`: an ask without an Intent or a Done when is refused (never guessed), `close_ask` is refused unless
  a validator that is not the steward passed it, and it may not finish with an ask still assigned or active.
- **A decision for the principal is a held item with a key** (`ask_principal`): posted to the ledger as `## Decision required`
  and closed only by `lung-agent resolve KEY "answer"` (the principal's channel), never by a report that happens to answer it.
- **The ledger** (`Lung/Ledger.lean`): `file:DIR` (offline) and `gh:OWNER/REPO#CHARTER` (the fleet-charter convention: asks
  are the charter's native sub-issues with an `## Intent` and a `Done when:` line; status goes back as comments and the
  `awaiting-user` label). **GitHub writes are off unless `LUNG_LEDGER_WRITE=1`**; reading is harmless.
- Tested offline in Tier 1 with a mock model, stub steward and validator (`scripts/test_chief.sh`): the verified path, a keyed
  hold that waits for its resolution, the refusal of a vague ask, and the GitHub backend's parsing of sub-issues via a `gh`
  shim. **Not run against a live model or a real GitHub issue** (the live path needs a charter issue and spends model calls:
  do it under the call breaker, with `LUNG_MAX_ITEMS` small, and with `LUNG_LEDGER_WRITE` off first).
- Not done: closing the GitHub issue itself (a note is written; the principal or charter owner closes), the away state,
  `steer_task`, model per role, and a chief process that stays up between principal messages (today a chief run ends when its
  asks are settled or held; a held ask resumes in the next run, from the record).

## Per-role models and the drift check (props 9, 9.1)
`Lung/Models.lean`: the model each kind of agent runs is resolved in one place. Precedence, most specific first:
`LUNG_MODEL_<KIND>` (chief, steward, crew, validator), then `LUNG_MODEL`, then the house default for the route (Copilot
`claude-sonnet-5.5`, else OpenRouter `deepseek/deepseek-v4.1-flash-1017`). A spec may name its provider
(`copilot:claude-sonnet-5.5`, `openrouter:deepseek/...`), so the validator can run on a different provider than the coder, which is
the point: a validator that shares the coder's model shares its blind spots. Members inherit the environment, so one set of
variables configures the whole tree and each process resolves only its own kind (the scripts set `LUNG_AGENT_KIND`; a
chief or steward is `LUNG_ROLE`). `lung-agent models` prints the resolution for every kind and what decided it.
**Drift:** after each call the model the provider says it served is compared with the configured one (aliases such as `~x-latest`
resolve to dated ids, so the comparison drops `~`/`-latest` and accepts a prefix); a mismatch prints `[drift]` and is counted in
the run's `[metrics]` line. Not done: making drift a hard failure (`LUNG_MODEL_STRICT`), and props 6.3 (no model downgrade
without the principal's authority; it needs a ranking of models, which is a policy decision).

## Steering (props 5.1): `steer_task` and `steer_steward`
A steer is a **durable item in the target's inbox, read at its next boundary**, not an interruption (`Lung/Inbox.lean`). The inbox
is a directory (`LUNG_INBOX`, set by the parent when it starts a member); an item is a file named by its correlation id, written
whole by a rename, so delivery is idempotent by id (an id already queued or consumed changes nothing) and each item is
delivered once (moved to `done/`). The member's driver drains it at each model-reply boundary and hands the items to the agent as
steers (the agent's existing buffer: delivered at the next turn boundary, never lost, `pending_kept`). A steward steers a running
crew coder with `steer_task`; a chief steers a running steward with `steer_steward`; both are refused unless the member is
running and active. Tested offline in Tier 1 (`scripts/test_steer.sh`: the driver reads its inbox and the agent carries on
instead of stopping; a steward's `steer_task` reaches a stub crew process, and is refused once it has finished).
Not done: steering a member that is blocked inside a long model call is still only read at its next boundary (that is the
design); a message to a member that has already exited is refused, not queued for a restart.

## First live chief run (file ledger, one ask), and what it found
Copilot `claude-sonnet-5.5` as chief and steward, `deepseek-v4.1-flash-1017` via OpenRouter as validator (per-role models, live), one
ask, `LUNG_MAX_ITEMS=1`, call breaker 200/hour, merge authority withheld. Two real bugs, both fixed and tested:
1. **A parameterless tool arrives with `"arguments": ""`** (Copilot does this for `list_asks`); `Json.parse ""` failed, so every
   no-argument verb answered "not valid JSON". The chief gave up honestly after 4 calls. Empty arguments now mean `{}` (self-test).
2. **A rebuild under a running chief broke the steward start.** The post-merge hook rebuilt `lung-agent` while the chief ran, so
   `IO.appPath` read `... (deleted)` and the steward could not be spawned; it exited 255 with no report, and the ask was stuck
   `active` with no way to restart it. Fixes: a steward starts from `/proc/self/exe` when the path is deleted (same build as its
   chief), and a chief may **start a dead steward again, at most twice** (`DIED ... Restarts used: n of 2`; a start while it is
   running is refused; Tier 1 tests the restart). The wider lesson stays open: agents should run from a pinned copy of the binary
   (blue/green promotion), not from the tree that gets rebuilt.
What the chief did well with a broken steward: it did not invent a result, it held the ask for the principal with a decision that
stood alone (evidence, options, a recommendation, what stays stopped), exactly as the props ask.

Second live run (after those two fixes): the whole chain ran: chief -> steward (one task) -> crew coder (committed one correct line on
`agent/t1`) -> steward's validator PASS, in about 57 model calls across four processes. It then found a design flaw: **the chief's
validator judged `main`, but delivered work waits on a branch until it is landed**, so a correct change was failed (and the
validator invented an unrelated `lung.journal` change). The chief escalated, again honestly, with a stand-alone decision. Fix:
`verify_ask` takes the delivered `ref` (the steward's report must name each task's branch), and `validate_repo` then judges that ref
(`git diff main...<ref>`), not main. Lesson: verify the artifact that was delivered, not where it will end up.

Third live run (all fixes in): the chain completed in about 41 model calls: chief -> steward -> crew coder (one correct line on
`agent/t1`) -> steward's validator PASS -> the chief's validator (a different provider, OpenRouter deepseek, judging the delivered
ref) PASS. And it found the next hole: **the chief closed the ask with the work still only on a branch** (`close_ask` retired it
with a `merged` proof it never checked). Props 3.6 says retirement consumes proof the work *landed*. Fixed: `close_ask` now
requires the delivered ref to be reachable from `main` (`git merge-base --is-ancestor`); a verified change that has not landed
stays `done`, and the merge decision is a **keyed hold recorded on the done item** (`ask_principal` no longer needs the ask to be
active), closed only by a resolution carrying its key. Tier 1 tests both (`test_chief.sh` case 6). The chief's own report was
honest ("closed, but not merged"); the system was wrong, not the model.
Open: the chief cannot land work itself even with authority (`land_task` is a steward verb); the chief asks the principal, who
grants a token, and a steward lands it. That chain (grant -> steward land -> chief close) has not been run live.
