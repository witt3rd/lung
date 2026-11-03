# 0007 — The system proof architecture

**Status: PROPOSED, awaiting the captain's approval** (it is a spec-level design: it decides what `spec/` is for). It makes
invariants 1 and 2 of decision 0006 structural, so that drift is a build failure rather than a review finding.

## The premise (docs: `lean4c.md`, `lean4c-sdlc.md`)
Specify and prove in Lean; generate C that is **closed** under those proofs. The one claim of the whole project is a single theorem
about the program that runs, and it must be statable in one screen. Today it is not: the spec is 28 modules proved in isolation,
and the executable is a large driver outside them. This decision replaces "a pile of modules" with **one system definition** that
every module is a part of, and a **closure rule** that ties the binary to it.

## 1. One machine, one alphabet, one proof tree
There is exactly one agent machine. A role (crew, steward, chief, validator, cookie, augur, forge) is a **`Profile` value**; no
function in the verified core takes a role.

```
Profile  := data: system text · tool bundle · capability policy · model route · limits · memory scope · queue/continuation policy
State    := the agent's whole state: context, budget, phase, steer/follow-up queues, tool batch in flight, memory cursor, journal cursor
Event    := closed alphabet: deliver · llmReply · llmFailed · toolDone · memoryReply · tick · cancel
Effect   := closed alphabet: send · callLlm · runTools (a batch) · memory · persist · timer · commission (start a child)
step     : Profile → State → Event → State × List (Checked Effect)
```
`Checked p s e` is `e` together with a proof `permitted p s e` (proof-carrying actions, `lean4c.md` §5.2): the only way to build an
effect is through the policy check, so an unpermitted effect does not typecheck. Today `Effect` has two constructors (`send`,
`callLlm`) and the whole tool loop, memory, persistence and delegation live in the unverified driver. They move into `step`.

## 2. Five layers, each a Lean interface with laws, each composing into the next
| Layer | Contents | Proves |
|---|---|---|
| **L0 Types** | ids, `Payload`, `Block`, bounds | well-formedness |
| **L1 Kernels** | admission (`intake`), context elision and compaction, cost, redaction, journal chain, bounded queues | each kernel's functional correctness (e.g. `intake` covers its input, `elideUntil` fits or is stuck) |
| **L2 Core** | `Profile`, `State`, `Event`, `Effect`, `step`, `Inv` | `Inv p s → Inv p (step p s e).1` for every `p` and `e`; every effect is permitted; tool calls are paired; budget never exceeded; journal-before-effect |
| **L3 World** | many cores, mailboxes, topology, scheduler; journal, replay, recovery; protocols between cores (delegation, delivery, validation, leases, supervision) | channel rule; replay reproduces the world; recovery settles every in-flight call; the protocols' ladders hold as **trace properties of messages between identical cores**, not as separate agent kinds; liveness under a fair scheduler |
| **L4 Boundary** | one `HandlerSpec` per `Effect` constructor, and the interpreter that runs `step` against handlers | **conditional safety**: if every handler meets its `HandlerSpec`, every execution satisfies the L2 and L3 properties |

## 3. The system theorem (the whole claim, one statement)
For every `Profile` set, every fair schedule and every input, if the handlers satisfy their `HandlerSpec`s, then in the running
system: (1) every agent's `Inv` holds at every step; (2) every effect that ran was permitted by its profile's policy; (3) replaying
the journal reproduces the state; (4) memory and allocation are within bound; (5) every commission ends with a result or a journaled
`interrupted`; (6) no tool call is unpaired and no irreversible call runs twice; (7) no message crosses a forbidden channel;
(8) the budget is never exceeded. Everything in L4 that is *not* a handler is verified; the handlers are the trust boundary.

## 4. The handlers are the only unverified code, and they are few
`callLlm` (HTTP/TLS, streaming), `runTools` (the jail and its executors), `persist` (journal file, signature), `memory` (Prospecta),
`timer`/clock, `commission` (starting another core, in-process or over a process transport). Each has a written `HandlerSpec`
(what it promises: e.g. `callLlm` returns exactly one completion; `persist` is durable before it acknowledges). Each is a named
item in `docs/trust-boundary.md` and the future target of C verification (RefinedC or VST), not a hole.

## 5. Closure rule (the mechanism that ends drift)
`main = interpret step handlers` and nothing else. A Tier 2 gate walks every definition `main` depends on and classifies it as
**spec** (L0 to L3, proved), **handler** (the named list), or **unverified**. The build fails unless the unverified set is empty;
until the migration ends it is a ratchet that may only shrink and is printed on every run. Three further structural gates follow
from the architecture:
- `Effect` is a closed inductive and the interpreter is an exhaustive match: a new effect in the spec breaks the build until its
  handler exists.
- No role name appears in `impl/` (a role is data).
- A spec change needs a captain token (`wt merge` refuses a diff touching `spec/` or the FFI boundary without one); the council
  reviews the spec diff only (`lean4c-sdlc.md` §1).

## 6. Where today's modules go
Actor, Journal, Recovery, Live → L3. Agent, Handoff, Context, Admission, Cost, Redact → L1/L2. Tools, Gate, Async → L2 (the tool
batch is part of `State` and `step`). Delegation, Delivery, Validator, WorkItem, Mandate, Supervisor, Lease, PeerGrant,
Continuation → L3 message protocols. Ingress, Watchdog, Schedule, Speculation → L3 event sources (a tick and an arrival are
`Event`s). Provider → the `callLlm` `HandlerSpec`. Roles → `Profile` values. A module that cannot be placed is removed or wired.

## 7. Obligation ledger (honesty about what is proved)
The system theorem is stated first and **proved incrementally**. Each open obligation is a named `Prop` definition (never `sorry`,
never an axiom) registered in `docs/proof-ledger.md`, generated from Lean, with its status (proved, open). Tier 1 prints
"N of M obligations proved" and the open count may only fall. A report may not say "verified" about anything outside the proved
set.

## 8. Order
1. Captain approves this design.
2. `spec/LungSpec/System.lean`: `Profile`, the closed alphabets, the `Core` obligations and the `HandlerSpec`s, with the system
   theorem *stated* (signatures and obligations only; compiles; no proofs claimed).
3. The closure gate and the obligation ledger (they measure the truth immediately).
4. Migrate by layer: tools and the batch into `step`; commission and delegation into protocols; queues and ledgers into journal
   projections; the driver shrinks to the interpreter; role branches are deleted.
5. Memory (Prospecta) and the continuous host land as an Effect, a handler and a Profile each, not as new machinery.

## 9. Addendum A: coverage of the rung-fleet paradigm
Source: rung's `docs/rung-fleet-props.md` (normative, 10 sections), `rung-fleet-notes.md`, `rung-fleet-paradigm-port.md` (a 14-section
supervisor deployment mapped kept/changed/dropped) and `records/rung-fleet/r1-two-hosts.md` (measured). lung keeps that paradigm and
replaces the implementation. Checked against sections 1 to 8 above: most of it is covered; nine gaps are closed here.

**Covered.** Roles, the brief, the validator disjoint from the author, the landed proof, authority tokens and the keyed hold are L3
protocols between identical cores (specs exist: `Delegation`, `Validator`, `Mandate`). The tree of depth three, the one interface to the
principal and escalation one level at a time are the L3 topology and channel rule. Delivery idempotent by correlation id, a kill losing no
completion, and recovery from the record are L3 journal, replay and recovery. A subset policy is L2 (`attenuated`). No consumer names and
chief instructions as text are the profile being data. The queue being the host's own with one writer is L3 once queues are journal projections.

**Gaps and their resolution (each becomes obligations in the ledger, keyed by the rung prop slug).**
1. **A named Host layer (L3b).** A host is a world slice plus: the journal's **single-writer lock** (`one live host per state
   directory`, a `persist` HandlerSpec obligation), a **stop authority** that records who stopped it and why (`stop-records-why`;
   a stopped member stays listed), an **instance index** (a projection of the world), and the **calendar** (a heartbeat is a calendar
   item; the `timer` effect and the `tick` event).
2. **Channel roles and observation.** `deliver` carries a channel role: `owner`, `peer` or `observer`. Obligations:
   `an-observer-cannot-prompt` (an observer's delivery is refused), `one-interface-to-the-principal` (no non-chief holds an owner
   channel to the principal; checked at admission), `a-read-only-role-watches-the-fleet` (list, read and follow the journal stream are
   pure projections; no effect). `read` and `list` are observations with no effect.
3. **Governor, quota, spend cap.** `Profile.limits` has **no default**: pace (turns per minute), a quota and a hard **spend cap** are
   required fields, so an unbounded agent cannot be constructed (R1 measured an idle host burning 600 turns per minute, about 1.5 GB of
   record per day, without a quota). The cap is a hard stop that records why (`a-spend-cap-stops-and-says-why`); an idle agent with
   nothing to do takes **no** turns (event-driven; the idle floor is zero by construction).
4. **The typed ladder, stated in Lean's terms.** `a-skipped-transition-does-not-compile` becomes an **indexed family**
   (`Task : Rung → Type`, transitions as functions between indices), so a skipped step is not constructible. Lean has no linear types,
   so `an-unconsumed-receipt-does-not-compile` and the single-use authority become **consumption by state**: a receipt or token is
   removed from the state by the transition that uses it, with a proof that each id is consumed at most once. The current `Delegation`
   spec is a runtime-checked step function and is to be rebuilt this way.
5. **Model policy as spec.** `models-are-resolved-in-one-place` (default, then role, then instance), `a-call-is-checked-against-its-
   configuration` (drift is a hard failure, not a warning) and `a-model-downgrade-needs-authority` move from `Models.lean` (no spec
   behind it) into an L1 kernel and an L2 check on the `callLlm` effect.
6. **Schema evolution of journal kinds** (`crew-record-kinds-are-fleet-owned`): kinds are append-only and a reader **skips a kind it
   does not know**. An L1 journal law, proved.
7. **Obligations and the away state in `State`** (`an-obligation-closes-by-a-record`, `away-state-is-a-record-fact`): a promised reply,
   an open hold and a queued item are fields of `State`, closed only by the durable event that answers them; the away state is a
   journal fact that survives a restart and limits what is surfaced to the principal.
8. **Limits by design.** The ledger has three statuses: **proved**, **open**, **limit**. A limit is a claim no machine decides
   (`principal-facing-text-states-outcomes`); it is recorded with who carries it (the profile's text), and a report may not call a
   limit verified.
9. **Placement is not a guarantee** (`placement-is-local-first`, `remote-uses-the-same-verbs`): the `commission` and `send` handlers
   are transport-agnostic (in-process, a process, stdio over SSH, later a scheduler), and no proof depends on where a member runs.

**Traceability.** Every obligation is named by the rung prop slug it discharges (for example `unlanded_work_is_never_retired`), so
rung-fleet's conformance view and lung's ledger are the same list, and the numbered tree in `rung-fleet-props.md` is the checklist for
the paradigm. Props that are consumer text (the chief's instructions, sections 1, 9, 13 of the paradigm port) are **profile data**, not spec.

**Acceptance baselines from R1** (rung, Rust, native hosts): about 20 MB resident per host, about 5% CPU and 1 MB per minute of record
growth per active host, 0.5% CPU when paced, a 5.5 MB gateway for ten instances. A lung member is an actor in one process; the targets
are an order of magnitude or more below these (the mock swarm measured about 500 B per agent), and an idle member's floor is zero turns.

## 10. Progress log
- **2026-11-02, `System.lean`**: the closed alphabets, `Profile`, `Core`, `Reach`; `reach_inv`, `reach_left_within_cap`.
- **`AgentCore.lean`**: today's agent step is a `Core` (`agentCore`); every law proved from the existing theorems.
- **`Ledger.lean`** and `docs/proof-ledger.md`: every claim with its status, ratcheted in Tier 1.
- **`Turn.lean`**: the tool turn moved from the driver into the step. A reply with tool calls is held; every call is checked
  (known, valid, granted, not a repeat, batch well formed) and the refused ones are answered at once; the runnable ones leave as
  **one batch**; results return in any order, once each; when all are answered they are delivered in call order and the held reply
  is applied. `turnCore` is a `Core` (all laws proved); pairing, order, answer-once and "no call runs unless permitted" are
  theorems. The driver's remaining job for tools is the `runTools` handler.
- Next: the interpreter (the driver as handlers over `turnCore`); then steering and the inbox, the verifier gate and the nudges
  (all policy now in `Main.lean`) as events and laws; then fleet and chief verbs as tools in the registry.
- **`Lung.Interp` and the `lung-core` binary** (migration step 3): the interpreter over `turnStep`. `callLlm` and `runTools` are
  handlers; the loop, budget, checks, pairing and order are the proved step. Tested offline (`scripts/test_core.sh`): one reply
  with three calls, two run as a batch, the unknown tool refused by the machine, results paired in call order. It has no journal,
  steering, compaction wiring beyond the step's own, fleet verbs or chief verbs yet; `lung-agent` is unchanged. The model-call
  plumbing was moved out of `Main.lean` into `Lung.Llm`.

## 11. Ports: everything outside the core is open to any compliant implementation (captain, 2026-11-02)
The principle is dependency injection, stated so that proofs survive it: **every effect handler and every strategy is a port. A
port is a contract in the spec, at least one implementation, and a conformance suite. Theorems are generic over every compliant
implementation** (`∀ H, Compliant H → system_safe`), and the core names no concrete backend. A new backend is added by
satisfying the contract, never by editing the core. Cost: none at run time when the implementation is chosen at build time (Lean
resolves the instance statically); a launch-time choice is a tagged union at the edge, outside the hot path.

How a port is made:
1. **Contract** (`LungSpec`): a structure of laws, like `HandlerSpec` today (`llm_completes`, `tools_paired`). The laws are what the
   proofs may assume, and nothing more.
2. **Implementations**: named, selected by a profile or a launch setting, each listed in `docs/trust-boundary.md` with the contract
   it claims.
3. **Conformance suite**: one generic test per port, run in Tier 1 against *every* implementation including the mock; an
   implementation that has a proof instead (a pure Lean one) carries the theorem, not the test.

| Port (effect) | Contract, in one line | Implementations (today, then open) |
|---|---|---|
| `callLlm` | one completion or a typed failure per call; a real abort; usage reported | chat-completions over HTTP/TLS (OpenRouter, Copilot); mock; local inference |
| `runTools` | one answer per call by id; excerpted to the cap; isolation as profiled | bwrap Python jail; none; microVM; remote executor |
| `persist` / journal | total order; durable before ack; binding head; single writer with fencing | file + HMAC (today); SQLite WAL; replicated log; head anchored on a ledger |
| store | content-addressed texts out of line; redacted at the one door | in-memory; file; object store |
| `memory` | typed reads and writes; results journaled for deterministic replay | Prospecta; none |
| `timer` / clock | an event no earlier than asked | monotonic clock; simulated clock (tests) |
| `send` / `commission` | delivery idempotent by correlation id; transport-agnostic | in-process; process; stdio over SSH; scheduler |
| signer / anchor | the head binds the prefix; verification fails closed | HMAC key; hardware key; ledger anchor |
| credentials | a secret by name, never in a record | environment; doppler; OS keychain |
| ingress | an arrival is an event, stamped with its channel role | inbox directory; HTTP gateway; chat channel |
| observer | read-only projection of the journal | gateway; metrics; logs |
| ledger (work tracker) | an external reference, never state | file; GitHub issues |

**Strategies inside the core are open too**, where they are laws rather than I/O: the compaction strategy (handoff or summary), the
scheduling policy (`Schedule`), the tool policy (profile rules), the model resolver. Each is a parameter with the laws the proofs
use, and a `Core` instance is parametric in them (as `agentCore continues` already is).

What stays closed: the machine's own transition function and its laws. That is the one thing a compliant implementation may not
replace, because it *is* the proof.
- **`Persist.lean`** (migration step 4a): the journal as a port (`LogPort`: total order, durable acknowledgement, a head that binds
  the prefix) and `journaled C`, which makes the first effect of every step the record of its input, for any core. Proved for every
  compliant backend: recovery by replay reproduces the live state (`recover_eq`), a verified head pins the state (`head_pins_state`),
  and the journaled machine keeps the invariant and the spend cap. Open: the interpreter's promise that later effects wait for the
  persist acknowledgement, and settling the calls in flight at a crash over the Core.
- **Journal in `lung-core`** (migration step 4b): `Lung.Jnl` (a `LogBackend` port with file and memory instances, a chained `Journal`
  decorator, the event codec, the conformance suite) and the interpreter running `journaled turnCore`: the first effect of every
  step is `persist` of its input, handled before any other effect of the step. `lung-core --recover JOURNAL` replays the machine
  over the journal and settles what was in flight (`Turn.settleEvents`: cancel the held tool turn and fail its unanswered calls,
  or fail the model call as `interrupted`); nothing is run again. Tested with a crash injected after the n-th persisted event
  (`LUNG_CRASH_AFTER`). Not yet: the head signature (HMAC) over the new journal, the theorem that settling leaves nothing waiting
  (`system.recovery-settles-in-flight-over-the-core`, open), a second backend run through the interpreter.
- **`settle_quiet`** (proved): after the events recovery injects (`Turn.settleEvents`), no tool turn is held, no model call is in
  flight, and nothing was started: the only effects are the agent's report. The proof needed one more invariant (a held turn is
  waiting for at least one answer) and a duplicate-id argument (a reply with a call left to run has distinct call ids).
- **Steering and the inbox** (migration step 5): `LungSpec.System.intake` (accept an inbox item only if its id is not recorded: fresh, no
  duplicates, nothing lost, order kept, idempotent) and the machine's behaviour on a steer (`steer_buffers`, `followup_buffers`) are
  proved. `Lung.InboxPort` is the inbox as a port (at least once; directory and memory backends; a conformance suite that rejects
  two broken backends). `lung-core` polls it at every boundary through `intake`, records the item's id in the same journal record as
  its event (`Entry.ev e src`), and acknowledges only after that record is durable, so a crash between the two cannot deliver a steer
  twice (`scripts/test_core_steer.sh`, with the mutation that drops the journal's ids shown to fail it).
- **The host loop as a pure step** (`Host.lean`): `hostStep` is what the interpreter's loop used to hold in code: the inbox's accepted
  events go ahead of the queue, the first event runs through the journaled machine, and the result is a list of actions
  (`record`, `ack`, `callLlm`, `runTools`, `report`). Proved: the first action is the record of the input
  (`hostStep_record_first`), exactly one record per step, the inbox item is acknowledged immediately after the record that holds its
  id and no other item ever is (`hostStep_ack`), a steer goes ahead of what is queued (`hostStep_fresh_first`), nothing in the queue is
  lost or repeated (`hostStep_queue`), and the log the loop writes replays to the state the loop holds (`hostStep_consistent`). The
  interpreter's `drive` now only performs the list in order; that is its whole remaining promise on ordering.
- **The finish gate** (`Verifier.lean`; the old driver's verifier gate and the steward/chief nudges, about 100 lines of policy in
  `Main.lean`, now a law of the machine). A reply that would end the run is held and the verifier asked (`gate`) while the profile
  allows it (`Profile.gateRounds`); a pass is exactly the ungated step (`gate_pass_is_ungated`); a refusal delivers the feedback as a
  steer, continues the loop and counts (`gate_refusal_buffers`, `gate_refusal_counts`); the verifier refuses at most `gateRounds`
  times in any execution and then asks nobody (`turn_rounds_reach`, `gate_stops`); a crash while it is being asked recovers as
  interrupted without asking again (`settle_quiet` over the gate case). The checks themselves (a verify command in the jail, a
  required pattern, a workspace-changed check; later: any open work among a steward's tasks) are a handler. `Turn.Inv` gained
  "a held turn is waiting for an answer or the verdict". Found by writing the test: the guest prints a bare `[exit 0]` for a command
  that succeeded silently, which the old driver's check read as a failure (a reading artefact, check-failure-modes case 4).
- **Roles are profiles in `lung-core`** (migration step 6): tools are ports (`Lung.Ports.ToolPort`: name, schema, a cheap argument
  check, a runner); a role is a list of ports, a system text and a gate, chosen by `LUNG_ROLE`: a solo coder (`python`), a steward (the
  fleet verbs), a chief (the ledger and steward verbs). The machine is the same for all three. Members' reports reach a steward or
  chief through its inbox (`Env.pump` moves completion messages into the one door), and the finish gate (`Verifier.Members`) waits
  for running members and refuses a finish past open work, which replaces the old `awaitAll` and nudges. Acceptance: the old chief
  suite (`scripts/test_chief.sh`: take, steward, validator, close; a hold waits for its key; a vague ask is refused; a dead steward
  restarts; an unlanded ask is not retired) passes unchanged on `lung-core` (`scripts/test_core_chief.sh`), and a new steward test
  (`scripts/test_core_steward.sh`) covers delegate, the crew's report, validate_task and a landing refused without authority.
  The cost, measured: `Fleet`, `Chief` and `Ledger` (the existing state machines, unverified handlers with no conformance suite) are
  now in `lung-core`'s closure, so its unverified mass rose from 48.8k to 106.4k expression nodes (`lung-agent`: about 232k). They are
  the next thing to re-express as spec (queues and ledgers as journal projections).
- **The old driver is retired** (2026-11-02). `lung-agent` is now the interpreter over the proved machine (`Lung.CoreMain`; it was
  `lung-core`); the 575-line `Main.lean` driver is gone. Parity was reached by porting, not by dropping: the old per-feature tests
  now run on the new binary (overflow recovery through real tool results, streaming and the cut-off reply (now a steer ahead of the
  reply), per-role models and drift, instructions and skills in the system text, the jail environment, the signed journal head
  (`Lung.Jnl` signs after every append and verifies on open, fail closed), steering and `steer_task`, the depth guard, the call
  breaker), plus the chief, steward, gate, steering, recovery and tool-turn tests written for the machine. Dropped on purpose: the
  `TOOL read_file`/`start`/`stop` text protocol and the fenced-block channel (native tool calls replaced them), the cancel
  demonstrations (`LUNG_CANCEL`, `LUNG_STEER`, `LUNG_FOLLOWUP`: tests of the old harness, now covered by inbox steering and
  `LUNG_CRASH_AFTER`), `--replay`, and the real HTTP abort path (the machine has cancel; the handler does not yet abort a call in
  flight). `lung-sim` keeps the scale and fleet simulations of the verified actor runtime (`--swarm`, `--watchdog`, `--ingress`,
  `--speculate`, `--fleet`), which exercise the spec's runtime refinement and are not the agent. The closure gate now measures one
  binary: 182 spec, 68 handler, 346 unverified definitions (mass: 23.0k spec, 23.3k handler, 133.2k unverified).
- **The steward's decisions are spec** (`Steward.lean`; `Fleet.lean` shrinks to I/O). Each verb is a pure `Steward.verb` returning the
  new state, a symbolic reply and the acts to perform; a member's result is `Steward.memberDone`. Every stage change goes through the
  proved ladder. Proved of the code that runs: the cap holds (`verb_cap`), a task is assigned only with a complete brief
  (`delegate_needs_complete_brief`), a validator is never the author (`validator_not_author`), landing is started only for a done task
  and only with the principal's authority (`land_needs_authority`), no verb marks a task done or retired (`verb_never_done`), a task is
  done only on a validator's pass (`memberDone_done`) and retired only by a landing that merged (`memberDone_retired`). The handler
  parses arguments, performs the acts and writes the words. Next: the same for the chief's verbs, then the task and item tables as
  projections of the journal (the files go).
- **The chief's decisions are spec too** (`Chief.lean`). `LungSpec.Chief.verb` decides take, start_steward, steer, verify, ask_principal
  and close; `memberDone` and `resolve` are what a finished member and the principal's answer change. Proved of the code that runs: the
  record has a cap (`verb_cap`), an ask is taken only with an Intent and a Done when (`take_needs_complete_ask`), an ask is closed only
  with proof its work landed (`close_needs_landed`: the git check is the handler's input, the decision is the spec's), a decision's
  key is the counter (`hold_key_fresh`) and is never reused, even after its hold is resolved (`hold_key_never_reused`), a dead steward is restarted only while it has restarts left (`restart_guard`), the validator is not
  the steward, and an ask is done only on a validator's pass (`memberDone_done`). The whole chief suite passes unchanged on the new
  path. Not yet proved for the chief: that no verb ever marks an ask retired or done (the steward has the general form).
- **More of the system theorem** (`Laws.lean`): a model call needs budget (`turnCore_calls_need_budget`: emitted only when the agent can pay, except the
  retry of the call in flight; the first statement of this clause was false for retries and was corrected), so the spend cap is a hard stop
  and says why (`proceed_exhausted`); the channel rule over the closed alphabets (`turnStep_sends`: the machine addresses only its commissioner
  or the sender of an input it refused); every effect is permitted by the profile (`turnCore_effects_permitted`, also for the journaled machine).
- **Every commission ends** (`Liveness.lean`; system theorem clause 5, proved). Under the handlers' promise (every effect answered: a reply or typed failure
  for a model call, a result per tool call, a verdict for a finish) and with no new input from outside, there is no infinite run: a lexicographic
  measure (what is left to spend; where the turn is; what is outstanding) is strictly lowered by every enabled answer (`mu_decreases`), through
  compaction, retries, tool batches, the finish gate and recovery, so `commission_ends : WellFounded (AnswerStep p)`. And a running agent always has an
  answer the handler can give (`answer_exists`): the machine is never waiting on nothing. What is still assumed is exactly the handlers' promise
  (answers are produced) and fairness of the scheduler.
- **One live writer per journal** (`Fence.lean`, `Lung.Jnl`): the file backend takes an exclusive `flock` on `<journal>.lock` for as long as the journal
  is open (a dead process releases it); a second process is refused and, because the journal is reset only after the place is taken, never
  touches a live one (before this, starting a second run on the same journal path truncated it). The journal suite checks that a second
  writer is refused and rejects an unfenced backend; `test_core_recover.sh` checks it end to end. Found while testing: a second process on a
  busy mock provider only reached the journal after the first had finished, which hid the refusal until the test skipped limits discovery.
- **The shape of the fleet** (`Fleetwork.lean`): the ladder moves only along declared edges (`step_allowed`: a skipped transition is not a transition); who
  commissions whom is a table and no chain of commissions is longer than the tree of depth three (`depth_three`, `commissioned_by`), so a crew member can
  never start crew; `list` and `read` change nothing for the steward and the chief.
- **The queues are journals** (`Roles.openQueue`): a steward's task table and a chief's record of asks are no longer `tasks.jsonl` / `items.jsonl`; each is the records
  of a `queue.journal` in the member's state directory (the same chained, signed, fenced journal as a run's: one live writer, tamper-evident, kept
  across runs), and the table is the fold of those records (the last one for an id wins). Redaction applies at the door. A run's own journal is
  unchanged. Not yet: the fold as a proved function, and the member logs (`steward-N.log`) as journal records.
- **The host layer, first pieces** (`Instances.lean`, `InboxIntake.ItemKind`): an instance index (`$LUNG_HOME/instances`) with liveness read from the journal's lock (a stopped
  or crashed instance stays listed); `lung-agent ls`, `stop` and `watch`; a stop request is an inbox item the machine takes as a cancel (`stop_item_is_cancel`),
  journaled with its id and reason; every agent has an inbox; a fresh steward or chief is told of tasks and asks left in flight by a process that stopped
  (reconcile). Not yet: stop authority, the instance index as input to reconcile, away state, an event stream.
- **The journal codec is spec** (`Codec.lean`): the JSON for the machine's events and for the journal's records moved out of the driver, with
  `sevent_roundtrip` and `entry_roundtrip` (reading what was written gives back the event or record, for every one), so `recover_eq`'s premise that the
  journal returns what it was given is a theorem, not a conformance test; the wire format is unchanged. Handler mass fell by 7.5k and spec mass rose by 7.5k, *with*
  theorems over it (that is the difference from relabeling). Bytes to JSON and back is Lean's library (toolchain). `system.replay-reproduces-state` is proved.
  The provider-facing codec (`Native`) is not a round trip: it parses untrusted replies and builds each provider's schema, so it stays a handler.
- **Away state** (`Away.lean`): a record in the chief's queue journal (`lung-agent away on|off` from the principal's channel, recorded by the chief when it sees the change);
  while away, the chief's ledger notes are filtered by `surfaced` (decision, review, failure, credential always; progress not). **Unknown record kinds are refused**
  (`entry_unknown_kind_refused`): a journal from a newer version is not misread.
