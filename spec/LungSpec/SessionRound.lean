import LungSpec.Session
import LungSpec.Host
import LungSpec.OutcomeEnd
import LungSpec.CliPlan
/-! # The session driver: a round's end, a wake, and the continuation (decision 0030, item 1)

A task is **one session** of the agent's context, hibernated and resumed (0030): the process ends after each round and is respawned
CONTINUING its session, whose hibernation image is the journal (`Session.wake`). This module is what the driver needs for that, and the
two ends it must not confuse:

* **The mode** (`on`, `enabled`): `--session`, solo agents only, and never a reviewer (`on_reviewer`), off by default. With it off
  the function the machine reads answers what it answered before, byte for byte (`endReportR_off`); a journal that is not
  at a round end has nothing to continue and is refused (`contVerdict_off` takes the switch as a parameter for exactly that reason: a log at a
  round end is continued only under the switch that wrote the round end).
* **A round end is not the run's end** (`endReportR`, `round_end_not_run_end`, `endReportR_round_entry`): under the switch the `report`
  action writes a record of `Session.roundKind` carrying the outcome's payload, and never the run's record: the run's end (`Session.runEnded`)
  is what it was, the journal's phase is `roundEnded`, and the run is closed only by the harness (`closeVerdict`, the `close` command).
* **A wake reopens the round** (`resume`, `resume_idle`, `resume_unchanged`, `resume_inv`): a round end leaves the agent `done` and the
  machine absorbs every later event (`terminal_absorbing`), so the continuation puts the replayed agent back to `idle` with the context, the
  budget, the epoch and the commissioner the journal gave back. A turn that is not at a round end (something was in flight) is returned
  untouched (`resume_unchanged`). Recovery replays previous wakes but never adds a new one.
* **The message is one follow-up event, accepted exactly once** (`continueItem`, `continueQueue`, `continueQueue_fresh`,
  `continueQueue_recorded`, `continueQueue_input`): it is an inbox item of the owner channel with an id derived from the journal's record
  count and the message's hash, so the intake rule (`InboxIntake.intake`) admits it once and records its id in the same journal record as
  the event (`HostAct.record e (some id)`); an id the journal already holds is not delivered again.
* **The next request extends the history** (`continue_extends`): the message is appended to the context the wake replayed (then fitted),
  so the request's context carries the whole previous context as a prefix, or carries a higher epoch (the explicit, counted break of an
  elision: `Agent.fit_ctx'`).

**The limitation this item accepts** (0030, "Open"; stated here as well as there): the *profile* is NOT recorded in the journal. `wake`
replays the log under the profile the continuation was spawned with, and the driver re-reads the system text, the tool list and the
limits from the environment and the disk (`CoreMain.recover` does the same). That is correct only while the continuation runs on the SAME
host, in the SAME work tree, with the same settings: a repair round. Recording the primary prompt in the journal is a later item.

What is **not** proved here: that a request after a wake extends the previous one **byte for byte** at the wire. The context half is
`continue_extends`; the rendering half is `Stored.render_prefix_stable` (the step from one request to the next is an assistant block), and
the system text and the stored texts must be the same, which is exactly the limitation above. `scripts/test_session.sh` checks the bytes at
the mock provider's boundary (the first request's messages are a prefix of the second's). Nor that the handler performs these decisions
(`CoreMain.closeJournal` appends `closeRecord` and prints `closeOut`; `CoreMain.continueSession` refuses with `contRefusal`, resumes with
`resume`, delivers `continueQueue` and records the round end with `endReportR`). Nor that `Lung.Interp.Env.session` is set from `on` in
`Lung.Roles.buildEnv` (the handler's wiring), nor that `jr.count` and `hash message` are the values `continueId` is meant to receive. -/
namespace LungSpec.SessionRound
open Lean LungSpec LungSpec.System

/-! ## The switch -/

/-- The session mode: `--session`, solo agents only (the same shape as the outcome contract, `Outcome.enabled`). -/
def enabled (flag : Bool) (solo : Bool) : Bool := flag && solo

theorem enabled_off (solo : Bool) : enabled false solo = false := rfl

theorem enabled_iff (flag solo : Bool) : enabled flag solo = true ↔ flag = true ∧ solo = true := by
  simp [enabled]

/-- **A run whose `solo` is false is never a session**, whatever the flag says. Which runs are `solo` is the handler's choice, not this
module's (`Lung.Roles.buildEnv` passes `setup.members.isNone && setup.sandbox.isSome`: a solo coder's kit alone). -/
theorem enabled_solo (flag : Bool) : enabled flag false = false := by simp [enabled]

/-- **The session mode as a run reads it**: `--session` for a solo agent that is not a reviewer. A reviewer's run ends with its typed report
(`ReviewTool.outcomesOn`), so it is never a session (`on_reviewer`; the reviewer's own rounds are a later item, 0030). -/
def on (flag reviewer solo : Bool) : Bool := enabled flag (solo && !reviewer)

theorem on_off (solo : Bool) : on false false solo = false := rfl

/-- **A reviewer is never a session**, whatever the flag says. -/
theorem on_reviewer (flag solo : Bool) : on flag true solo = false := by simp [on, enabled]

/-- **A run that is not a solo agent is never a session.** -/
theorem on_not_solo (flag reviewer : Bool) : on flag reviewer false = false := by simp [on, enabled]

/-- **A solo coder that is not a reviewer is a session exactly when `--session` is passed.** -/
theorem on_solo_iff (flag : Bool) : on flag false true = true ↔ flag = true := by simp [on, enabled]



/-! ## The round's end, in the `report` action -/

/-- **The `report` action's end, with the session switch**: under it, the round's end is a record of `Session.roundKind` carrying the
outcome's payload (once per process: `Outcome.finalize`'s `cur`); without it, exactly `System.endReport` (the run's end). -/
def endReportR (round on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    Option (Option Entry × String) :=
  if round then
    (Outcome.finalize cur (Outcome.ofReport store final p)).map fun r =>
      (some (Session.roundRecord (Outcome.ofReport store final p)), r.2)
  else System.endReport on store final p cur

/-- **Off, the end is exactly what it was** (`System.endReport`, the run's end or the reply's words). -/
theorem endReportR_off (on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    endReportR false on store final p cur = System.endReport on store final p cur := by
  simp [endReportR]

/-- **Under the switch a round's end is the round's record and the outcome's words**: `Session.roundRecord` (whose kind is not the run's,
`Session.roundKind_ne_outcome`) and `Outcome.render`; a second end in the same process writes nothing (`endReportR_round_once`). -/
theorem endReportR_round (on : Bool) (store : Array String) (final : Bool) (p : Payload) :
    endReportR true on store final p none =
      some (some (Session.roundRecord (Outcome.ofReport store final p)), Outcome.render (Outcome.ofReport store final p)) := by
  simp [endReportR, Outcome.finalize]

/-- **A process reports its round once**: a second end in the same process writes nothing, as the run's end did. -/
theorem endReportR_round_once (on : Bool) (store : Array String) (final : Bool) (p : Payload) (r : String) :
    endReportR true on store final p (some r) = none := by
  simp [endReportR, Outcome.finalize]

/-- **What the switch writes is a round end's record** (`Session.roundRecord`), whatever the reply said: never the run's, whose kind is
`"outcome"` (`Session.roundKind_ne_outcome`), so `outcomeOf` never reads it (`Session.round_end_ignored`). -/
theorem endReportR_round_entry (on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String)
    (e : Option Entry × String) (he : e ∈ endReportR true on store final p cur) :
    e.1 = some (Session.roundRecord (Outcome.ofReport store final p)) := by
  cases cur with
  | none =>
    simp only [endReportR, reduceIte, Outcome.finalize, Option.map_some, Option.mem_def, Option.some.injEq] at he
    rw [← he]
  | some r => simp [endReportR, Outcome.finalize] at he

/-- **A round end leaves the run open.** The record the session switch writes is not the run's end (`Session.mark_roundRecord`): the
run's end is what it was, and the journal's phase is `roundEnded`. What follows from that phase is the handlers' business and is NOT stated
here: that `--recover` does not refuse such a journal is the handler's (`CoreMain.recover`, checked in `scripts/test_session.sh` A2), and that
`close` closes it is `closeVerdict_closed`. -/
theorem round_end_not_run_end (log : List Entry) (o : VbmWork.Outcome) (hr : Session.runEnded log = false) :
    Session.runEnded (log ++ [Session.roundRecord o]) = false ∧ Session.phase (log ++ [Session.roundRecord o]) = Session.Phase.roundEnded :=
  ⟨by rw [Session.runEnded_round]; exact hr, Session.phase_round log o hr⟩

/-! ## A plain reply ends the round (`lung-agent chat`): a conversation's turn IS its reply

Under the session switch a round ends with a typed report (`finish`). In a conversation (`lung-agent chat`) the model answers in plain text and may forget `finish`:
the harness then gave ONE reminder per run (`Outcome.remindersOf`) and recorded `blocked(noFinish)` at the second, a run end a `--continue` refuses, so a
chat died though every answer was right. The mode below is data, never a code path of a role (decision 0028): off by default, solo agents under the
session switch only (`lung-agent chat` implies session mode for a solo non-reviewer agent). With it on, a reply that made NO tool call ends the round exactly as `finish` with outcome `done` and no evidence does (the same
record, `Session.roundRecord (.done [])`, and the same words, `Outcome.render`), and no reminder is sent for it (`reminderOn`). A reply WITH tool calls, the
final call (an allowance spent is `budget`, not an answer), and a provider failure are not touched (`endReportE_other`). The decision reads typed data
only: the stored envelope of the reply (`Stored.decodeAssistant`, a format with a grammar) says whether it made calls; no word of the reply is read. -/

/-- **The reply-ends-round mode**: `lung-agent chat`, meaningful only with the session switch on and a solo agent (the shape of `enabled`). -/
def replyEnds (chatFlag session solo : Bool) : Bool := chatFlag && session && solo

/-- The mode as a run reads it: the session switch is on only for a solo kit that is not a reviewer (`on`), so it is the `solo` fact as well. -/
def replyEndsS (chatFlag session : Bool) : Bool := replyEnds chatFlag session session

theorem replyEnds_off (session solo : Bool) : replyEnds false session solo = false := rfl

/-- **Not a solo agent: never.** -/
theorem replyEnds_not_solo (chatFlag session : Bool) : replyEnds chatFlag session false = false := by simp [replyEnds]

/-- **No session switch: never.** The chat flag alone does nothing without session mode. -/
theorem replyEnds_no_session (chatFlag solo : Bool) : replyEnds chatFlag false solo = false := by simp [replyEnds]

theorem replyEnds_iff (chatFlag session solo : Bool) :
    replyEnds chatFlag session solo = true ↔ chatFlag = true ∧ session = true ∧ solo = true := by
  simp [replyEnds, Bool.and_assoc]

/-- **A reply that made no tool call**, from the typed payload and the stored text it names: not the final call, not a failure, and the stored text is not an
envelope that carries calls (`Stored.storedText`: a reply with calls is stored as the envelope, a plain one as its text). -/
def plainReply (store : Array String) (final : Bool) : Payload → Bool
  | .failure _ => false
  | .ref h _ =>
    !final && (match Stored.decodeAssistant (store.getD h "") with | none => true | some d => d.2.isEmpty)

/-- **The round's end under the switch**: a plain reply ends the round as `finish done` (no evidence) does; every other end is `endReportR`'s, as it was. -/
def endReportE (rep round on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    Option (Option Entry × String) :=
  if rep && round && plainReply store final p then
    (Outcome.finalize cur (VbmWork.Outcome.done [])).map fun r => (some (Session.roundRecord (VbmWork.Outcome.done [])), r.2)
  else endReportR round on store final p cur

/-- **The end, from the variable itself**: what the interpreter calls (the variable as the environment gave it, and the session switch: the run is a solo session
exactly when `session` is true, `on`). -/
def endReportV (rep : Bool) (session on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    Option (Option Entry × String) :=
  endReportE rep session on store final p cur

/-- **Variable unset: the end is `endReportR`'s, byte for byte.** -/
theorem endReportV_off (session on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    endReportV false session on store final p cur = endReportR session on store final p cur := by
  simp [endReportV, endReportE]

/-- **Off, the end is byte for byte what it was** (`endReportR`, whatever it was). -/
theorem endReportE_off (round on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    endReportE false round on store final p cur = endReportR round on store final p cur := by
  simp [endReportE]

/-- **Without the session switch the reply switch does nothing** (a run's end is the run's, as it was). -/
theorem endReportE_no_round (rep on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String) :
    endReportE rep false on store final p cur = endReportR false on store final p cur := by
  simp [endReportE]

/-- **A plain reply is `finish done`'s round end**: the record and the words are the ones `endReportR` writes for a reply whose `finish` read as `done` with no
evidence (`hfin`: the reply `p'` carries such a `finish`; `endReportR_round` then gives its record). -/
theorem endReportE_plain (on : Bool) (store : Array String) (final : Bool) (p : Payload) (hp : plainReply store final p = true)
    (store' : Array String) (final' : Bool) (p' : Payload) (hfin : Outcome.ofReport store' final' p' = VbmWork.Outcome.done []) :
    endReportE true true on store final p none = endReportR true on store' final' p' none := by
  rw [endReportR_round, hfin]
  simp [endReportE, hp, Outcome.finalize]

/-- **A plain reply ends the round `done`, once**: the record is `Session.roundRecord (.done [])` and the words `[done]`; a second end in the same process
writes nothing. -/
theorem endReportE_plain_done (on : Bool) (store : Array String) (final : Bool) (p : Payload) (hp : plainReply store final p = true) :
    endReportE true true on store final p none =
      some (some (Session.roundRecord (VbmWork.Outcome.done [])), Outcome.render (VbmWork.Outcome.done [])) ∧
    ∀ r, endReportE true true on store final p (some r) = none := by
  refine ⟨?_, fun r => ?_⟩ <;> simp [endReportE, hp, Outcome.finalize]

/-- **A reply with tool calls (or the final call, or a failure) is untouched by the switch.** -/
theorem endReportE_other (round on : Bool) (store : Array String) (final : Bool) (p : Payload) (cur : Option String)
    (h : plainReply store final p = false) : endReportE true round on store final p cur = endReportR round on store final p cur := by
  simp [endReportE, h]

/-- A reply whose stored envelope carries a call is not plain (the reply with tool calls, by its own stored text). -/
theorem plainReply_calls (store : Array String) (h n : Nat) (t : String) (c : Stored.Call) (cs : Array Stored.Call)
    (hd : Stored.decodeAssistant (store.getD h "") = some (t, #[c] ++ cs)) : plainReply store false (.ref h n) = false := by
  show (!false && (match Stored.decodeAssistant (store.getD h "") with | none => true | some d => d.2.isEmpty)) = false
  rw [hd]
  simp

/-- **The final call is never an answer** (an allowance spent ends `budget`, as it did). -/
theorem plainReply_final (store : Array String) (p : Payload) : plainReply store true p = false := by
  cases p <;> simp [plainReply]

/-- **A provider failure is never an answer.** -/
theorem plainReply_failure (store : Array String) (final : Bool) (k : FailureKind) : plainReply store final (.failure k) = false := rfl

/-- **The reminder's contract switch, with the reply switch**: a plain reply is the round's end, so none is given for it (`reminderDecision_off`). -/
def reminderOn (outcomes rep : Bool) : Bool := outcomes && !rep

/-- **The reminder's contract switch, from the variable itself** (the interpreter's call). -/
def reminderV (outcomes rep : Bool) : Bool := reminderOn outcomes rep

/-- **The reminder decision of one reply, from the request, its calls and the variable**: `Outcome.reminderDecision` over the reply's facts (`own`: the request offered
the profile's tools; `noCall`; `truncated`; `final`; `ended`), under `reminderV`. This is what the interpreter asks. -/
def reminderStep (outcomes rep : Bool) (r : Outcome.Reminders) (req : LlmReq) (calls : List ToolCall)
    (truncated ended : Bool) : Option Outcome.Reminders :=
  Outcome.reminderDecision (reminderV outcomes rep) r
    { own := !Reply.toolsOffK outcomes req, noCall := Outcome.noCall calls, truncated, final := req.final, ended }

/-- **Variable unset: the decision is the contract's own** (`Outcome.reminderDecision`, byte for byte). -/
theorem reminderStep_off (outcomes : Bool) (r : Outcome.Reminders) (req : LlmReq) (calls : List ToolCall) (truncated ended : Bool) :
    reminderStep outcomes false r req calls truncated ended =
      Outcome.reminderDecision outcomes r
        { own := !Reply.toolsOffK outcomes req, noCall := Outcome.noCall calls, truncated, final := req.final, ended } := by
  simp [reminderStep, reminderV, reminderOn]

/-- **On, no reminder is given** (a plain reply is the round's end). -/
theorem reminderStep_on (outcomes : Bool) (r : Outcome.Reminders) (req : LlmReq) (calls : List ToolCall) (truncated ended : Bool) :
    reminderStep outcomes true r req calls truncated ended = none := by
  simp [reminderStep, reminderV, reminderOn, Outcome.reminderDecision_off]

/-- **Variable unset: the reminder rule reads what it read.** -/
theorem reminderV_off (outcomes : Bool) : reminderV outcomes false = outcomes := by
  simp [reminderV, reminderOn]

/-- **Off, the reminder rule reads what it read.** -/
theorem reminderOn_off (outcomes : Bool) : reminderOn outcomes false = outcomes := by simp [reminderOn]

/-- **On, no reminder is ever given**, whatever the reminder state and the reply's facts. -/
theorem reminderOn_none (outcomes : Bool) (r : Outcome.Reminders) (f : Outcome.EndFacts) :
    Outcome.reminderDecision (reminderOn outcomes true) r f = none := by
  simp [reminderOn, Outcome.reminderDecision_off]

/-! ## The wake: the turn a continuation starts from -/

/-- **The turn a woken session continues from.** A round end leaves the agent `done` (its `finish` ended the round) and the machine
absorbs every later event (`terminal_absorbing`): a continuation puts the replayed agent back to `idle`, with the context, the budget, the
epoch, the parent and the admission cap the journal gave back, and nothing held. A turn that is not at a round end is returned untouched. -/
def resume (t : Turn) : Turn :=
  if t.held = none ∧ t.agent.phase = .done then { t with agent := { t.agent with phase := .idle } } else t

/-- Reconstruct implicit wakes between recorded rounds. Leave the final wake to the caller. -/
def replaySession (p : Profile) (es : List SEvent) : Turn :=
  es.foldl (fun t e => (hostTurn p (resume t) e).1) { agent := agentInit p }

/-- Extending a session replay is exactly the live continuation step. -/
theorem replaySession_append_event (p : Profile) (es : List SEvent) (e : SEvent) :
    replaySession p (es ++ [e]) = (hostTurn p (resume (replaySession p es)) e).1 := by
  simp [replaySession]

/-- **The resumed turn keeps the session and is ready for the next round.** -/
theorem resume_idle {t : Turn} (hheld : t.held = none) (hph : t.agent.phase = .done) :
    (resume t).agent.phase = .idle ∧ (resume t).agent.ctx = t.agent.ctx ∧ (resume t).agent.budget = t.agent.budget ∧
      (resume t).agent.epoch = t.agent.epoch ∧ (resume t).agent.parent = t.agent.parent ∧
      (resume t).agent.admitCap = t.agent.admitCap ∧ (resume t).held = none := by
  have h : t.held = none ∧ t.agent.phase = .done := ⟨hheld, hph⟩
  simp [resume, h]

/-- **A turn that is not at a round end is not touched**: something was in flight, and settling it is the recovery's business. -/
theorem resume_unchanged {t : Turn} (h : ¬ (t.held = none ∧ t.agent.phase = .done)) : resume t = t := by
  simp [resume, h]

/-- **A wake does not break the agent's well-formedness**: `Agent.Wf` holds of the resumed agent. Where the turn is at a round end it is
resumed to `idle` with nothing in flight (`resume_idle`), so the in-flight clauses are vacuous there; a turn that is not at a round end is
returned as it was (`resume_unchanged`), and its well-formedness is the hypothesis. -/
theorem resume_agent_wf {t : Turn} (h : t.agent.Wf) : (resume t).agent.Wf := by
  by_cases hc : t.held = none ∧ t.agent.phase = .done
  · obtain ⟨h1, _, _, _, _, h6⟩ := h
    have h6' : ∀ b ∈ (resume t).agent.ctx ++ (resume t).agent.pending ++ (resume t).agent.later,
        Block.admitted (resume t).agent.admitCap b := by
      intro b hb
      have hb' : b ∈ t.agent.ctx ++ t.agent.pending ++ t.agent.later := by
        simpa [resume, hc, Agent.later, List.append_assoc] using hb
      simpa [resume, hc] using h6 b hb'
    exact ⟨by simp [resume, hc, h1], by simp [resume, hc], by simp [resume, hc], by simp [resume, hc],
      by simp [resume, hc], h6'⟩
  · rw [resume_unchanged hc]; exact h

/-- **The turn's invariant survives a wake**: `Turn.Inv` holds of the resumed turn, so the continued round starts from a state the machine's
theorems apply to (the spend cap, the held-reply clauses and the agent's well-formedness are all kept). -/
theorem resume_inv (p : Profile) {t : Turn} (h : Turn.Inv p t) : Turn.Inv p (resume t) := by
  by_cases hc : t.held = none ∧ t.agent.phase = .done
  · have hspent : (resume t).agent.spent = t.agent.spent := by simp [resume, hc, Agent.spent]
    have hheld : (resume t).held = none := by simp [resume, hc]
    refine ⟨⟨resume_agent_wf h.1.1, by rw [hspent]; exact h.1.2⟩, ?_, ?_, ?_⟩
    · intro hn
      obtain ⟨b1, b2⟩ := h.2.1 hc.1
      exact ⟨by simpa [resume, hc] using b1, by simpa [resume, hc] using b2⟩
    · intro hs
      rw [hheld] at hs
      exact absurd hs (by decide)
    · intro hs
      rw [hheld] at hs
      exact absurd hs (by decide)
  · rw [resume_unchanged hc]; exact h

/-! ## The continuation's message: one follow-up event, accepted exactly once -/

/-- The item a continuation message is: a steer from the commissioner (the owner channel), as a bare inbox file is
(`Rebuild.pollItem`). -/
def continueItem (id : String) : InboxItem := ⟨id, 1, .owner, .steer⟩

/-- **The id of a continuation message**: the journal's record count and the message's hash. A message delivered at a new point of the
journal is a new item; the same message at the same point is the same item, and the intake rule refuses an id the journal already holds
(`continueQueue_recorded`). -/
def continueId (records : Nat) (h : UInt64) : String := "continue-" ++ toString records ++ "-" ++ toString h

/-- **The queue of a continuation**: the intake decision (`InboxIntake.intake`) on the one item, each admitted item as the machine's input
event **paired with the id it admits**, which is the shape the host loop records as one entry (`HostAct.record e (some id)`): the event and its
id cannot be separated. Whether the intake rule admits the item at all is `continueQueue_fresh` / `continueQueue_recorded`. -/
def continueQueue (seen : List String) (cap : Nat) (id : String) (h n : Nat) : List (SEvent × Option String) :=
  (intake seen [continueItem id]).map fun it => (inboxEvent cap it h n, some it.id)

/-- The event an admitted continuation is: a delivery from the commissioner with the stored message. -/
theorem continueQueue_event (cap : Nat) (id : String) (h n : Nat) :
    inboxEvent cap (continueItem id) h n = .deliver .owner ⟨1, resultPayload cap h n⟩ := rfl

/-- **A message the journal does not hold is one input event**, with its id to be recorded with it: the queue is exactly that pair. -/
theorem continueQueue_fresh (seen : List String) (cap : Nat) (id : String) (h n : Nat) (hm : id ∉ seen) :
    continueQueue seen cap id h n = [(.deliver .owner ⟨1, resultPayload cap h n⟩, some id)] := by
  simp [continueQueue, continueItem, intake, hm, inboxEvent]

/-- **A message the journal already holds is not delivered again** (the intake rule, `InboxIntake.intake_fresh`): nothing is appended. -/
theorem continueQueue_recorded (seen : List String) (cap : Nat) (id : String) (h n : Nat) (hm : id ∈ seen) :
    continueQueue seen cap id h n = [] := by
  simp [continueQueue, continueItem, intake, hm]

/-- **What a continuation delivers is an input event** (`Session.inputEvent`, which is the first half of `Session.acceptable`); the second
half — that the log holds no run end — is the session's, not the queue's, and is `continue_accepts`. -/
theorem continueQueue_input (seen : List String) (cap : Nat) (id : String) (h n : Nat) (hm : id ∉ seen) :
    ∀ x ∈ continueQueue seen cap id h n, Session.inputEvent x.1 := by
  rw [continueQueue_fresh seen cap id h n hm]
  intro x hx
  rw [List.mem_singleton] at hx
  rw [hx]
  exact decide_eq_true_eq.mpr trivial

/-! ## The continuation extends the history -/

/-- An agent that may call (`canCall`) starts its next call over its fitted context: the request's context and epoch are the fit's. -/
theorem proceed_req (s : Agent) (hc : s.canCall = true) :
    s.proceed.1.req.context = s.fit.ctx ∧ s.proceed.1.req.epoch = s.fit.epoch := by
  unfold Agent.proceed
  rw [hc]
  exact ⟨rfl, rfl⟩

/-- **A commission's first request extends the context it was given** (`fit_ctx'`): the message is appended, then fitted, so the whole
previous context is a prefix of the new request's, or the epoch rose (an elision, the explicit and counted cache break). -/
theorem deliver_request_extends (t : Turn) (e : Envelope) (hph : t.agent.phase = .idle)
    (hs : e.payload.size ≤ t.agent.admitCap) (hc : t.agent.canCall = true) :
    t.agent.ctx <+: (agentStep (fun _ => false) t.agent (.deliver e)).1.req.context ∨
      t.agent.epoch < (agentStep (fun _ => false) t.agent (.deliver e)).1.req.epoch := by
  have hkey : (agentStep (fun _ => false) t.agent (.deliver e)).1 =
      ({ t.agent with parent := e.sender, ctx := t.agent.ctx ++ [Block.user e.sender e.payload] } : Agent).proceed.1 := by
    simp only [agentStep, hph, hs, ite_true, Agent.proceed]
  have hcan : ({ t.agent with parent := e.sender, ctx := t.agent.ctx ++ [Block.user e.sender e.payload] } : Agent).canCall = true := by
    simpa [Agent.canCall] using hc
  obtain ⟨h1, h2⟩ := proceed_req _ hcan
  rw [hkey, h1, h2]
  exact fit_ctx' _ t.agent.ctx t.agent.epoch (by simp) (by simp)

/-- **The continuation's first request carries the whole previous context as a prefix** (or a higher epoch: an elision, the explicit and
counted cache break, `fit_ctx'`). The message is appended to the context the wake replayed and the request is that context fitted: every block
of the previous context is still in it, in order, so the previous request's messages are a prefix of the new one once the reply step is added
(`Stored.render_prefix_stable`) — under the same profile and the same stored texts, which is exactly the limitation in this module's header. -/
theorem continue_extends (p : Profile) (t : Turn) (ch : Channel) (hch : ch ≠ .observer) (e : Envelope)
    (hph : t.agent.phase = .idle) (hs : e.payload.size ≤ t.agent.admitCap) (hc : t.agent.canCall = true) :
    t.agent.ctx <+: (turnStep p t (.deliver ch e)).1.agent.req.context ∨
      t.agent.epoch < (turnStep p t (.deliver ch e)).1.agent.req.epoch := by
  have hstep : (turnStep p t (.deliver ch e)).1.agent = (agentStep (fun _ => false) t.agent (.deliver e)).1 := by
    cases ch with
    | observer => exact absurd rfl hch
    | owner => rfl
    | peer => rfl
  rw [hstep]
  exact deliver_request_extends t e hph hs hc

/-! ## `close JOURNAL OUTCOME-JSON`: the harness's run end

The run's end is the harness's, never the agent's (`finish` ends a round). `close` appends the one run-end record (`Outcome.record`) to a
journal whose last mark is a round end, and refuses anything else. Each refusal is a typed `CloseVerdict`, so the handler prints the spec's
words and exits the spec's code; the only data read is the typed journal (`rebuild`) and the outcome JSON, decoded by `Outcome.decode`. -/

/-- What `close` may say: the record it appended, or why it appended none. -/
inductive CloseVerdict where
  | closed (o : VbmWork.Outcome)
  | noRoundEnd
  | badOutcome
  | alreadyEnded (o : VbmWork.Outcome)
  deriving DecidableEq

/-- **The decision `close` makes**, from the log's run end, the outcome JSON and the log's phase, in that order: a run that already ended is
refused (and named); an outcome JSON that does not decode (or is not well formed: `Outcome.decode` is the spec's reader) is refused; a log whose
phase is not a round end is refused; else it decides `closed o` (the record that appends is `closeRecord`, the words `closeOut`). -/
def closeVerdict (log : List Entry) (json : Option String) : CloseVerdict :=
  match Outcome.outcomeOf log with
  | some o => .alreadyEnded o
  | none =>
    match json.bind fun j => (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode with
    | none => .badOutcome
    | some o => if Session.phase log = Session.Phase.roundEnded then .closed o else .noRoundEnd

/-- **A journal that already holds the run's end is refused**, naming it: nothing is appended. -/
theorem closeVerdict_ended (log : List Entry) (o : VbmWork.Outcome) (json : Option String)
    (h : Outcome.outcomeOf log = some o) : closeVerdict log json = .alreadyEnded o := by
  simp [closeVerdict, h]

/-- **An outcome JSON that does not decode is refused** (and a well-formedness rule of `Outcome.decode` is the spec's, not a word list). -/
theorem closeVerdict_bad (log : List Entry) (json : Option String) (h : Outcome.outcomeOf log = none)
    (hj : json.bind (fun j => (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode) = none) : closeVerdict log json = .badOutcome := by
  simp [closeVerdict, h, hj]

/-- **A journal whose phase is not a round end is refused**: there is no round to close. -/
theorem closeVerdict_noRound (log : List Entry) (json : Option String) (o : VbmWork.Outcome)
    (h : Outcome.outcomeOf log = none) (hj : json.bind (fun j => (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode) = some o)
    (hp : Session.phase log ≠ Session.Phase.roundEnded) : closeVerdict log json = .noRoundEnd := by
  simp [closeVerdict, h, hj, hp]

/-- **A journal at a round end, with an outcome JSON that decodes, is closed with that outcome**: the decision is `closed o` (the record it
names is `Outcome.record o`, `closeRecord_eq`; that appending it ends the run is `close_closes`). -/
theorem closeVerdict_closed (log : List Entry) (json : Option String) (o : VbmWork.Outcome)
    (h : Outcome.outcomeOf log = none) (hj : json.bind (fun j => (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode) = some o)
    (hp : Session.phase log = Session.Phase.roundEnded) : closeVerdict log json = .closed o := by
  simp [closeVerdict, h, hj, hp]

/-- **Closing ends the run**: the run-end record appended to a log whose run has not ended makes the phase `runEnded`. That this is the
refusal of a delivery — and so of `--recover`'s and `--continue`'s resumption — is the spec's `Session.acceptable_iff` with
`Session.runEnded_not_acceptable`, and the handlers' beyond that (`contVerdict_ended` here, checked in `scripts/test_session.sh` D). The
`endReads` hypothesis is `Outcome.outcomeOf_record`'s own (the toolchain's JSON text functions), as in `Session`. -/
theorem close_closes (log : List Entry) (o : VbmWork.Outcome) (hok : o.ok = true) (hp : Session.endReads o)
    (hr : Session.runEnded log = false) :
    Session.phase (log ++ [Outcome.record o]) = Session.Phase.runEnded := by
  rw [Session.phase_snoc]
  cases hph : Session.phase log with
  | runEnded => rw [Session.phase_runEnded_iff] at hph; rw [hph] at hr; exact absurd hr (by decide)
  | running =>
    show Session.step Session.Phase.running (Entry.record "outcome" o.toJson.compress) = Session.Phase.runEnded
    have hm : Session.mark (Entry.record "outcome" o.toJson.compress) = true := Session.mark_outcome_record hok hp
    rw [Session.step_running_record, hm, ite_eq_left rfl]
  | roundEnded =>
    show Session.step Session.Phase.roundEnded (Entry.record "outcome" o.toJson.compress) = Session.Phase.runEnded
    have hm : Session.mark (Entry.record "outcome" o.toJson.compress) = true := Session.mark_outcome_record hok hp
    rw [Session.step_round_record, hm, ite_eq_left rfl]

/-- **The record `close` appends, as a plan**: the run-end record when the decision is `closed`, and `none` when it refused. A handler that
appends what this names writes nothing on a refusal and never has to look at the verdict. -/
def closeRecord (log : List Entry) (json : Option String) : Option Entry :=
  match closeVerdict log json with
  | .closed o => some (Outcome.record o)
  | _ => none

/-- **`close` writes something exactly when it decided `closed`.** -/
theorem closeRecord_isSome (log : List Entry) (json : Option String) :
    (closeRecord log json).isSome ↔ ∃ o, closeVerdict log json = .closed o := by
  unfold closeRecord
  cases hv : closeVerdict log json with
  | closed o' => simp
  | noRoundEnd => simp
  | badOutcome => simp
  | alreadyEnded o' => simp

/-- **What `close` writes is the run's end**: the record of the outcome the decision named. -/
theorem closeRecord_eq (log : List Entry) (json : Option String) (o : VbmWork.Outcome)
    (h : closeVerdict log json = .closed o) : closeRecord log json = some (Outcome.record o) := by
  unfold closeRecord
  rw [h]

/-- **Nothing is written unless the decision is `closed`.** -/
theorem closeRecord_none (log : List Entry) (json : Option String) (h : closeRecord log json = none) :
    ∃ v, closeVerdict log json = v ∧ ∀ o, v ≠ .closed o := by
  cases hv : closeVerdict log json with
  | closed o =>
    exfalso
    unfold closeRecord at h
    rw [hv] at h
    exact absurd h (by simp)
  | noRoundEnd => exact ⟨_, rfl, fun o h' => by cases h'⟩
  | badOutcome => exact ⟨_, rfl, fun o h' => by cases h'⟩
  | alreadyEnded o => exact ⟨_, rfl, fun o h' => by cases h'⟩

/-- The exit code of a `close` decision: 0 for `closed` (the one verdict `closeRecord` writes on, `closeRecord_isSome`), 1 for every
refusal (a refusal is not a success). -/
def closeExit : CloseVerdict → Nat
  | .closed _ => 0
  | .noRoundEnd | .badOutcome | .alreadyEnded _ => 1

theorem closeExit_closed (o : VbmWork.Outcome) : closeExit (.closed o) = 0 := rfl

theorem closeExit_refused (v : CloseVerdict) (h : ∀ o, v ≠ .closed o) : closeExit v = 1 := by
  cases v <;> first | rfl | exact absurd rfl (h _)

/-- **What `close` prints**, one line, naming the journal and the typed reason; the outcome's own words are the spec's `Outcome.render`. -/
def closeSay (path : String) : CloseVerdict → String
  | .closed o => s!"[close] {path} ended the run: " ++ Outcome.render o
  | .noRoundEnd => s!"[close] {path} is not at a round end: no round to close (nothing was written)"
  | .badOutcome => s!"[close] the outcome JSON does not decode as an outcome (nothing was written)"
  | .alreadyEnded o => s!"[close] the run in {path} already ended: " ++ Outcome.render o ++ " It is not closed again."

theorem closeSay_closed (path : String) (o : VbmWork.Outcome) :
    ∃ a b, closeSay path (.closed o) = a ++ Outcome.render o ++ b :=
  ⟨s!"[close] {path} ended the run: ", "", by simp [closeSay]⟩

theorem closeSay_ended (path : String) (o : VbmWork.Outcome) :
    ∃ a b, closeSay path (.alreadyEnded o) = a ++ Outcome.render o ++ b :=
  ⟨s!"[close] the run in {path} already ended: ", " It is not closed again.", by simp [closeSay]⟩

/-- **What `close` prints and exits with**, as a plan: the words of the decision and its exit code, in one value. -/
def closeOut (path : String) (log : List Entry) (json : Option String) : CliPlan.Output :=
  match closeVerdict log json with
  | .closed o => { out := [closeSay path (.closed o)] }
  | v => { err := [closeSay path v], exit := closeExit v }

/-- **`close`'s exit code is the verdict's** (`closeExit`): with `closeOut_exit_closed` and `closeOut_exit_refused` it is 0 exactly when the
decision was `closed`, so a caller that reads only the exit code learns whether the run's end was written. -/
theorem closeOut_exit (path : String) (log : List Entry) (json : Option String) :
    (closeOut path log json).exit = closeExit (closeVerdict log json) := by
  unfold closeOut
  cases closeVerdict log json <;> rfl

theorem closeOut_exit_closed (path : String) (log : List Entry) (json : Option String) (o : VbmWork.Outcome)
    (h : closeVerdict log json = .closed o) : (closeOut path log json).exit = 0 := by
  rw [closeOut_exit, h]; rfl

theorem closeOut_exit_refused (path : String) (log : List Entry) (json : Option String) (v : CloseVerdict)
    (h : closeVerdict log json = v) (hn : ∀ o, v ≠ .closed o) : (closeOut path log json).exit = 1 := by
  rw [closeOut_exit, h]; exact closeExit_refused v hn

/-- **The words of a continuation refused because the run has ended**, naming the outcome the journal holds (`Outcome.render`: the record's
own, never a sentence of ours) and saying that no model call was made. That such a journal accepts no delivery is
`Session.runEnded_not_acceptable`; the handler prints this line and returns `contExit` (`contSay`). -/
def refuseEnded (path : String) (o : VbmWork.Outcome) : String :=
  s!"[continue] the session in {path} has ended: " ++ Outcome.render o ++ " It is not continued; no model call was made."

theorem refuseEnded_mentions (path : String) (o : VbmWork.Outcome) :
    ∃ a b, refuseEnded path o = a ++ Outcome.render o ++ b :=
  ⟨s!"[continue] the session in {path} has ended: ", " It is not continued; no model call was made.", by simp [refuseEnded]⟩

/-! ## What `--continue` decides before it wakes anything -/

/-- What a continuation decides from the journal alone: the run has ended (refused, named); no round has run yet (nothing was ever delivered:
refused); a call is in flight (refused: settling it is `--recover`'s business, and a continuation of a half-settled round would continue a
context nothing finished); the switch is off (a round's end is only recorded under `LUNG_SESSION=1`, so there is nothing to continue); or the
session is woken. -/
inductive ContVerdict where
  | ended (o : VbmWork.Outcome)
  | notStarted
  | inFlight
  | offSwitch
  | go
  deriving DecidableEq

/-- **The decision `--continue` makes**, from the log's run end, its events and its phase (the typed journal, nothing else): a run that ended is
refused and named; a log with no event at all has no round to continue; a log at a round end is woken under the switch, and refused as `offSwitch`
without it; any other log has something in flight. -/
def contVerdict (session : Bool) (log : List Entry) : ContVerdict :=
  match Outcome.outcomeOf log with
  | some o => .ended o
  | none =>
    if Session.eventsOf log = [] then .notStarted
    else if Session.phase log = Session.Phase.roundEnded then (if session then .go else .offSwitch) else .inFlight

/-- **`--continue` refuses a run that has ended, and names it** (`Session.runEnded_not_acceptable`: a run end accepts no delivery). -/
theorem contVerdict_ended (session : Bool) (log : List Entry) (o : VbmWork.Outcome)
    (h : Outcome.outcomeOf log = some o) : contVerdict session log = .ended o := by
  simp [contVerdict, h]

/-- **`--continue` goes at a round end under the switch.** -/
theorem contVerdict_go (log : List Entry) (h : Outcome.outcomeOf log = none) (hev : Session.eventsOf log ≠ [])
    (hp : Session.phase log = Session.Phase.roundEnded) : contVerdict true log = .go := by
  simp [contVerdict, h, hev, hp]

/-- **Without the switch there is no round end to continue**: a log at a round end is refused as `offSwitch` (the record that would be there
is written only under the switch, `endReportR`). -/
theorem contVerdict_off (log : List Entry) (h : Outcome.outcomeOf log = none) (hev : Session.eventsOf log ≠ [])
    (hp : Session.phase log = Session.Phase.roundEnded) : contVerdict false log = .offSwitch := by
  simp [contVerdict, h, hev, hp]

/-- **A log that has seen an event and is neither ended nor at a round end has something in flight.** -/
theorem contVerdict_inFlight (session : Bool) (log : List Entry) (h : Outcome.outcomeOf log = none)
    (hev : Session.eventsOf log ≠ []) (hp : Session.phase log ≠ Session.Phase.roundEnded) :
    contVerdict session log = .inFlight := by
  simp [contVerdict, h, hev, hp]

/-- **A journal with no event at all has no round to continue** (an empty journal, or one a process opened and died in before its first
delivery): refused, and no model is called. -/
theorem contVerdict_notStarted (session : Bool) (log : List Entry) (h : Outcome.outcomeOf log = none)
    (hev : Session.eventsOf log = []) : contVerdict session log = .notStarted := by
  simp [contVerdict, h, hev]

/-- The exit code of a continuation decision: 0 for `go` (the round runs), 1 for every refusal. -/
def contExit : ContVerdict → Nat
  | .go => 0
  | .ended _ | .notStarted | .inFlight | .offSwitch => 1

theorem contExit_go : contExit .go = 0 := rfl

theorem contExit_refused (v : ContVerdict) (h : v ≠ .go) : contExit v = 1 := by
  cases v <;> first | rfl | exact absurd rfl h

/-- **What `--continue` prints when it refuses**, one line, from the typed journal. -/
def contSay (path : String) : ContVerdict → String
  | .go => ""
  | .ended o => refuseEnded path o
  | .notStarted => s!"[continue] {path} holds no round yet (no input event has been delivered): there is nothing to continue. Start it with a prompt. No model call was made."
  | .inFlight => s!"[continue] the session in {path} has a call in flight: settle it with `lung-agent --recover {path}` first. It is not continued; no model call was made."
  | .offSwitch => s!"[continue] {path} is at a round end, and a round end is only continued under --session: pass --session, on the same host and in the same work tree. It is not continued; no model call was made."

theorem contSay_ended (path : String) (o : VbmWork.Outcome) : contSay path (.ended o) = refuseEnded path o := rfl

/-- **The refusal `--continue` prints, as a plan**: `some` (the words and the exit code) when the continuation is refused, `none` when it goes.
A handler that prints this and returns its code refuses exactly the refusals, and never has to look at the verdict. -/
def contRefusal (path : String) (session : Bool) (log : List Entry) : Option CliPlan.Output :=
  match contVerdict session log with
  | .go => none
  | v => some { err := [contSay path v], exit := contExit v }

/-- **A continuation is refused exactly when the decision is not `go`** (so the handler's `if let some refusal := ...` fires precisely there). -/
theorem contRefusal_go (path : String) (session : Bool) (log : List Entry) :
    contRefusal path session log = none ↔ contVerdict session log = .go := by
  unfold contRefusal
  cases contVerdict session log <;> simp

/-- **A refused continuation names the reason and exits 1.** -/
theorem contRefusal_refused (path : String) (session : Bool) (log : List Entry) (v : ContVerdict)
    (h : contVerdict session log = v) (hn : v ≠ .go) :
    contRefusal path session log = some { err := [contSay path v], exit := 1 } := by
  unfold contRefusal
  rw [h]
  simp [contExit_refused v hn]

/-- What a round's end says under the switch: the round's words, then that the run is the harness's to close (the sentence names the `close`
line to run, so a caller is never left thinking the task ended). -/
def roundEndSay (path text : String) : String :=
  "[session] round ended: " ++ text ++ " The run is not ended: the harness ends it with `lung-agent close " ++ path ++ " OUTCOME-JSON`."

theorem roundEndSay_mentions (path text : String) : ∃ a b, roundEndSay path text = a ++ text ++ b :=
  ⟨"[session] round ended: ", " The run is not ended: the harness ends it with `lung-agent close " ++ path ++ " OUTCOME-JSON`.", by
    simp [roundEndSay, String.append_assoc]⟩


/-- **A session at that log whose run has not ended accepts the continuation's input event** (`Session.acceptable`: an input event and no run
end), for an id the journal does not hold, so a round end is continued and only the run's end is refused (`Session.runEnded_not_acceptable`).
The session's profile is `Session.witnessProfile`: `acceptable` reads the log and the event, never the profile. -/
theorem continue_accepts (log : List Entry) (cap : Nat) (id : String) (h n : Nat) (seen : List String) (hm : id ∉ seen)
    (hr : Session.runEnded log = false) :
    Session.acceptable ⟨Session.witnessProfile, log⟩ (.deliver .owner ⟨1, resultPayload cap h n⟩) := by
  refine ⟨?_, hr⟩
  have hq := continueQueue_input seen cap id h n hm (.deliver .owner ⟨1, resultPayload cap h n⟩, some id) ?_
  · exact hq
  · rw [continueQueue_fresh seen cap id h n hm]
    simp

/-! ## `round-end JOURNAL`: the payload of the last round end (the pool's reader under the session switch)

A journal of a session holds one round end per round and one run end at the task's end. `outcome JOURNAL` reads the run end
(`Outcome.outcomeOf`), so a harness that must decide the item from its LAST ROUND asks for the round end's payload: that is this
reader, `roundOutcomeOf`, and `CliPlan.roundSay` words the one JSON line it prints (`{"outcome":"none"}` when the journal holds no
round end, the same defined state `noOutcomeLine` names). The record's payload is the outcome the round ended with, written by
`endReportR` (`Session.roundRecord`), so the tag and the kind are read by `Outcome.decode`, exactly as `outcome` reads them. -/

/-- **The outcome the LAST round end of a log carries**: a fold over the log that keeps the payload of the last record of
`Session.roundKind` that decodes (`Outcome.decode`). A run end is not a round end (`Session.roundKind_ne_outcome`), so the run's
own end never answers here. This is what `lung-agent round-end JOURNAL` prints (`CliPlan.roundSay`), read by a harness that must
decide an item from its LAST ROUND (decision 0030; `pool/claim`'s `sessions` key). -/
def roundOutcomeOf (es : List Entry) : Option VbmWork.Outcome :=
  es.foldl (fun acc e =>
    match e with
    | .record k j =>
      if k = Session.roundKind then
        (match (LeanJson.Compat.Json.parse j).toOption.bind LungSpec.Outcome.decode with | some o => some o | none => acc)
      else acc
    | _ => acc) none

theorem roundOutcomeOf_nil : roundOutcomeOf [] = none := rfl

theorem roundOutcomeOf_append (es ys : List Entry) :
    roundOutcomeOf (es ++ ys) =
      ys.foldl (fun acc e =>
        match e with
        | .record k j =>
          if k = Session.roundKind then
            (match (LeanJson.Compat.Json.parse j).toOption.bind LungSpec.Outcome.decode with | some o => some o | none => acc)
          else acc
        | _ => acc) (roundOutcomeOf es) :=
  List.foldl_append

/-- **A record of another kind leaves the answer as it was**: only a round end's record is read. -/
theorem roundOutcomeOf_snoc_other (es : List Entry) (k : String) (j : String) (hk : k ≠ Session.roundKind) :
    roundOutcomeOf (es ++ [Entry.record k j]) = roundOutcomeOf es := by
  rw [roundOutcomeOf_append]
  simp [roundOutcomeOf, hk]

/-- **The last round end's record answers**, its payload read by the spec's own decoder. -/
theorem roundOutcomeOf_snoc_round (es : List Entry) (j : String) (o : VbmWork.Outcome)
    (h : (LeanJson.Compat.Json.parse j).toOption.bind LungSpec.Outcome.decode = some o) :
    roundOutcomeOf (es ++ [Entry.record Session.roundKind j]) = some o := by
  rw [roundOutcomeOf_append]
  simp [roundOutcomeOf, h]

/-- **The run's end is not a round end**: appending it leaves the answer as it was (so a task the harness closed still shows
the outcome of the round that finished it, `roundOutcomeOf_survives_close`). -/
theorem roundOutcomeOf_run_end (es : List Entry) (o : VbmWork.Outcome) :
    roundOutcomeOf (es ++ [LungSpec.Outcome.record o]) = roundOutcomeOf es :=
  roundOutcomeOf_snoc_other es "outcome" o.toJson.compress (fun h => Session.roundKind_ne_outcome h.symm)

/-- **A task's journal holds the round's outcome after the round, and still after the harness closed the run**. -/
theorem roundOutcomeOf_survives_close (es : List Entry) (j : String) (o : VbmWork.Outcome)
    (h : (LeanJson.Compat.Json.parse j).toOption.bind LungSpec.Outcome.decode = some o) (oc : VbmWork.Outcome) :
    roundOutcomeOf (es ++ [Entry.record Session.roundKind j, LungSpec.Outcome.record oc]) = some o := by
  have h1 : roundOutcomeOf (es ++ [Entry.record Session.roundKind j]) = some o := roundOutcomeOf_snoc_round es j o h
  have h2 : roundOutcomeOf ((es ++ [Entry.record Session.roundKind j]) ++ [LungSpec.Outcome.record oc]) = some o := by
    rw [roundOutcomeOf_run_end]
    exact h1
  simpa [List.append_assoc] using h2

/-- **The concrete case**: the log a session of one round leaves — the round's round end, then the harness's run end — reads
back as the round's outcome (`done`). The `endReads` hypothesis is `Outcome.outcomeOf_record`'s own (the toolchain's JSON text
functions), as in `Session`. -/
theorem witness_roundOutcome (hp : Session.endReads (VbmWork.Outcome.done []))
    (hok : (VbmWork.Outcome.done []).ok = true) :
    roundOutcomeOf (Session.roundRecord (VbmWork.Outcome.done []) :: [LungSpec.Outcome.record (VbmWork.Outcome.done [])])
      = some (VbmWork.Outcome.done []) := by
  have h : (LeanJson.Compat.Json.parse (LeanJson.Compat.Json.compress ((VbmWork.Outcome.done []).toJson))).toOption.bind LungSpec.Outcome.decode
      = some (VbmWork.Outcome.done []) := by
    simp only [Session.endReads] at hp
    rw [hp]
    exact LungSpec.Outcome.decode_toJson hok
  exact roundOutcomeOf_survives_close [] _ _ h _

/-! ## Not vacuous: each conditional statement has a case where its hypothesis holds -/

/-- The mode is on for a solo agent under `--session` (its hypothesis can be met). -/
theorem witness_enabled : enabled true true = true := rfl

/-- A turn of the machine as `agentInit` makes it under `Session.witnessProfile`, with one admitted input in its context: the shape a woken
session has after `resume` (the witnesses below use it). -/
def witnessTurn : Turn := { agent := { agentInit Session.witnessProfile with ctx := [.user 1 (.ref 0 3)] } }

theorem witnessTurn_phase : witnessTurn.agent.phase = .idle := rfl

theorem witnessTurn_held : witnessTurn.held = none := rfl

/-- **The wake of a turn at a round end**: its phase is `idle` after it and the context is kept, for the concrete turn `witnessTurn` at a round
end (`resume_idle`'s hypothesis holds there, so the statement is not vacuous). -/
theorem witness_resume :
    (resume { witnessTurn with agent := { witnessTurn.agent with phase := .done } }).agent.phase = .idle ∧
      (resume { witnessTurn with agent := { witnessTurn.agent with phase := .done } }).agent.ctx = witnessTurn.agent.ctx := by
  have h := resume_idle (t := { witnessTurn with agent := { witnessTurn.agent with phase := .done } }) rfl rfl
  exact ⟨h.1, h.2.1⟩

/-- **A fresh continuation is one input event carrying its id**, for an id no journal holds (`continueQueue_fresh`'s hypothesis holds there). -/
theorem witness_continueQueue :
    continueQueue [] 250 (continueId 7 42) 0 3 = [(.deliver .owner ⟨1, .ref 0 3⟩, some (continueId 7 42))] :=
  continueQueue_fresh [] 250 _ 0 3 (by simp)

/-- The log a round of a session leaves: the delivered input, then the round end's record. -/
def roundLog : List Entry := [.ev (.deliver .owner ⟨1, .ref 0 3⟩) none, Session.roundRecord (.done [])]

/-- **`--continue` goes on the journal a round leaves** (`contVerdict_go`'s hypothesis holds there: an event, a round end, no run end). -/
theorem witness_contVerdict : contVerdict true roundLog = .go := by
  refine contVerdict_go _ ?_ ?_ ?_
  · simp only [roundLog, Outcome.outcomeOf, List.findSome?_cons, Session.roundRecord, Session.roundKind]
    rfl
  · simp [roundLog, Session.eventsOf]
  · rfl

/-- **A continuation's request extends the context it was given** (`continue_extends`'s hypothesis holds: an idle turn with an
admission cap that admits the message and an allowance that may call), and the conclusion is decided for that case. -/
theorem witness_continue_extends :
    witnessTurn.agent.ctx <+: (turnStep Session.witnessProfile witnessTurn (.deliver .owner ⟨1, .ref 4 3⟩)).1.agent.req.context :=
  continue_extends Session.witnessProfile witnessTurn .owner (by decide) ⟨1, .ref 4 3⟩ rfl (by decide) (by decide) |>.resolve_right (by decide)

/-- The mode is on for a solo agent in a session under `lung-agent chat` (the hypothesis of `replyEnds_iff` can be met). -/
theorem witness_replyEnds : replyEnds true true true = true := rfl

/-- **A plain reply is a round end, `done`, and the journal is continued**: the store holds the system text and the model's plain answer (handle 1); the
end is the round record of `done` and the words `[done]`; the journal that holds it after the input event is at a round end (phase `roundEnded`), and
`--continue` goes (`contVerdict`, `witness_contVerdict`'s log). -/
theorem witness_plain_reply :
    plainReply #["system", "It is done."] false (.ref 1 11) = true ∧
    endReportE true true true #["system", "It is done."] false (.ref 1 11) none =
      some (some (Session.roundRecord (VbmWork.Outcome.done [])), "[done]") ∧
    Session.phase roundLog = Session.Phase.roundEnded ∧ contVerdict true roundLog = .go := by
  have hp : plainReply #["system", "It is done."] false (.ref 1 11) = true := by
    have hn : Stored.decodeAssistant "It is done." = none := by
      have h1 : ("It is done.".startsWith "{\"lung\":\"asst\"" || "It is done.".startsWith "{\"calls\"" || "It is done.".startsWith "{\"content\"") = false := by decide +kernel
      simp [Stored.decodeAssistant, h1, Stored.guard_false']
    show (!false && (match Stored.decodeAssistant (#["system", "It is done."].getD 1 "") with | none => true | some d => d.2.isEmpty)) = true
    rw [show #["system", "It is done."].getD 1 "" = "It is done." from rfl, hn]
    rfl
  refine ⟨hp, ?_, ?_, witness_contVerdict⟩
  · rw [(endReportE_plain_done true _ _ _ hp).1]
    rfl
  · rfl

/-- A reply with a tool call is not plain: the switch leaves its end alone. The reply is stored as `encodeAssistant`'s envelope with one call; reading it back
is `Stored.decodeAssistant_encode`, whose two hypotheses are the toolchain's own (its JSON text functions), as in `ReviewTool`. -/
theorem witness_reply_with_call (c : Stored.Call)
    (hp : LeanJson.Compat.Json.parse (Stored.encodeAssistant "" #[c]) = .ok (Stored.asstJson "" #[c]))
    (hs : (Stored.encodeAssistant "" #[c]).startsWith "{\"calls\"" = true) :
    plainReply #["system", Stored.encodeAssistant "" #[c]] false (.ref 1 5) = false := by
  have hd := Stored.decodeAssistant_encode "" #[c] hp hs
  simp [plainReply, hd]

/-- **The outcome the round end reads back as is `done`** (the record `endReportE` writes is `finish done`'s: its payload decodes to `done`), under
`Session.endReads`'s own hypothesis (the toolchain's JSON text functions), as `witness_roundOutcome`. -/
theorem plain_roundOutcome (hp : Session.endReads (VbmWork.Outcome.done [])) (hok : (VbmWork.Outcome.done []).ok = true) :
    roundOutcomeOf [Session.roundRecord (VbmWork.Outcome.done [])] = some (VbmWork.Outcome.done []) := by
  have h : (LeanJson.Compat.Json.parse (LeanJson.Compat.Json.compress ((VbmWork.Outcome.done []).toJson))).toOption.bind LungSpec.Outcome.decode
      = some (VbmWork.Outcome.done []) := by
    simp only [Session.endReads] at hp
    rw [hp]
    exact LungSpec.Outcome.decode_toJson hok
  exact roundOutcomeOf_snoc_round [] _ _ h

/-- Concrete non-vacuity: `endReportR_round_entry` and `round_end_not_run_end` on concrete inputs. -/
theorem witness_endReportR_round_entry :
    (some (Session.roundRecord (Outcome.ofReport #[] false (.failure .provider))),
      Outcome.render (Outcome.ofReport #[] false (.failure .provider))) ∈ endReportR true true #[] false (.failure .provider) none ∧
    Session.runEnded ([] ++ [Session.roundRecord (.done [])]) = false ∧
    Session.phase ([] ++ [Session.roundRecord (.done [])]) = Session.Phase.roundEnded :=
  ⟨by simp [endReportR, Outcome.finalize], round_end_not_run_end [] (.done []) rfl⟩

/-- Concrete non-vacuity: `endReportE_other` on a final call (`plainReply_final`). -/
theorem witness_endReportE_other :
    plainReply #[] true (.ref 0 0) = false ∧
    endReportE true true true #[] true (.ref 0 0) none = endReportR true true #[] true (.ref 0 0) none :=
  ⟨rfl, endReportE_other true true #[] true (.ref 0 0) none rfl⟩

/-- Concrete non-vacuity: `resume_unchanged` on `witnessTurn` (phase `.idle` ≠ `.done`), and `resume_agent_wf` / `resume_inv` on `agentInit Session.witnessProfile`. -/
theorem witness_resume_unchanged_and_wf :
    resume witnessTurn = witnessTurn ∧
    (resume { agent := { agentInit Session.witnessProfile with phase := .done } }).agent.Wf ∧
    Turn.Inv Session.witnessProfile (resume { agent := { agentInit Session.witnessProfile with phase := .done } }) := by
  let t : Turn := { agent := { agentInit Session.witnessProfile with phase := .done } }
  have hwf : t.agent.Wf :=
    ⟨by simp [t, agentInit, Agent.init, Agent.paceBounded, maxAttempts],
     fun hp => by simp [t] at hp, fun hp => by simp [t] at hp,
     fun hp => by simp [t] at hp, fun hp => by simp [t] at hp,
     fun b hb => by simp [t, agentInit, Agent.init, Agent.later] at hb⟩
  have hspent : t.agent.spent ≤ Session.witnessProfile.limits.spendCap := by
    simp [t, agentInit, Agent.init, Agent.spent, Session.witnessProfile]
  have hinv : Turn.Inv Session.witnessProfile t :=
    ⟨⟨hwf, hspent⟩, fun _ => ⟨rfl, rfl⟩, fun hh => by simp [t] at hh, fun hh => by simp [t] at hh⟩
  exact ⟨resume_unchanged (by simp [witnessTurn]; decide), resume_agent_wf hwf, resume_inv Session.witnessProfile hinv⟩

/-- Concrete non-vacuity: `continueQueue_recorded`, `continueQueue_input`, `proceed_req`, and `deliver_request_extends`. -/
theorem witness_continueQueue_and_proceed :
    continueQueue [continueId 7 42] 250 (continueId 7 42) 0 3 = [] ∧
    (∀ x ∈ continueQueue [] 250 (continueId 7 42) 0 3, Session.inputEvent x.1) ∧
    witnessTurn.agent.proceed.1.req.context = witnessTurn.agent.fit.ctx ∧
    (witnessTurn.agent.ctx <+: (agentStep (fun _ => false) witnessTurn.agent (.deliver ⟨1, .ref 4 3⟩)).1.req.context ∨
      witnessTurn.agent.epoch < (agentStep (fun _ => false) witnessTurn.agent (.deliver ⟨1, .ref 4 3⟩)).1.req.epoch) :=
  ⟨continueQueue_recorded [continueId 7 42] 250 (continueId 7 42) 0 3 (by simp),
   continueQueue_input [] 250 (continueId 7 42) 0 3 (by simp),
   (proceed_req witnessTurn.agent (by decide)).1,
   deliver_request_extends witnessTurn ⟨1, .ref 4 3⟩ rfl (by decide) (by decide)⟩

/-- Concrete non-vacuity: `closeVerdict_bad`, `closeRecord_none`, `closeExit_refused`, and `closeOut_exit_refused` (no hypotheses). -/
theorem witness_close_refused :
    closeVerdict roundLog none = .badOutcome ∧
    closeRecord roundLog none = none ∧
    closeExit .noRoundEnd = 1 ∧
    (closeOut "j" roundLog none).exit = 1 :=
  ⟨closeVerdict_bad roundLog none (by rfl) rfl,
   by simp [closeRecord, closeVerdict_bad roundLog none (by rfl) rfl],
   closeExit_refused .noRoundEnd (fun o h => by cases h),
   closeOut_exit_refused "j" roundLog none .badOutcome (closeVerdict_bad roundLog none (by rfl) rfl) (fun o h => by cases h)⟩

/-- Concrete non-vacuity: `closeVerdict_closed`, `closeVerdict_noRound`, `closeVerdict_ended`, `close_closes`, `closeRecord_eq`, and `closeOut_exit_closed` (under `Session.endReads`). -/
theorem witness_close_valid (hp : Session.endReads (VbmWork.Outcome.done [])) :
    closeVerdict roundLog (some (VbmWork.Outcome.done []).toJson.compress) = .closed (.done []) ∧
    closeVerdict [] (some (VbmWork.Outcome.done []).toJson.compress) = .noRoundEnd ∧
    closeVerdict [LungSpec.Outcome.record (.done [])] none = .alreadyEnded (.done []) ∧
    Session.phase (roundLog ++ [LungSpec.Outcome.record (.done [])]) = Session.Phase.runEnded ∧
    closeRecord roundLog (some (VbmWork.Outcome.done []).toJson.compress) = some (LungSpec.Outcome.record (.done [])) ∧
    (closeOut "j" roundLog (some (VbmWork.Outcome.done []).toJson.compress)).exit = 0 := by
  have hj : (some (VbmWork.Outcome.done []).toJson.compress).bind
      (fun j => (LeanJson.Compat.Json.parse j).toOption.bind Outcome.decode) = some (.done []) := by
    simp only [Option.bind_some, Session.endReads] at hp ⊢
    rw [hp]
    exact Outcome.decode_toJson rfl
  have he : Outcome.outcomeOf [LungSpec.Outcome.record (.done [])] = some (.done []) :=
    Outcome.outcomeOf_record (.done []) rfl hp []
  have hcv := closeVerdict_closed roundLog (some (VbmWork.Outcome.done []).toJson.compress) (.done []) rfl hj rfl
  exact ⟨hcv,
   closeVerdict_noRound [] (some (VbmWork.Outcome.done []).toJson.compress) (.done []) rfl hj (by decide),
   closeVerdict_ended [LungSpec.Outcome.record (.done [])] (.done []) none he,
   close_closes roundLog (.done []) rfl hp rfl,
   closeRecord_eq roundLog (some (VbmWork.Outcome.done []).toJson.compress) (.done []) hcv,
   closeOut_exit_closed "j" roundLog (some (VbmWork.Outcome.done []).toJson.compress) (.done []) hcv⟩

/-- Concrete non-vacuity: `contVerdict_off`, `contVerdict_inFlight`, `contVerdict_notStarted`, `contExit_refused`, `contRefusal_refused`, `continue_accepts`, and `roundOutcomeOf_snoc_other` (no hypotheses). -/
theorem witness_cont_refusals :
    contVerdict false roundLog = .offSwitch ∧
    contVerdict true [.ev (.deliver .owner ⟨1, .ref 0 3⟩) none] = .inFlight ∧
    contVerdict true [] = .notStarted ∧
    contExit .notStarted = 1 ∧
    contRefusal "j" true [] = some { err := [contSay "j" .notStarted], exit := 1 } ∧
    Session.acceptable ⟨Session.witnessProfile, roundLog⟩ (.deliver .owner ⟨1, resultPayload 250 0 3⟩) ∧
    roundOutcomeOf ([] ++ [Entry.record "other" "{}"]) = none :=
  ⟨contVerdict_off roundLog rfl (by decide) rfl,
   contVerdict_inFlight true [.ev (.deliver .owner ⟨1, .ref 0 3⟩) none] rfl (by decide) (by decide),
   contVerdict_notStarted true [] rfl rfl,
   contExit_refused .notStarted (by decide),
   contRefusal_refused "j" true [] .notStarted (contVerdict_notStarted true [] rfl rfl) (by decide),
   continue_accepts roundLog 250 (continueId 7 42) 0 3 [] (by simp) rfl,
   roundOutcomeOf_snoc_other [] "other" "{}" (by decide)⟩

/-- Concrete non-vacuity: `contVerdict_ended` (under `Session.endReads`). -/
theorem witness_contVerdict_ended (hp : Session.endReads (VbmWork.Outcome.done [])) :
    contVerdict true [LungSpec.Outcome.record (.done [])] = .ended (.done []) :=
  contVerdict_ended true [LungSpec.Outcome.record (.done [])] (.done []) (Outcome.outcomeOf_record (.done []) rfl hp [])

/-! ## Concrete non-vacuity witnesses (`I27-D4`) -/

example : enabled true true = true := by decide +kernel
example : on true false true = true := by decide +kernel
example : on true true true = false := by decide +kernel

/-- Remember the provider class only when `llmFailed` actually ends the call
in failure. Interrupted recovery permits a task wake; transient provider errors
permit a new chat message, never an automatic retry of a rejected delivery. -/
structure WakeState where
  turn : Turn
  failure : Option ProviderClass := none

def wakeRecord : Entry := .record "session.resumeInterrupted" "{}"

def WakeState.canWake (s : WakeState) : Bool :=
  decide (s.failure = some .interrupted) && decide (s.turn.agent.phase = .failed) && s.turn.held.isNone && !s.turn.agent.cancelled

def WakeState.reopen (s : WakeState) : WakeState :=
  ⟨{ s.turn with agent := { s.turn.agent with phase := .idle } }, none⟩

def WakeState.wake (s : WakeState) : WakeState :=
  if s.canWake then s.reopen else s

/-- Fresh chat after a corrected entitlement or configuration (WireError.classOfStatus_auth
covers both 401 and 403). Not permission to retry the failed request. The owner off
switch and interrupted-call recovery are separate decisions. -/
def freshChatFailure : ProviderClass → Bool
  | .quota | .auth | .config => true
  | k => k.retryable

theorem freshChatFailure_extra (k : ProviderClass) :
    (freshChatFailure k = true ∧ k.retryable = false) ↔
    (k = .quota ∨ k = .auth ∨ k = .config) := by
  cases k <;> decide

example : freshChatFailure .quota = true ∧ ProviderClass.retryable .quota = false := by decide
example : freshChatFailure .off = false ∧ freshChatFailure .interrupted = false := by decide

/-- Persist only the new chat boundary; never retry the previous request or refill its budget. -/
def providerRecord : Entry := .record "session.resumeProvider" "{}"

def WakeState.canResumeProvider (s : WakeState) : Bool :=
  s.failure.any freshChatFailure && decide (s.turn.agent.phase = .failed) &&
    s.turn.held.isNone && !s.turn.agent.cancelled && s.turn.agent.canCall

def WakeState.resumeProvider (s : WakeState) : WakeState :=
  if s.canResumeProvider then s.reopen else s

/-- A new user chat turn, not a retry. Persist the boundary rather than retroactively
    changing which earlier events were accepted. The profile comes from the journal. -/
def chatBudgetRecord : Entry := .record "session.chatBudget" "{}"

def WakeState.atChatBoundary (s : WakeState) : Bool :=
  let t := s.turn
  t.held.isNone && !t.agent.cancelled &&
    (decide (t.agent.phase = .done) || (decide (t.agent.phase = .failed) && !t.agent.canCall))

def WakeState.newChatRound (s : WakeState) (p : Profile) : WakeState :=
  if s.atChatBoundary then
    ⟨{ s.turn with agent := { s.turn.agent with phase := .idle, budget := p.limits.budget, grace := true } }, none⟩
  else s

/-- Only an explicit durable wake changes replay. Old rejected deliveries stay rejected. -/
def wakeStep (p : Profile) (s : WakeState) : Entry → WakeState
  | .record "session.resumeInterrupted" "{}" => s.wake
  | .record "session.chatBudget" "{}" => s.newChatRound p
  | .record "session.resumeProvider" "{}" => s.resumeProvider
  | .ev e _ =>
    let t := resume s.turn
    let u := (hostTurn p t e).1
    -- Later rejected deliveries must not obscure the original terminal transition.
    if t.agent.phase = .failed then ⟨u, s.failure⟩ else
      ⟨u, match e with
        | .llmFailed f => if t.agent.phase = .awaitLlm ∧ u.agent.phase = .failed then some f.cls else none
        | _ => none⟩
  | _ => s

def replayEntries (p : Profile) (log : List Entry) : WakeState :=
  log.foldl (wakeStep p) ⟨{ agent := agentInit p }, none⟩

def continuation (p : Profile) (log : List Entry) : Turn × Option Entry :=
  let s := replayEntries p log
  (resume s.wake.turn, if s.canWake then some wakeRecord else none)

/-- Never renew on recovery, ordinary task continuations, or dollar accounting.
    A legacy failed turn must have a recorded budget outcome, not a different failure. -/
def continueWithBudget (p : Profile) (log : List Entry) (chat money : Bool) : Turn × Option Entry :=
  let s := replayEntries p log
  let eligible := chat && !money && s.atChatBoundary &&
    (decide (s.turn.agent.phase = .done) ||
      match roundOutcomeOf log with | some (.blocked .budget _ _) => true | _ => false)
  if eligible then ((s.newChatRound p).turn, some chatBudgetRecord)
  else if chat && !money && s.canResumeProvider then (s.resumeProvider.turn, some providerRecord)
  else (resume s.wake.turn, if s.canWake then some wakeRecord else none)

theorem task_budget_unchanged (p : Profile) (log : List Entry) (money : Bool) :
    continueWithBudget p log false money = continuation p log := by
  simp [continueWithBudget, continuation]

theorem money_budget_unchanged (p : Profile) (log : List Entry) (chat : Bool) :
    continueWithBudget p log chat true = continuation p log := by
  simp [continueWithBudget, continuation]

theorem replay_chat_budget (p : Profile) (log : List Entry) :
    replayEntries p (log ++ [chatBudgetRecord]) = (replayEntries p log).newChatRound p := by
  rw [replayEntries, List.foldl_append]; rfl

theorem chat_context_preserved (s : WakeState) (p : Profile) :
    (s.newChatRound p).turn.agent.ctx = s.turn.agent.ctx ∧
    (s.newChatRound p).turn.agent.epoch = s.turn.agent.epoch := by
  unfold WakeState.newChatRound
  split <;> exact ⟨rfl, rfl⟩

/-- Replay includes the explicit boundary, not a retroactive retry of the failed round. -/
theorem replay_provider (p : Profile) (log : List Entry) :
    replayEntries p (log ++ [providerRecord]) = (replayEntries p log).resumeProvider := by
  rw [replayEntries, List.foldl_append]; rfl

/-- Only phase changes. The whole remaining agent and turn (including accounting) survive. -/
theorem provider_exact (s : WakeState) (h : s.canResumeProvider = true) :
    s.resumeProvider = ⟨{ s.turn with agent := { s.turn.agent with phase := .idle } }, none⟩ ∧
    s.resumeProvider.canResumeProvider = false := by
  simp only [WakeState.resumeProvider, h, ↓reduceIte]; exact ⟨rfl, rfl⟩

private def exhaustedChat : WakeState :=
  ⟨{ witnessTurn with agent := { witnessTurn.agent with phase := .failed, budget := 0, grace := false } }, none⟩
example : (exhaustedChat.newChatRound Session.witnessProfile).turn.agent.budget = 1000 ∧
    (exhaustedChat.newChatRound Session.witnessProfile).turn.agent.phase = .idle := by decide +kernel

/-- The new continuation and all subsequent replays agree at the durable boundary. -/
theorem replay_wake (p : Profile) (log : List Entry) :
    replayEntries p (log ++ [wakeRecord]) = (replayEntries p log).wake := by
  rw [replayEntries, List.foldl_append]; rfl

/-- No context, spend, epoch or other state is reset along with the phase. -/
theorem wake_exact (s : WakeState) (h : s.canWake = true) :
    s.wake = ⟨{ s.turn with agent := { s.turn.agent with phase := .idle } }, none⟩ := by
  simp [WakeState.wake, WakeState.reopen, h]

private def failedWith (cls : ProviderClass) : WakeState :=
  ⟨{ witnessTurn with agent := { witnessTurn.agent with phase := .failed } }, some cls⟩
example : (failedWith .interrupted).canWake = true := rfl
example : (failedWith .output).canWake = false := rfl
example : (failedWith .output).canResumeProvider = true := rfl
example : (failedWith .auth).canResumeProvider = true := rfl
example : (failedWith .quota).canResumeProvider = true := rfl
example : (failedWith .config).canResumeProvider = true := rfl
example : (failedWith .off).canResumeProvider = false := rfl
example : (failedWith .timeout).canResumeProvider = true := rfl
example : (failedWith .rateLimit).canResumeProvider = true := rfl
example : (failedWith .transport).canResumeProvider = true := rfl
example : (failedWith .overloaded).canResumeProvider = true := rfl
example : (failedWith .interrupted).canResumeProvider = false := rfl
example : ({ exhaustedChat with failure := some .timeout } : WakeState).canResumeProvider = false := rfl

/-- Persist exactly what continuation requested, including the no-record case. -/
theorem replay_continuation (p : Profile) (log : List Entry) :
    replayEntries p (log ++ (continuation p log).2.toList) = (replayEntries p log).wake := by
  by_cases h : (replayEntries p log).canWake = true
  · simpa [continuation, h] using replay_wake p log
  · simp [continuation, h, WakeState.wake]

/-- A crash between appending the wake and delivering the message cannot change
    the resumed turn or cause a second wake request under the same profile. -/
theorem restart_after_wake (p : Profile) (log : List Entry) :
    continuation p (log ++ (continuation p log).2.toList) = ((continuation p log).1, none) := by
  have once (s : WakeState) : s.wake.canWake = false := by
    by_cases h : s.canWake = true
    · rw [wake_exact s h]; rfl
    · simp [WakeState.wake, h]
  have stable (s : WakeState) : s.wake.wake = s.wake := by
    have fixed (t : WakeState) (ht : t.canWake = false) : t.wake = t := by
      simp [WakeState.wake, ht]
    exact fixed _ (once s)
  generalize hx : log ++ (continuation p log).2.toList = xs
  have h := replay_continuation p log
  rw [hx] at h
  simp [continuation, h, once, stable]

/-- The next journaled event produces exactly the turn of the live host step,
    regardless of its optional inbox ID. This does not assert delivery occurred. -/
theorem replay_next_turn (p : Profile) (log : List Entry) (e : SEvent) (id : Option String) :
    (replayEntries p ((log ++ (continuation p log).2.toList) ++ [.ev e id])).turn =
      (hostTurn p (continuation p log).1 e).1 := by
  rw [show ∀ xs, replayEntries p (xs ++ [.ev e id]) = wakeStep p (replayEntries p xs) (.ev e id) from
    fun xs => by rw [replayEntries, List.foldl_append]; rfl, replay_continuation]
  simp only [wakeStep, continuation]
  split <;> rfl

end LungSpec.SessionRound
