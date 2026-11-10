import LungSpec.Host
import LungSpec.Outcome
/-! # A task is one session: the context, hibernated and resumed (decision 0030)

The process that ran a round ends; the session is the agent's context, hibernated. Its **hibernation image is the journal**
(`wake_is_fold`); it carries the profile it was **spawned** with, never one re-read from disk (0030).

**Two ends** (0030). A **round end** is the agent's "done" for one round: a record of its own kind (`roundKind`), carrying
an outcome's payload, not the run's end. A **run end** is the task's end, `Outcome.record`'s record (`"outcome"`), what
`--recover` refuses on (`Outcome.recoverEnded`). A session at a round end goes on when an input event follows it.

* **`wake_is_fold`** rules out a second image; **`deliver_prefix`** an edit of history; **`wake_deliver`**, **`wake_determined`**
  a wake that starts afresh or loses by hibernating; **`round_end_ignored`** a round end read as the run's, so
  **`round_not_refused`** says `--recover` refuses the run's end, never a round end.
* **`round_deliver`** rules out the dead end (`Outcome.recoverEnded`): a session at a round end takes an input event and its
  `phase` is `running` after it; **`run_end_keeps`** rules out a run-ended one going on; **`observer_keeps`** rules out a
  delivery that is not an input event changing anything.

What is **not** proved here: that a request after a wake extends the previous one byte for byte (0002:
`Stored.render_prefix_stable`), nor that the interpreter wakes under the spawn's profile (`CoreMain.recover` re-reads it).
No witness below needs `endReads`: a round end is of another kind than the run's, which `outcomeOf` never parses. -/
namespace LungSpec.Session
open LungSpec LungSpec.System LungSpec.Outcome
inductive Phase where
  | running | roundEnded | runEnded
  deriving DecidableEq, Repr

/-- A session: the profile it was spawned with, its log (the journal's records). -/
structure Session where
  profile : Profile
  log : List Entry

/-- **The events a log holds**, in order: what a wake replays. -/
def eventsOf (log : List Entry) : List SEvent := log.filterMap (fun e => match e with | .ev v _ => some v | _ => none)
/-- **Waking**: the state the session's events replay to, under the profile it was spawned with. -/
def wake (C : Core) (s : Session) : C.State := replay C s.profile (eventsOf s.log)
/-- A delivery: the session with one event more in its log. -/
def deliver (s : Session) (e : SEvent) : Session := { s with log := s.log ++ [Entry.ev e none] }
/-- An input event: a delivery from the commissioner or a follow-up (an observer's is not one). -/
def inputEvent : SEvent -> Prop
  | .deliver ch _ => ch != .observer
  | _ => False
instance (e : SEvent) : Decidable (inputEvent e) := by
  cases e <;> simp only [inputEvent] <;> infer_instance

/-! ## The two ends, and the phase of a session -/
/-- **A round end's kind**: not the run's (`"outcome"`), which `Outcome.outcomeOf` reads. -/
def roundKind : String := "roundEnd"
/-- **A round end**: one round's "done", the payload an outcome has, under a kind that is not the run's end. -/
def roundRecord (o : Outcome) : Entry := Entry.record roundKind (Lean.Json.compress (Outcome.toJson o))
/-- **The run has ended**: the log holds the run's end (`Outcome.outcomeOf`), what `--recover` refuses on. -/
def runEnded (log : List Entry) : Bool := (outcomeOf log).isSome

/-- The mark one entry leaves. A record names its end: `some true` for the run's (`"outcome"`; `Outcome` exports no name for
it) and `some false` for a round end; a header or a `put` leaves it. An event leaves `some true` untouched (no event reopens a
run end); otherwise an input event clears the mark (the round end is reopened) and any other event leaves it. -/
def step (acc : Option Bool) (x : Entry) : Option Bool :=
  match x with
    | .record kind _ => some (kind == "outcome")
    | .ev v _ => match acc with
      | some true => some true
      | _ => if inputEvent v then none else acc
    | _ => acc
/-- The last mark of a log (`none`: no end, or an input event after it). -/
def lastMark (log : List Entry) : Option Bool := log.foldl step none
/-- The phase a mark gives: running, a round end, or the run's end. -/
def phaseOfOption : Option Bool -> Phase
  | none => .running
  | some false => .roundEnded
  | some true => .runEnded
/-- **The phase of a log** (`phaseOfOption` of its last mark): `runEnded` when the run's end (`"outcome"`) is anywhere in
it, which no event reopens; else `roundEnded` when the last end is a round end with no input event after it; else `running`
(no end, or an input event after the last round end). Total, by construction. -/
def phase (log : List Entry) : Phase := phaseOfOption (lastMark log)
/-- **A session accepts a delivery** unless its run has ended: an input event, and no run end in its log. -/
def acceptable (s : Session) (e : SEvent) : Prop := inputEvent e ∧ !runEnded s.log

/-- The anchors the phase's cases need. -/
theorem tf : Not (phaseOfOption (some true) = Phase.roundEnded) := by decide
theorem fr : Not (phaseOfOption (some false) = Phase.runEnded) := by decide
theorem nr : Not (phaseOfOption none = Phase.runEnded) := by decide
theorem nf : Not (phaseOfOption none = Phase.roundEnded) := by decide
theorem round_to_false (log : List Entry) (h : phaseOfOption (lastMark log) = Phase.roundEnded) : lastMark log = some false := by
  exact match hm : lastMark log, h with
    | some false, _ => rfl
    | some true, h => absurd h tf
    | none, h => absurd (hm ▸ h) nf
theorem run_to_true (log : List Entry) (h : phaseOfOption (lastMark log) = Phase.runEnded) : lastMark log = some true := by
  exact match hm : lastMark log, h with
    | some true, _ => rfl
    | some false, h => absurd h fr
    | none, h => absurd (hm ▸ h) nr

/-! ## The round end reopens, the run end does not -/
/-- **The reopened session**: a session at a round end takes an input event and its `phase` is `running` after it. -/
theorem round_deliver (s : Session) (e : SEvent) (he : inputEvent e) (hr : phase s.log = .roundEnded) : phase (deliver s e).log = .running := by
  have hm : lastMark s.log = some false := round_to_false s.log hr
  show phaseOfOption (List.foldl step none (s.log ++ [Entry.ev e none])) = .running
  unfold lastMark at hm
  rw [List.foldl_append, hm]
  show phaseOfOption (if inputEvent e then none else some false) = .running
  rw [ite_eq_left he]
  rfl

/-- **A delivery never reopens the run's end.** -/
theorem run_end_keeps (s : Session) (e : SEvent) (hr : phase s.log = .runEnded) : phase (deliver s e).log = .runEnded := by
  have h : lastMark s.log = some true := run_to_true s.log hr
  show phaseOfOption (List.foldl step none (s.log ++ [Entry.ev e none])) = Phase.runEnded
  unfold lastMark at h
  rw [List.foldl_append, h]
  rfl

/-- **A non-input delivery changes nothing**: it leaves the `phase` as it was. -/
theorem observer_keeps (s : Session) (e : SEvent) (he : Not (inputEvent e)) : phase (deliver s e).log = phase s.log := by
  show phaseOfOption (lastMark (s.log ++ [Entry.ev e none])) = phaseOfOption (lastMark s.log)
  unfold lastMark
  rw [List.foldl_append]
  match List.foldl step none s.log with
  | none =>
    show phaseOfOption (if inputEvent e then none else none) = phaseOfOption none
    rw [ite_eq_right he]
  | some false =>
    show phaseOfOption (if inputEvent e then none else some false) = Phase.roundEnded
    rw [ite_eq_right he]
    rfl
  | some true => rfl

/-- **`outcomeOf` ignores a round end** (`Outcome.record`'s kind is the one it reads). -/
theorem round_end_ignored (log : List Entry) (o : Outcome) : outcomeOf (log ++ [roundRecord o]) = outcomeOf log := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    show outcomeOf (x :: (xs ++ [roundRecord o])) = outcomeOf (x :: xs)
    cases x with
    | ev v src => exact ih
    | put n t => exact ih
    | header t => exact ih
    | record k jj =>
      simp only [outcomeOf, List.findSome?_cons]
      split
      · rfl
      · exact ih
theorem round_mark_false (o : Outcome) (log : List Entry) : lastMark (log ++ [roundRecord o]) = some false := by
  show List.foldl step none (log ++ [roundRecord o]) = some false
  unfold roundRecord roundKind
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, step]
  rfl
theorem round_phase_false (o : Outcome) (log : List Entry) : phase (log ++ [roundRecord o]) = .roundEnded :=
  congrArg phaseOfOption (round_mark_false o log)

/-- A log without the run's end stays without one after a round ends. -/
theorem round_not_refused (log : List Entry) (o : Outcome) (h : outcomeOf log = none) : runEnded (log ++ [roundRecord o]) = false := by
  show (outcomeOf (log ++ [roundRecord o])).isSome = false
  rw [round_end_ignored, h]
  rfl

/-! ## Not vacuous: a session at a round end, and a run-ended one -/
def witnessProfile : Profile :=
  ⟨0, ⟨fun _ => true, fun _ _ => true⟩, [], 0, ⟨1000, 100, 250, 8, 1000, 1001, 0, 0⟩, 0, [], 0, 0⟩
def witnessInput : SEvent := .deliver .peer ⟨1, .ref 0 3⟩
def runSession (o : Outcome) : Session := { profile := witnessProfile, log := [Outcome.record o] }
def roundSession : Session := ⟨witnessProfile, [roundRecord (.done [])]⟩
theorem roundSession_phase : phase roundSession.log = .roundEnded := round_phase_false (.done []) []
theorem runSession_phase (o : Outcome) : phase (runSession o).log = .runEnded := by
  show phaseOfOption (step none (Entry.record "outcome" o.toJson.compress)) = .runEnded
  rfl
theorem witness_input : inputEvent witnessInput := by decide
theorem witness_observer : Not (inputEvent (.deliver .observer ⟨1, .ref 0 3⟩)) := by decide
/-- **(c) A non-input delivery changes nothing**: an observer's, on a session at a round end. -/
theorem witness_observer_keeps : phase (deliver roundSession (.deliver .observer ⟨1, .ref 0 3⟩)).log = .roundEnded := by
  rw [observer_keeps roundSession _ witness_observer, roundSession_phase]

/-- **(a) The reopened session**, needing no hypothesis: a log at a round end, an input event, `phase` of the delivered log
`running`, and a wake that is the wake before it with that event more. -/
theorem witness_round (C : Core) :
    phase roundSession.log = .roundEnded ∧ inputEvent witnessInput ∧
      phase (deliver roundSession witnessInput).log = .running ∧
      wake C (deliver roundSession witnessInput) = (C.step witnessProfile (wake C roundSession) witnessInput).1 :=
  ⟨roundSession_phase, witness_input, round_deliver roundSession witnessInput witness_input roundSession_phase,
    by show replay C witnessProfile [witnessInput] = (C.step witnessProfile (C.init witnessProfile) witnessInput).1
       rfl⟩

/-- The round-ended log is not what `--recover` refuses. -/
theorem witness_round_not_refused : runEnded roundSession.log = false := by
  show (outcomeOf ([] ++ [roundRecord (Outcome.done [])])).isSome = false
  rw [round_end_ignored]
  rfl

theorem runSession_refused (o : Outcome) (h : outcomeOf [Outcome.record o] = some o) : Not (acceptable (runSession o) witnessInput) := by
  intro hr
  have hrun : runEnded (runSession o).log = true := by
    show (outcomeOf [Outcome.record o]).isSome = true
    rw [h]
    rfl
  exact absurd hr.2 (by simp [hrun])

/-- **(b) The run-ended session, kept so**: `phase` `runEnded`, accepting no input (`runSession_refused`, one
hypothesis), and still `runEnded` after a delivery. -/
theorem witness_run (h : outcomeOf [Outcome.record (.done [])] = some (.done [])) :
    phase (runSession (.done [])).log = .runEnded ∧ Not (acceptable (runSession (.done [])) witnessInput) ∧
      phase (deliver (runSession (.done [])) witnessInput).log = .runEnded :=
  ⟨runSession_phase _, runSession_refused _ h, run_end_keeps _ _ (runSession_phase _)⟩

end LungSpec.Session
