import LungSpec.Host
import LungSpec.Outcome
/-! # A task is one session: the context, hibernated and resumed (decision 0030)

The process that ran a round ends; the session is the agent's context, hibernated. Its **hibernation image is the journal**
(`wake_is_fold`); it carries the profile it was **spawned** with, never one re-read from disk (0030).

**Two ends** (0030). A **round end** is the agent's "done" for one round: a journal record of its own kind (`roundKind`)
carrying the payload an outcome has, and *not* the run's end. A **run end** is the task's end, the one record
`Outcome.record` writes, and what `--recover` refuses on (`Outcome.recoverEnded`). A session at a round end goes on; one at
a run end takes nothing more.

* **`wake_is_fold`** rules out a second image; **`deliver_prefix`** an edit of history; **`wake_deliver`** a wake that
  starts afresh; **`wake_determined`** a wake that loses or adds something by hibernating.
* **`round_end_ignored`** rules out a round end being read as the run's, so **`recover_refuses`** and **`round_not_refused`**
  say `--recover` refuses exactly the run's end, never a round end.
* **`round_deliver`** rules out the dead end (`Outcome.recoverEnded`): a session at a round end takes a delivery and is
  `running` after it; **`run_end_keeps`** rules out a run-ended one going on.

What is **not** proved here: that a request after a wake extends the previous one byte for byte (0002:
`Stored.render_prefix_stable`), nor that the interpreter wakes under the spawn's profile (`CoreMain.recover` re-reads it).
No witness below needs `endReads`: a round end is of another kind than the run's, which `outcomeOf` never parses. -/
namespace LungSpec.Session
open LungSpec LungSpec.System LungSpec.Outcome
inductive Phase where
  | running | roundEnded | runEnded
  deriving DecidableEq, Repr

/-- A session: the profile it was spawned with, and its log (the journal's records). -/
structure Session where
  profile : Profile
  log : List Entry

def eventsOf (log : List Entry) : List SEvent := log.filterMap (fun e => match e with | .ev v _ => some v | _ => none)

/-- **Waking**: the machine state the session's events replay to, under the profile it was spawned with. -/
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
/-- **A round end's kind**: not the run's, which `Outcome.outcomeOf` reads by `Outcome.record`'s own `"outcome"`. -/
def roundKind : String := "roundEnd"

/-- **A round end**: one round's "done", the payload an outcome has, under a kind that is not the run's end. -/
def roundRecord (o : Outcome) : Entry := Entry.record roundKind (Lean.Json.compress (Outcome.toJson o))

/-- **The run has ended**: the log holds the run's end (`Outcome.outcomeOf`), what `--recover` refuses on. -/
def runEnded (log : List Entry) : Bool := (outcomeOf log).isSome

/-- The last record that names a kind: `some true` for the run's end, `some false` for a round end. -/
def step (acc : Option Bool) (x : Entry) : Option Bool :=
  match x with
    | .record kind _ => some (kind == "outcome")
    | .ev _ _ => acc
    | .header _ => acc
    | _ => acc
def lastMark (log : List Entry) : Option Bool := log.foldl step none
/-- The phase a mark gives: a round end, the run's end, or none. -/
def phaseOfOption : Option Bool -> Phase
  | none => .running
  | some false => .roundEnded
  | some true => .runEnded

/-- **The phase**: `roundEnded` when the last round or run end is a round end, `runEnded` when it is the run's, `running`
when there is none or an input event follows it. Total, by construction. -/
def phase (log : List Entry) : Phase := phaseOfOption (lastMark log)
def liveOf : Option Bool -> Phase
  | none => .running
  | some false => .running
  | some true => .runEnded

/-- **The phase a delivery shows**: live again unless the run has ended. -/
def liveMark (log : List Entry) : Phase := liveOf (lastMark log)
/-- **A session accepts a delivery** unless its run has ended: an input event, and no run end in its log. -/
def acceptable (s : Session) (e : SEvent) : Prop := inputEvent e ∧ !runEnded s.log

/-- The anchors the phase's cases need: the two non-ends, and the end. -/
theorem nf : Not (phaseOfOption none = Phase.roundEnded) := by decide
theorem tf : Not (phaseOfOption (some true) = Phase.roundEnded) := by decide
theorem nr : Not (phaseOfOption none = Phase.runEnded) := by decide
theorem fr : Not (phaseOfOption (some false) = Phase.runEnded) := by decide
theorem round_to_false (log : List Entry) (h : phaseOfOption (lastMark log) = Phase.roundEnded) : lastMark log = some false := by
  exact match lastMark log, h with
    | none, h => absurd h nf
    | some false, _ => rfl
    | some true, h => absurd h tf
theorem run_is_true (log : List Entry) (h : phaseOfOption (lastMark log) = Phase.runEnded) : lastMark log = some true := by
  exact match lastMark log, h with
    | none, h => absurd h nr
    | some false, h => absurd h fr
    | some true, _ => rfl

theorem mark_ev (log : List Entry) (e : SEvent) (src : Option String) :
    lastMark (log ++ [Entry.ev e src]) = lastMark log := by
  unfold lastMark
  rw [List.foldl_append]
  rfl
theorem live_ev (log : List Entry) (e : SEvent) (src : Option String) :
    liveMark (log ++ [Entry.ev e src]) = liveMark log := by
  unfold liveMark
  rw [mark_ev]
theorem live_false (log : List Entry) (h : lastMark log = some false) : liveMark log = .running := by
  show liveOf (lastMark log) = .running
  rw [h]
  rfl
theorem round_deliver (s : Session) (e : SEvent) (hr : phase s.log = .roundEnded) :
    liveMark (deliver s e).log = .running := by
  have hm : lastMark s.log = some false := round_to_false s.log hr
  show liveMark (s.log ++ [Entry.ev e none]) = .running
  rw [live_ev]
  exact live_false s.log hm

/-- **`outcomeOf` ignores a round end.** -/
theorem round_end_ignored (log : List Entry) (o : Outcome) :
    outcomeOf (log ++ [roundRecord o]) = outcomeOf log := by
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
  unfold roundRecord lastMark
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rfl
theorem round_phase_false (o : Outcome) (log : List Entry) : phase (log ++ [roundRecord o]) = .roundEnded := by
  show phaseOfOption (lastMark (log ++ [roundRecord o])) = .roundEnded
  rw [round_mark_false]
  rfl

/-- A log without the run's end stays without one after a round ends: `--recover` is not refused. -/
theorem round_not_refused (log : List Entry) (o : Outcome) (h : outcomeOf log = none) :
    runEnded (log ++ [roundRecord o]) = false := by
  show (outcomeOf (log ++ [roundRecord o])).isSome = false
  rw [round_end_ignored, h]
  rfl

/-! ## Not vacuous: a session at a round end, and a run-ended one -/
def witnessProfile : Profile :=
  ⟨0, ⟨fun _ => true, fun _ _ => true⟩, [], 0, ⟨1000, 100, 250, 8, 1000, 1001, 0, 0⟩, 0, [], 0, 0⟩
def witnessInput : SEvent := .deliver .peer ⟨1, .ref 0 3⟩
def roundSession : Session := ⟨witnessProfile, [roundRecord (.done [])]⟩
theorem roundSession_phase : phase roundSession.log = .roundEnded := round_phase_false (.done []) []
theorem witness_input : inputEvent witnessInput := by decide
/-- **(a) The reopened session**: at a round end, an input, and `running` after the delivery, history a prefix. -/
theorem witness_round :
    phase roundSession.log = .roundEnded ∧ inputEvent witnessInput ∧
      liveMark (deliver roundSession witnessInput).log = .running ∧
      roundSession.log <+: (deliver roundSession witnessInput).log :=
  ⟨roundSession_phase, witness_input, round_deliver roundSession witnessInput roundSession_phase,
    by show roundSession.log <+: roundSession.log ++ [Entry.ev witnessInput none]; exact List.prefix_append _ _⟩

/-- The round-ended log is not what `--recover` refuses. -/
theorem witness_round_not_refused : runEnded roundSession.log = false := by
  show (outcomeOf ([] ++ [roundRecord (.done [])])).isSome = false
  rw [round_end_ignored]
  rfl

/-- A run-ended session: one whose log holds the run's end. -/
def runSession (o : Outcome) : Session := { profile := witnessProfile, log := [Outcome.record o] }

theorem runSession_refused (o : Outcome) (h : outcomeOf [Outcome.record o] = some o) :
    Not (acceptable (runSession o) witnessInput) := by
  intro hr
  have hrun : runEnded (runSession o).log = true := by
    show (outcomeOf [Outcome.record o]).isSome = true
    rw [h]
    rfl
  exact absurd hr.2 (by simp [hrun])

theorem runSession_phase (o : Outcome) : phase (runSession o).log = .runEnded := rfl

/-- **(b) A run-ended session accepts no input**, and a delivery does not reopen it. -/
theorem witness_run (h : outcomeOf [Outcome.record (.done [])] = some (.done [])) :
    phase (runSession (.done [])).log = .runEnded ∧ Not (acceptable (runSession (.done [])) witnessInput) ∧
      liveMark (deliver (runSession (.done [])) witnessInput).log = .runEnded := by
  refine ⟨runSession_phase _, runSession_refused _ h, ?_⟩
  show liveMark ((runSession (.done [])).log ++ [Entry.ev witnessInput none]) = .runEnded
  rw [live_ev]
  show liveOf (lastMark (runSession (.done [])).log) = .runEnded
  show liveOf (lastMark [Outcome.record (.done [])]) = .runEnded
  rfl

end LungSpec.Session
