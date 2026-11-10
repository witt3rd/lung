import LungSpec.Host
import LungSpec.Outcome
/-! # A task is one session: the context, hibernated and resumed (decision 0030)

The process that ran a round ends; the session is the agent's context, hibernated. Its **hibernation image is the journal**,
so waking is replaying it, never a second copy (`replay`, `recover_eq`, `journaled_replay`); and a session carries the
profile it was **spawned** with, never one re-read from the environment or disk (0030).

* **`wake_is_fold`** rules out a second image: a wake is the fold of the log, and for a journaled core what recovery computes.
* **`deliver_prefix`** rules out an edit of history: a delivery adds one event and keeps the whole old log.
* **`wake_deliver`** rules out a wake that starts afresh: it is one step of the machine on the delivered event.
* **`delivery_reopens`** rules out today's dead end (`Outcome.recoverEnded`): what a settled session takes after its end
  leaves the end it recorded in place, the history a prefix, and the wake one step on.
* **`wake_determined`** rules out a wake that loses or adds anything by hibernating.

The log is the journal's records (`LungSpec.Entry`), where a run's end is written (`Outcome.record`); `eventsOf` is what the
machine replays. An input event is a delivery from the commissioner or a follow-up (`InboxIntake`; an observer's asks for
nothing), accepted exactly once by `intake`, which this module reuses.

What the witnesses rest on is `endReads`: `Json.parse o.toJson.compress = .ok o.toJson`, the round trip `Stored.lean` records
as unproved, which this Lean does not reduce. Not proved here either: that a request after a wake extends the previous one
byte for byte (0002: `Stored.render_prefix_stable`, `WireRequest.request`), nor that the interpreter wakes under the
spawn's profile (`impl/Lung/CoreMain.lean` `recover` re-reads it). -/
namespace LungSpec.Session
open LungSpec LungSpec.System LungSpec.Outcome

/-- A session: the profile it was spawned with, and its log (the journal's records). -/
structure Session where
  profile : Profile
  log : List Entry

/-- What the machine replays: a stored text, an outcome and a queue record are not events. -/
def eventsOf (log : List Entry) : List SEvent := log.filterMap (fun | .ev e _ => some e | _ => none)

/-- **Waking**: the machine state the session's events replay to, under the profile it was spawned with. -/
def wake (C : Core) (s : Session) : C.State := replay C s.profile (eventsOf s.log)

/-- A delivery: the session with one event more in its log. -/
def deliver (s : Session) (e : SEvent) : Session := { s with log := s.log ++ [Entry.ev e none] }

/-- An input event: a delivery from the commissioner or a follow-up (an observer's is not one). -/
def inputEvent : SEvent → Prop
  | .deliver ch _ => ch ≠ .observer
  | _ => False

instance (e : SEvent) : Decidable (inputEvent e) := by
  cases e <;> simp only [inputEvent] <;> infer_instance

/-- **Settled**: the log holds the run's end (`Outcome.outcomeOf`), which is what `--recover` refuses on (`recoverEnded`). -/
def settled (log : List Entry) : Bool := (outcomeOf log).isSome

theorem filterMap_some_list : ∀ (x : List SEvent), List.filterMap (fun y => some y) x = x
  | [] => rfl
  | a :: as => by simp only [List.filterMap_cons, filterMap_some_list as]

/-! ## 1. Waking is the fold -/

/-- **A journaled core's wake is the fold of its log, and a crash before it changes nothing** (`recover_eq`). -/
theorem wake_is_fold (C : Core) (L : LogPort) (s : Session) :
    wake (journaled C) s = wake C s ∧
      wake C ⟨s.profile, (L.read (L.crash (logAll L (eventsOf s.log)))).map (fun e => Entry.ev e none)⟩ = wake C s :=
  ⟨journaled_replay C s.profile (eventsOf s.log), by
    simp only [wake, eventsOf, List.filterMap_map, Function.comp_def, filterMap_some_list]
    exact recover_eq L C s.profile (eventsOf s.log)⟩

/-! ## 2. Append-only -/

/-- **A delivery keeps the whole old log as a prefix of the new one**, adds one event, and leaves the profile alone. -/
theorem deliver_prefix (s : Session) (e : SEvent) :
    s.log <+: (deliver s e).log ∧ (deliver s e).log = s.log ++ [Entry.ev e none] ∧
      (deliver s e).profile = s.profile :=
  ⟨List.prefix_append _ _, rfl, rfl⟩

/-! ## 3. Waking after a delivery is one step from waking before -/

/-- **Waking after a delivery is the machine's step of the wake before it**, with its effects. -/
theorem wake_deliver (C : Core) (s : Session) (e : SEvent) :
    wake C (deliver s e) = (C.step s.profile (wake C s) e).1 ∧
      (wake C (deliver s e), (C.step s.profile (wake C s) e).2) = C.step s.profile (wake C s) e := by
  have h : wake C (deliver s e) = (C.step s.profile (wake C s) e).1 := by
    simp only [wake, deliver, eventsOf, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, replay,
      List.foldl_append]
    rfl
  exact ⟨h, h ▸ rfl⟩

/-! ## 4. A delivery reopens a settled session -/

/-- **What is delivered after the end does not change the end**: the journal still records the one outcome it recorded
(`Outcome.finalize_once`), so the delivered log has exactly one end — the settled session's — and nothing before the event
is rewritten: the session goes on. -/
theorem delivery_reopens (log : List Entry) (e : SEvent) :
    outcomeOf (log ++ [Entry.ev e none]) = outcomeOf log ∧ log <+: log ++ [Entry.ev e none] := by
  refine ⟨?_, List.prefix_append _ _⟩
  induction log with
  | nil => rfl
  | cons x xs ih =>
    show outcomeOf (x :: (xs ++ [Entry.ev e none])) = outcomeOf (x :: xs)
    match x with
    | .ev y src => exact ih
    | .put n t => exact ih
    | .header t => exact ih
    | .record k jj =>
      simp only [outcomeOf, List.findSome?_cons]
      split
      · rfl
      · exact ih

/-! ## 5. Nothing is lost by hibernating -/

/-- **Two sessions with the same profile and the same log wake to the same state.** -/
theorem wake_determined (C : Core) (s t : Session) (hp : s.profile = t.profile) (hl : s.log = t.log) : wake C s = wake C t := by
  have h : eventsOf s.log = eventsOf t.log := by rw [hl]
  rw [wake, wake, hp, h]

/-! ## Not vacuous: a settled journal, an input event, a reopened log (each witness carries `endReads`) -/

/-- The journal's end reads: `Outcome.outcomeOf_record`'s own hypothesis. -/
def endReads (o : Outcome) : Prop := Lean.Json.parse o.toJson.compress = .ok o.toJson

/-- A well-formed profile (the shape `Turn.witnessProfile` has). -/
def witnessProfile : Profile where
  id := 0
  reg := ⟨fun _ => true, fun _ _ => true⟩
  rules := []
  route := 0
  limits := { window := 1000, reserve := 100, admitCap := 250, followCap := 8, budget := 1000, spendCap := 1001, turnsPerMin := 0, quotaPerHour := 0 }
  memoryScope := 0
  kids := []
  gateRounds := 0

/-- The journal whose run ended (one event, then the `done` record), its session, and an input event. -/
def witnessJournal : List Entry := [Entry.ev (.deliver .owner ⟨1, .ref 0 3⟩) none, record (.done [])]
def witnessSession : Session := ⟨witnessProfile, witnessJournal⟩
def witnessInput : SEvent := .deliver .peer ⟨2, .ref 1 1⟩

theorem witnessProfile_wf : witnessProfile.Wf := by simp [Profile.Wf, witnessProfile]

/-- A settled journal exists (given that its end reads). -/
theorem witness_settled (h : endReads (.done [])) : settled witnessJournal := by
  show (outcomeOf [record (Outcome.done [])]).isSome = true
  rw [outcomeOf_record (.done []) rfl h []]
  rfl

theorem witness_input : inputEvent witnessInput := by decide

/-- The reopened session: still one end, its history a prefix, one message longer, and one step on when woken. -/
theorem witness_reopened (h : endReads (.done [])) :
    settled witnessJournal ∧ inputEvent witnessInput ∧
      outcomeOf (witnessJournal ++ [Entry.ev witnessInput none]) = outcomeOf witnessJournal ∧
      witnessJournal <+: witnessJournal ++ [Entry.ev witnessInput none] ∧
      (deliver witnessSession witnessInput).log = witnessSession.log ++ [Entry.ev witnessInput none] ∧
      wake turnCore (deliver witnessSession witnessInput) =
        (turnCore.step witnessProfile (wake turnCore witnessSession) witnessInput).1 :=
  ⟨witness_settled h, witness_input, (delivery_reopens witnessJournal witnessInput).1,
    (delivery_reopens witnessJournal witnessInput).2, rfl, (wake_deliver turnCore witnessSession witnessInput).1⟩

end LungSpec.Session
