import LungSpec.Host
import LungSpec.Outcome
import LeanJson.Compat
/-! # A task is one session: the context, hibernated and resumed (decision 0030)

The process that ran a round ends; the session is the agent's context, hibernated. Its **hibernation image is the journal**,
and a session carries the profile it was **spawned** with, never one re-read from disk (0030). What this file proves about
that, and nothing else:

* **`wake_is_fold`** rules out a second image: a wake is the fold of the log, and for a journaled core exactly what recovery
  computes after a crash. **`deliver_prefix`** rules out an edit of history: a delivery keeps the whole old log as a prefix,
  adds one event, and leaves the profile alone. **`wake_deliver`** rules out a wake that starts afresh: it is one step of the
  machine on the delivered event. **`wake_determined`** rules out a wake that loses or adds anything by hibernating.
* **One notion of the run's end** (`runEnded`, `runEnded_eq_foldl`, `runEnded_eq_isSome`):
  `log.foldl (fun a x => sticky a (mark x)) false`, where `mark x := (outcomeOf [x]).isSome` and `sticky` is a `Bool` or that
  is `true` once it is `true`. It is *exactly* `(outcomeOf log).isSome`, and no entry after the end takes it back
  (`runEnded_ev`, `runEnded_round`, `runEnded_put`, `runEnded_header`, `runEnded_deliver`).
* **Two ends** (0030). A **round end** is one round's "done": a record of its own kind (`roundKind`), carrying an outcome's
  payload, which `outcomeOf` never reads (`round_end_ignored`) and which `mark` therefore answers `false` for
  (`mark_roundRecord`). A **run end** is the task's end, a record of kind `"outcome"` whose payload reads (`mark`).
* **The phase** is a scan of the log (`phase`, `scan`, `step`), not a re-reading of it: the run's end dominates, a round end's
  record closes the round, an input event reopens it, and a text, a header or an observer's delivery leaves it as it was.
  **`phase_runEnded_iff`** says the phase is the run's end exactly when `runEnded` is, so the two cannot disagree, and
  `acceptable_iff` puts the phase and `acceptable` (both `runEnded`) in one statement; `runEnded_not_acceptable` is the run
  end refusing a delivery.
* **`round_deliver`** rules out the dead end (`Outcome.recoverEnded`): a session at a round end takes an input event and its
  `phase` is `running` after it. **`run_end_keeps`** rules out a run-ended session going on: a delivery never reopens it.
  **`observer_keeps`** rules out a delivery that is not an input event changing the phase.
* **Non-vacuity**: a log at a round end (`roundSession_phase`), one that accepts an input event (`witness_round_accepts`), the
  reopened session (`witness_round`), an observer's delivery on it (`witness_observer_keeps`), and a run-ended session that
  accepts nothing and stays ended (`witness_run`).

What is **not** proved here: that a request after a wake extends the previous one byte for byte (0002:
`Stored.render_prefix_stable`), nor that the interpreter wakes under the spawn's profile (`CoreMain.recover` re-reads it). The
witnesses that need a run end's record to READ take that as a hypothesis, `endReads` (`Outcome.outcomeOf_record`'s own
hypothesis, which the toolchain's JSON text functions leave unproved); the round-end witnesses need none. -/
namespace LungSpec.Session
open LungSpec LungSpec.System LungSpec.Outcome
open VbmWork (Outcome)   -- the vocabulary package's typed outcome (decision 0037)

/-- The phase of a session: no end yet, a round end (the agent's "done" for one round), or the run's end (the task's,
which `--recover` refuses on). -/
inductive Phase where
  | running | roundEnded | runEnded
  deriving DecidableEq, Repr

/-- A session: the profile it was spawned with, and its log (the journal's records). -/
structure Session where
  profile : Profile
  log : List Entry

/-- An input event, as a `Bool`: a delivery from the commissioner or a follow-up. An observer's asks for nothing, and no other
event is a delivery. -/
def isInput : SEvent → Bool
  | .deliver ch _ => ch != .observer
  | _ => false

/-- The `Prop` form of `isInput` (what `acceptable` states). -/
def inputEvent (e : SEvent) : Prop := isInput e = true

instance (e : SEvent) : Decidable (inputEvent e) := by unfold inputEvent; infer_instance

/-- **The events a log holds**, in order: what a wake replays. -/
def eventsOf (log : List Entry) : List SEvent := log.filterMap (fun e => match e with | .ev v _ => some v | _ => none)

/-- **Waking**: the state the session's events replay to, under the profile it was spawned with. -/
def wake (C : Core) (s : Session) : C.State := replay C s.profile (eventsOf s.log)

/-- A delivery: the session with one event more in its log. -/
def deliver (s : Session) (e : SEvent) : Session := { s with log := s.log ++ [Entry.ev e none] }

/-! ## The two ends -/

/-- **A round end's kind**: not the run's (`"outcome"`), which `Outcome.outcomeOf` reads. -/
def roundKind : String := "roundEnd"

/-- **A round end**: one round's "done", the payload an outcome has, under a kind that is not the run's end. -/
def roundRecord (o : Outcome) : Entry := Entry.record roundKind (LeanJson.Compat.Json.compress (Outcome.toJson o))

/-- `Bool` or, sticky: once `true`, `true`. -/
def sticky : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

/-- **A record's own reading**: is this one entry, alone, the run's end? The run's end is a record `outcomeOf` reads, so a
malformed `"outcome"` record is *not* the end (`Outcome.outcomeOf` requires the payload to parse). -/
def mark (x : Entry) : Bool := (outcomeOf [x]).isSome

/-- The sticky fold over a log, from a mark already carried. -/
def runEndedFrom : Bool → List Entry → Bool
  | a, [] => a
  | a, x :: xs => runEndedFrom (sticky a (mark x)) xs

/-- **The run has ended**: an entry of the log is the run's end (`mark`), which no later entry undoes. -/
def runEnded (log : List Entry) : Bool := runEndedFrom false log

theorem sticky_false (b : Bool) : sticky false b = b := rfl
theorem sticky_true (b : Bool) : sticky true b = true := rfl
theorem sticky_false_right (a : Bool) : sticky a false = a := by cases a <;> rfl
theorem sticky_assoc (a b c : Bool) : sticky (sticky a b) c = sticky a (sticky b c) := by cases a <;> cases b <;> rfl
theorem sticky_true_iff (a b : Bool) : sticky a b = true ↔ (a = true ∨ b = true) := by cases a <;> simp [sticky]

theorem mark_ev (v : SEvent) (src : Option String) : mark (Entry.ev v src) = false := rfl
theorem mark_put (h : Nat) (t : String) : mark (Entry.put h t) = false := rfl
theorem mark_header (t : String) : mark (Entry.header t) = false := rfl
theorem mark_record_outcome (j : String) :
    mark (Entry.record "outcome" j) = ((LeanJson.Compat.Json.parse j).toOption.bind decode).isSome := by
  simp only [mark, outcomeOf, List.findSome?_cons, List.findSome?_nil]
  cases (LeanJson.Compat.Json.parse j).toOption.bind decode <;> rfl
theorem mark_record_ne {k : String} (h : k ≠ "outcome") (j : String) : mark (Entry.record k j) = false := by
  simp only [mark, outcomeOf, List.findSome?_cons, List.findSome?_nil]
  split <;> simp_all
theorem roundKind_ne_outcome : roundKind ≠ "outcome" := by decide

/-- **A round end is not the run's end**: `mark` answers `false` for it. -/
theorem mark_roundRecord (o : Outcome) : mark (roundRecord o) = false := mark_record_ne roundKind_ne_outcome _

/-- **`outcomeOf`'s answer for a log with one more entry in front** is the sticky one of that entry's mark and the rest's: the
fold and `outcomeOf` are the same reader, entry by entry. -/
theorem mark_cons (x : Entry) (xs : List Entry) :
    (outcomeOf (x :: xs)).isSome = sticky (mark x) (outcomeOf xs).isSome := by
  cases x with
  | ev v s => simp only [mark, outcomeOf, List.findSome?_cons, sticky]; rfl
  | put h t => simp only [mark, outcomeOf, List.findSome?_cons, sticky]; rfl
  | header t => simp only [mark, outcomeOf, List.findSome?_cons, sticky]; rfl
  | record k j =>
    simp only [mark, outcomeOf, List.findSome?_cons, sticky]
    split <;> simp_all

theorem runEndedFrom_sticky (b : Bool) : ∀ (xs : List Entry), runEndedFrom b xs = sticky b (runEnded xs)
  | [] => by cases b <;> rfl
  | x :: xs => by
    show runEndedFrom (sticky b (mark x)) xs = sticky b (runEndedFrom (mark x) xs)
    rw [runEndedFrom_sticky (sticky b (mark x)) xs, runEndedFrom_sticky (mark x) xs, sticky_assoc]

theorem runEnded_cons (x : Entry) (xs : List Entry) : runEnded (x :: xs) = sticky (mark x) (runEnded xs) := by
  show runEndedFrom (mark x) xs = sticky (mark x) (runEnded xs)
  rw [runEndedFrom_sticky]

theorem runEndedFrom_append (a : Bool) : ∀ (xs ys : List Entry), runEndedFrom a (xs ++ ys) = runEndedFrom (runEndedFrom a xs) ys
  | [], _ => rfl
  | x :: xs, ys => runEndedFrom_append (sticky a (mark x)) xs ys

theorem runEnded_snoc (log : List Entry) (x : Entry) : runEnded (log ++ [x]) = sticky (runEnded log) (mark x) := by
  show runEndedFrom false (log ++ [x]) = _
  rw [runEndedFrom_append, runEndedFrom_sticky, runEnded]
  rfl

/-- **`runEnded` is the sticky fold**: the structural scan is `List.foldl` over the same step, so the reader of a log is one
fold, written either way. -/
theorem runEndedFrom_foldl (b : Bool) : ∀ (xs : List Entry),
    runEndedFrom b xs = xs.foldl (fun a x => sticky a (mark x)) b
  | [] => rfl
  | x :: xs => by
    show runEndedFrom (sticky b (mark x)) xs = List.foldl (fun a x => sticky a (mark x)) (sticky b (mark x)) xs
    rw [runEndedFrom_foldl]

theorem runEnded_eq_foldl (log : List Entry) : runEnded log = log.foldl (fun a x => sticky a (mark x)) false :=
  runEndedFrom_foldl false log

theorem runEnded_nil : runEnded [] = false := rfl

/-- **The one notion of the run's end**: `runEnded` is `outcomeOf`'s answer, carried stickily over the log. -/
theorem runEnded_eq_isSome : ∀ (log : List Entry), runEnded log = (outcomeOf log).isSome
  | [] => rfl
  | x :: xs => by rw [runEnded_cons, runEnded_eq_isSome xs, mark_cons]

/-- **An event leaves the run's end as it was**: it neither ends the run nor reopens its end. -/
theorem runEnded_ev (log : List Entry) (v : SEvent) (src : Option String) :
    runEnded (log ++ [Entry.ev v src]) = runEnded log := by
  rw [runEnded_snoc, mark_ev, sticky_false_right]

/-- **A round end leaves the run's end as it was**: a round end is not the run's end, wherever it is recorded. -/
theorem runEnded_round (log : List Entry) (o : Outcome) : runEnded (log ++ [roundRecord o]) = runEnded log := by
  rw [runEnded_snoc, mark_roundRecord, sticky_false_right]

/-- **A stored text leaves the run's end as it was.** -/
theorem runEnded_put (log : List Entry) (h : Nat) (t : String) : runEnded (log ++ [Entry.put h t]) = runEnded log := by
  rw [runEnded_snoc, mark_put, sticky_false_right]

/-- **A header leaves the run's end as it was.** -/
theorem runEnded_header (log : List Entry) (t : String) : runEnded (log ++ [Entry.header t]) = runEnded log := by
  rw [runEnded_snoc, mark_header, sticky_false_right]

/-- **A delivery never ends or reopens the run.** -/
theorem runEnded_deliver (s : Session) (e : SEvent) : runEnded (deliver s e).log = runEnded s.log :=
  runEnded_ev s.log e none

/-- **A session accepts a delivery** when the event is an input event and its log holds no run end (`runEnded`, the same
notion the phase is: `acceptable_iff`). -/
def acceptable (s : Session) (e : SEvent) : Prop := inputEvent e ∧ runEnded s.log = false


/-- **A run-ended session accepts nothing**, which is `--recover` refusing to resume it. -/
theorem runEnded_not_acceptable (s : Session) (e : SEvent) (h : runEnded s.log = true) : Not (acceptable s e) := by
  intro ha
  exact absurd h (by rw [ha.2]; exact Bool.noConfusion)

/-- **`outcomeOf` ignores a round end**: a round end's record is of another kind than the run's. -/
theorem round_end_ignored (log : List Entry) (o : Outcome) : outcomeOf (log ++ [roundRecord o]) = outcomeOf log := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    show outcomeOf (x :: (xs ++ [roundRecord o])) = outcomeOf (x :: xs)
    match x with
    | .ev y src => exact ih
    | .put n t => exact ih
    | .header t => exact ih
    | .record k jj =>
      simp only [outcomeOf, List.findSome?_cons]
      split
      · rfl
      · exact ih

/-! ## The phase: a scan of the log -/

/-- **One entry's effect on a phase.** The run's end dominates: from `runEnded`, no entry moves it. From `running` or
`roundEnded`: a record whose payload reads as `outcomeOf`'s run end ends the run; else, from `running`, a round end's record
closes the round and any other record leaves it `running`, and from `roundEnded` any record leaves the round closed (a record
of another kind neither opens nor closes it); an event that is an input event reopens the round (from `roundEnded` it becomes
`running`, and from `running` it stays `running`); and any other entry (a text, a header, an observer's event) leaves the phase
standing. Total, and every equation below is `rfl`. -/
def step : Phase → Entry → Phase
  | .runEnded, _ => .runEnded
  | .running, x => match x with
    | .record k j => if mark (Entry.record k j) then .runEnded else if k == roundKind then .roundEnded else .running
    | _ => .running
  | .roundEnded, x => match x with
    | .record k j => if mark (Entry.record k j) then .runEnded else .roundEnded
    | .ev v _ => if isInput v then .running else .roundEnded
    | _ => .roundEnded

/-- The scan of a log from a phase: structural recursion on the log, one `step` per entry. -/
def scan : Phase → List Entry → Phase
  | m, [] => m
  | m, x :: xs => scan (step m x) xs

/-- **The phase of a log**, scanned from `running`. -/
def phase (log : List Entry) : Phase := scan .running log

theorem step_runEnded (x : Entry) : step .runEnded x = .runEnded := rfl
theorem step_running_ev (v : SEvent) (src : Option String) : step .running (Entry.ev v src) = .running := rfl
theorem step_running_put (h : Nat) (t : String) : step .running (Entry.put h t) = .running := rfl
theorem step_running_header (t : String) : step .running (Entry.header t) = .running := rfl
theorem step_round_put (h : Nat) (t : String) : step .roundEnded (Entry.put h t) = .roundEnded := rfl
theorem step_round_header (t : String) : step .roundEnded (Entry.header t) = .roundEnded := rfl
theorem step_round_ev (v : SEvent) (src : Option String) :
    step .roundEnded (Entry.ev v src) = (if isInput v then .running else .roundEnded) := rfl
theorem step_running_record (k : String) (j : String) :
    step .running (Entry.record k j) =
      (if mark (Entry.record k j) then .runEnded else if k == roundKind then .roundEnded else .running) := rfl
theorem step_round_record (k : String) (j : String) :
    step .roundEnded (Entry.record k j) = (if mark (Entry.record k j) then .runEnded else .roundEnded) := rfl

theorem step_round_ev_input (v : SEvent) (src : Option String) (h : isInput v = true) :
    step .roundEnded (Entry.ev v src) = .running := by rw [step_round_ev, h]; rfl
theorem step_round_ev_quiet (v : SEvent) (src : Option String) (h : isInput v = false) :
    step .roundEnded (Entry.ev v src) = .roundEnded := by rw [step_round_ev, h]; rfl

/-- A round end's record from `running` closes the round (its mark is never `true`: `mark_roundRecord`). -/
theorem step_running_roundRecord (o : Outcome) :
    step .running (roundRecord o) = (if mark (roundRecord o) then .runEnded else .roundEnded) := by
  show (if mark (roundRecord o) then Phase.runEnded else if roundKind == roundKind then Phase.roundEnded else Phase.running) = _
  rfl
/-- A round end's record from `roundEnded` leaves the round closed. -/
theorem step_round_roundRecord (o : Outcome) :
    step .roundEnded (roundRecord o) = (if mark (roundRecord o) then .runEnded else .roundEnded) := rfl

/-- **The steps of a log concatenate**: the scan of `xs ++ ys` is the scan of `ys` from the scan of `xs`. -/
theorem scan_append (m : Phase) : ∀ (xs ys : List Entry), scan m (xs ++ ys) = scan (scan m xs) ys
  | [], _ => rfl
  | x :: xs, ys => scan_append (step m x) xs ys

/-- **A delivery is one step**: the phase after it is the `step` of the phase before it on the delivered event. -/
theorem phase_deliver (s : Session) (e : SEvent) : phase (deliver s e).log = step (phase s.log) (Entry.ev e none) := by
  show phase (s.log ++ [Entry.ev e none]) = step (phase s.log) (Entry.ev e none)
  rw [phase]
  rw [scan_append]
  rfl

/-- **The phase of a log with one entry more** is one `step` further. -/
theorem phase_snoc (log : List Entry) (x : Entry) : phase (log ++ [x]) = step (phase log) x := by
  rw [phase, scan_append]
  rfl

/-- **The run's end is never lost by the scan.** -/
theorem scan_runEnded_any : ∀ (xs : List Entry), scan .runEnded xs = .runEnded
  | [] => rfl
  | x :: xs => by rw [scan, step_runEnded]; exact scan_runEnded_any xs

/-- **A step ends the run exactly when the phase was the run's end or the entry is the run's end.** -/
theorem step_runEnded_iff (m : Phase) (x : Entry) : step m x = .runEnded ↔ (m = .runEnded ∨ mark x = true) := by
  cases m with
  | runEnded => simp [step_runEnded]
  | running =>
    cases x with
    | ev v src => rw [step_running_ev]; simp [mark_ev]
    | put h t => rw [step_running_put]; simp [mark_put]
    | header t => rw [step_running_header]; simp [mark_header]
    | record k j =>
      rw [step_running_record]
      cases hm : mark (Entry.record k j) with
      | true => simp
      | false =>
        cases hk : k == roundKind with
        | true => simp
        | false => simp
  | roundEnded =>
    cases x with
    | ev v src => rw [step_round_ev]; cases h : isInput v <;> simp [mark_ev]
    | put h t => rw [step_round_put]; simp [mark_put]
    | header t => rw [step_round_header]; simp [mark_header]
    | record k j =>
      rw [step_round_record]
      cases hm : mark (Entry.record k j) <;> simp

/-- **The scan ends the run exactly when it started there or the log holds the run's end.** -/
theorem scan_runEnded_iff (m : Phase) : ∀ (log : List Entry), scan m log = .runEnded ↔ (m = .runEnded ∨ runEnded log = true)
  | [] => by rw [scan, runEnded_nil]; simp
  | x :: xs => by
    rw [scan, scan_runEnded_iff (step m x) xs, step_runEnded_iff, runEnded_cons, sticky_true_iff]
    constructor
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (rfl | h | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- **The phase is the run's end exactly when the run has ended** (`runEnded`, the same notion `acceptable` uses): a phase is
`runEnded` only for a record `outcomeOf` reads, so no bookkeeping record and no round end can claim it. -/
theorem phase_runEnded_iff (log : List Entry) : phase log = .runEnded ↔ runEnded log = true := by
  rw [phase, scan_runEnded_iff]
  constructor
  · rintro (h | h)
    · cases h
    · exact h
  · exact Or.inr

/-- **The run's end and the phase agree the other way**: a log holds no run end exactly when its phase is not the run's
end (so `acceptable`'s `runEnded` test and the phase are one test). -/
theorem runEnded_false_iff (log : List Entry) : runEnded log = false ↔ phase log ≠ .runEnded := by
  constructor
  · intro h hp
    have ht : runEnded log = true := (phase_runEnded_iff log).mp hp
    rw [ht] at h
    exact absurd h (by decide)
  · intro h
    cases hr : runEnded log with
    | false => rfl
    | true => exact absurd ((phase_runEnded_iff log).mpr hr) h

/-- **`acceptable` and the phase agree about the run**: a session takes a delivery exactly when the delivery is an input event
and its phase is not the run's end. The two notions of the end cannot disagree. -/
theorem acceptable_iff (s : Session) (e : SEvent) :
    acceptable s e ↔ (inputEvent e ∧ phase s.log ≠ .runEnded) := by
  unfold acceptable
  rw [runEnded_false_iff]

/-- **A round end behind a run that has not ended closes the round** (from `running` or `roundEnded`, either way). -/
theorem phase_round (log : List Entry) (o : Outcome) (h : runEnded log = false) :
    phase (log ++ [roundRecord o]) = .roundEnded := by
  rw [phase_snoc]
  cases hp : phase log with
  | runEnded => rw [phase_runEnded_iff] at hp; rw [hp] at h; exact absurd h (by decide)
  | running => rw [step_running_roundRecord, mark_roundRecord]; rfl
  | roundEnded => rw [step_round_roundRecord, mark_roundRecord]; rfl

/-! ## The delivery theorems, about `phase` itself -/

/-- **The reopened session**: a session at a round end takes an input event and its `phase` is `running` after it (no dead end
at a round end). -/
theorem round_deliver (s : Session) (e : SEvent) (he : inputEvent e) (hr : phase s.log = .roundEnded) :
    phase (deliver s e).log = .running := by
  rw [phase_deliver, hr]
  exact step_round_ev_input e none he

/-- **A delivery never reopens the run's end**: a run-ended session stays `runEnded` after any event. -/
theorem run_end_keeps (s : Session) (e : SEvent) (hr : phase s.log = .runEnded) :
    phase (deliver s e).log = .runEnded := by
  rw [phase_deliver, hr]
  exact step_runEnded _

/-- **A delivery that is not an input event changes nothing**: it leaves the `phase` as it was, from any phase. -/
theorem observer_keeps (s : Session) (e : SEvent) (he : Not (inputEvent e)) :
    phase (deliver s e).log = phase s.log := by
  have hb : isInput e = false := by
    cases hi : isInput e with
    | false => rfl
    | true => exact absurd hi he
  rw [phase_deliver]
  cases hr : phase s.log with
  | runEnded => exact step_runEnded _
  | running => rw [step_running_ev]
  | roundEnded => rw [step_round_ev_quiet e none hb]

/-! ## Waking is the fold; a delivery is append-only -/

theorem filterMap_some_id : ∀ (x : List SEvent), List.filterMap (fun y => some y) x = x
  | [] => rfl
  | a :: as => by simp only [List.filterMap_cons, filterMap_some_id as]

/-- **A journaled core's wake is the fold of its log, and a crash before it changes nothing** (`recover_eq`): there is no
second image. -/
theorem wake_is_fold (C : Core) (L : LogPort) (s : Session) :
    wake (journaled C) s = wake C s ∧
      wake C ⟨s.profile, (L.read (L.crash (logAll L (eventsOf s.log)))).map (fun e => Entry.ev e none)⟩ = wake C s :=
  ⟨journaled_replay C s.profile (eventsOf s.log), by
    simp only [wake, eventsOf, List.filterMap_map, Function.comp_def, filterMap_some_id]
    exact recover_eq L C s.profile (eventsOf s.log)⟩

/-- **A delivery keeps the whole old log as a prefix of the new one**, adds one event, and leaves the profile alone. -/
theorem deliver_prefix (s : Session) (e : SEvent) :
    s.log <+: (deliver s e).log ∧ (deliver s e).log = s.log ++ [Entry.ev e none] ∧
      (deliver s e).profile = s.profile :=
  ⟨List.prefix_append _ _, rfl, rfl⟩

/-- **Waking after a delivery is the machine's step of the wake before it**, with its effects: a wake starts from what was
hibernated, not afresh. -/
theorem wake_deliver (C : Core) (s : Session) (e : SEvent) :
    wake C (deliver s e) = (C.step s.profile (wake C s) e).1 ∧
      (wake C (deliver s e), (C.step s.profile (wake C s) e).2) = C.step s.profile (wake C s) e := by
  have h : wake C (deliver s e) = (C.step s.profile (wake C s) e).1 := by
    simp only [wake, deliver, eventsOf, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, replay,
      List.foldl_append]
    rfl
  exact ⟨h, h ▸ rfl⟩

/-- **Two sessions with the same profile and the same log wake to the same state**: hibernating loses and adds nothing. -/
theorem wake_determined (C : Core) (s t : Session) (hp : s.profile = t.profile) (hl : s.log = t.log) : wake C s = wake C t := by
  have h : eventsOf s.log = eventsOf t.log := by rw [hl]
  rw [wake, wake, hp, h]

/-! ## Not vacuous: a session at a round end, an observer's delivery, a run-ended one -/

/-- A well-formed profile (the shape `Turn.witnessProfile` has). -/
def witnessProfile : Profile :=
  ⟨0, { known := fun _ => true, valid := fun _ _ => true }, [], 0, ⟨1000, 100, 250, 8, 1000, 1001, 0, 0⟩, 0, [], 0, 0⟩

theorem witnessProfile_wf : witnessProfile.Wf := by simp [Profile.Wf, witnessProfile]

def witnessInput : SEvent := .deliver .peer ⟨1, .ref 0 3⟩
def witnessObserver : SEvent := .deliver .observer ⟨1, .ref 0 3⟩
def roundSession : Session := ⟨witnessProfile, [roundRecord (.done [])]⟩
def runSession (o : Outcome) : Session := ⟨witnessProfile, [Outcome.record o]⟩

theorem witness_input : inputEvent witnessInput := by decide
theorem witness_observer : Not (inputEvent witnessObserver) := by decide

/-- The journal's end reads: `Outcome.outcomeOf_record`'s own hypothesis, which this Lean does not prove (the toolchain's JSON
text functions). The witnesses below that need a run end's record to read take it as a hypothesis; none of the round-end ones
does. -/
def endReads (o : Outcome) : Prop := LeanJson.Compat.Json.parse o.toJson.compress = .ok o.toJson

/-- **A well-formed outcome whose record reads leaves the mark of the run's end**: `outcomeOf [Outcome.record o] = some o`, by
`Outcome.decode_toJson`. -/
theorem mark_outcome_record {o : Outcome} (hok : o.ok = true) (hp : endReads o) : mark (Outcome.record o) = true := by
  unfold mark
  rw [outcomeOf_record o hok hp []]
  rfl

theorem scan_single_of_mark (x : Entry) (h : mark x = true) : scan .running [x] = .runEnded := by
  show step .running x = .runEnded
  exact (step_runEnded_iff _ _).mpr (Or.inr h)

/-- **A log at a round end**: one round end's record, and the phase is `roundEnded` (no hypothesis). -/
theorem roundSession_phase : phase roundSession.log = .roundEnded := phase_round [] _ rfl

/-- **A run-ended session's phase**: one run end's record that reads. -/
theorem runSession_phase (o : Outcome) (hok : o.ok = true) (hp : endReads o) : phase (runSession o).log = .runEnded := by
  show scan .running [Outcome.record o] = .runEnded
  exact scan_single_of_mark _ (mark_outcome_record hok hp)

/-- **(c) A non-input delivery changes nothing**: an observer's, on a session at a round end. -/
theorem witness_observer_keeps : phase (deliver roundSession witnessObserver).log = .roundEnded := by
  rw [observer_keeps roundSession witnessObserver witness_observer, roundSession_phase]

/-- **(a) The reopened session**, needing no hypothesis: a log at a round end, an input event, `phase` of the delivered log
`running`, and a wake that is the wake before it with that event more. -/
theorem witness_round (C : Core) :
    phase roundSession.log = .roundEnded ∧ inputEvent witnessInput ∧
      phase (deliver roundSession witnessInput).log = .running ∧
      wake C (deliver roundSession witnessInput) = (C.step witnessProfile (wake C roundSession) witnessInput).1 :=
  ⟨roundSession_phase, witness_input, round_deliver roundSession witnessInput witness_input roundSession_phase,
    (wake_deliver C roundSession witnessInput).1⟩

/-- **The round-ended session is not refused**: `acceptable` holds for an input event, because the run has not ended. -/
theorem witness_round_accepts : acceptable roundSession witnessInput := by
  refine ⟨witness_input, ?_⟩
  apply Bool.not_eq_true _ |>.mp
  intro h
  exact absurd (phase_runEnded_iff _ |>.mpr h) (by rw [roundSession_phase]; exact Phase.noConfusion)

/-- **(b) The run-ended session, kept so**: `phase` `runEnded`, accepting no input (two hypotheses: a well-formed outcome whose
record reads), and still `runEnded` after a delivery. -/
theorem witness_run (o : Outcome) (hok : o.ok = true) (hp : endReads o) :
    phase (runSession o).log = .runEnded ∧ Not (acceptable (runSession o) witnessInput) ∧
      phase (deliver (runSession o) witnessInput).log = .runEnded :=
  ⟨runSession_phase o hok hp,
   runEnded_not_acceptable _ witnessInput ((phase_runEnded_iff _).mp (runSession_phase o hok hp)),
   run_end_keeps _ _ (runSession_phase o hok hp)⟩

/-- Concrete non-vacuity: `mark_record_ne` with `roundKind ≠ "outcome"`. -/
theorem witness_mark_record_ne :
    roundKind ≠ "outcome" ∧ mark (Entry.record roundKind "{}") = false :=
  ⟨roundKind_ne_outcome, mark_record_ne roundKind_ne_outcome "{}"⟩

/-- Concrete non-vacuity: `step_round_ev_quiet` on `witnessObserver`. -/
theorem witness_step_round_ev_quiet :
    isInput witnessObserver = false ∧ step .roundEnded (Entry.ev witnessObserver none) = .roundEnded :=
  ⟨rfl, step_round_ev_quiet witnessObserver none rfl⟩

/-- Concrete non-vacuity: `round_deliver` without a `Core` parameter. -/
theorem witness_round_deliver :
    phase roundSession.log = .roundEnded ∧ inputEvent witnessInput ∧
      phase (deliver roundSession witnessInput).log = .running :=
  ⟨roundSession_phase, witness_input, round_deliver roundSession witnessInput witness_input roundSession_phase⟩

/-- Concrete non-vacuity: `wake_determined` on `roundSession`. -/
theorem witness_wake_determined (C : Core) :
    roundSession.profile = roundSession.profile ∧ roundSession.log = roundSession.log ∧
      wake C roundSession = wake C roundSession :=
  ⟨rfl, rfl, wake_determined C roundSession roundSession rfl rfl⟩

/-- Concrete non-vacuity: `witness_run` instantiated at the concrete outcome `.done []` (needing only `endReads`). -/
theorem witness_run_done (hp : endReads (.done [])) :
    (Outcome.done []).ok = true ∧ phase (runSession (.done [])).log = .runEnded ∧
      Not (acceptable (runSession (.done [])) witnessInput) ∧
      phase (deliver (runSession (.done [])) witnessInput).log = .runEnded :=
  ⟨rfl, witness_run (.done []) rfl hp⟩

/-- Concrete non-vacuity: `step_round_ev_input` on `witnessInput`. -/
theorem witness_step_round_ev_input :
    isInput witnessInput = true ∧ step .roundEnded (Entry.ev witnessInput none) = .running :=
  ⟨rfl, step_round_ev_input witnessInput none rfl⟩

/-- Concrete non-vacuity: `runEnded_false_iff` and `phase_runEnded_iff` on `roundSession.log`. -/
theorem witness_runEnded_false_round :
    runEnded roundSession.log = false ∧ phase roundSession.log ≠ .runEnded :=
  ⟨by rw [runEnded_false_iff, roundSession_phase]; exact Phase.noConfusion,
   by rw [roundSession_phase]; exact Phase.noConfusion⟩

/-- Concrete non-vacuity: `acceptable_iff` on `roundSession` with `witnessInput` and `witnessObserver`. -/
theorem witness_acceptable_round :
    (inputEvent witnessInput ∧ phase roundSession.log ≠ .runEnded) ∧
      Not (acceptable roundSession witnessObserver) := by
  refine ⟨⟨witness_input, witness_runEnded_false_round.2⟩, fun ha => ?_⟩
  exact witness_observer ha.1

/-- Concrete non-vacuity: `scan_single_of_mark` at `Outcome.record (.done [])` (needing only `endReads`). -/
theorem witness_scan_single_of_mark (hp : endReads (.done [])) :
    mark (Outcome.record (.done [])) = true ∧ scan .running [Outcome.record (.done [])] = .runEnded :=
  let hm := mark_outcome_record (o := .done []) rfl hp
  ⟨hm, scan_single_of_mark _ hm⟩

/-- Concrete non-vacuity: `sticky_true_iff` in both disjuncts. -/
theorem witness_sticky_true :
    sticky true false = true ∧ sticky false true = true ∧ sticky false false = false := by
  decide

end LungSpec.Session
