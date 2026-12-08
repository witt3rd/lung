import LungSpec.Judge
import LungSpec.ImpactCard
import LungSpec.Outcome

/-! # LungSpec.MemoryMeasure: recall precision Tally, per-note NoteTally, and evidence-gated reviewTrigger (slice 12b, decision 0076; unwired)

Pure, unwired specification for `I-12` (slice 12b, decision `0076`, `docs/studies/memory-integration/redesign.md` §5.7,
`docs/memory-rollout.md` §5.3):
- **Recall precision `Tally`**: counts over `memory.recall_judged` and `memory.helped` records:
  `injected`, `injectedHelped`, `injectedNotHelped`, `injectedUnsettled`, `skippedHelped`, and `skipped`.
  Theorems: `tally_partition` (injected = helped + notHelped + unsettled; total = injected + skipped),
  `tally_append` (additivity over run lists), and `tally_nil`.
- **Per-note recall accounting (`NoteTally`, `noteAccounting`)**: counts per active note grouped by
  `(project, className)` from `memory.recall_judged`, `memory.helped`, and `lung.outcome`:
  `considered`, `recalled`, `used` (confidently `helped` or typed `landed` outcome), and `failedAfterInject`
  (injected recall followed by `blocked` or `harmful` typed outcome).
  Theorems: `noteAccounting_append`, `noteAccounting_mono`, and `noteAccounting_zero_seed`.
- **Evidence-gated review (`ReviewFloors`, `ReviewTrigger`, `reviewTrigger`, `reviewCard?`)**:
  pure function over `(considered, recalled, used, failedAfterInject)` against owner-configured evidence floors
  (data, never hardcoded, never a calendar day count or wall-clock age), raising a 7-part `DecisionCard`
  ("rewrite its cue, merge, or delete") when:
  1. `considered ≥ minConsideredForNeverRecalled` and `recalled = 0` (`neverRecalled`),
  2. `recalled ≥ minRecalledForIgnored` and `used = 0` (`recalledIgnored`), or
  3. `failedAfterInject ≥ minFailedAfterInject` (`failedAfterInject`).
  Zero floors are refused (`reviewTrigger_zero_floor_refused`), and monotonicity holds as evidence grows.

Unwired: nothing in `impl/` imports this module yet. Pure: no I/O, no clock, no float, no numeric cap.
-/

namespace LungSpec.MemoryMeasure

open LungSpec
open LungSpec.ImpactCard (DecisionCard SilenceDefault mkCard?)

/-! ## Recall precision Tally (redesign §5.7) -/

/-- One recall candidate's outcome joining `memory.recall_judged` with `memory.helped`. -/
structure RecallEvent where
  injected : Bool
  helped : Judge.Judgment
  deriving DecidableEq, Repr

/-- Aggregate recall precision counts over `RecallEvent`s (no ratios or thresholds compared to constants). -/
structure Tally where
  injected : Nat := 0
  injectedHelped : Nat := 0
  injectedNotHelped : Nat := 0
  injectedUnsettled : Nat := 0
  skippedHelped : Nat := 0
  skipped : Nat := 0
  deriving DecidableEq, Repr

def Tally.empty : Tally := {}

def Tally.add (a b : Tally) : Tally :=
  { injected := a.injected + b.injected
  , injectedHelped := a.injectedHelped + b.injectedHelped
  , injectedNotHelped := a.injectedNotHelped + b.injectedNotHelped
  , injectedUnsettled := a.injectedUnsettled + b.injectedUnsettled
  , skippedHelped := a.skippedHelped + b.skippedHelped
  , skipped := a.skipped + b.skipped }

def tallyOne (th : Judge.Thresholds) (e : RecallEvent) : Tally :=
  if e.injected then
    match e.helped with
    | .failed => { injected := 1, injectedUnsettled := 1 }
    | .answer p =>
      match th.tri p with
      | .yes => { injected := 1, injectedHelped := 1 }
      | .no => { injected := 1, injectedNotHelped := 1 }
      | .unsettled => { injected := 1, injectedUnsettled := 1 }
  else
    match e.helped with
    | .answer p =>
      match th.tri p with
      | .yes => { skipped := 1, skippedHelped := 1 }
      | _ => { skipped := 1 }
    | .failed => { skipped := 1 }

/-- Compute the recall precision `Tally` over a list of `RecallEvent`s. -/
def tally (th : Judge.Thresholds) : List RecallEvent → Tally
  | [] => Tally.empty
  | e :: es => Tally.add (tallyOne th e) (tally th es)

theorem tally_nil (th : Judge.Thresholds) : tally th [] = Tally.empty := rfl

private theorem tallyOne_partition (th : Judge.Thresholds) (e : RecallEvent) :
    let t := tallyOne th e
    t.injected = t.injectedHelped + t.injectedNotHelped + t.injectedUnsettled ∧
    t.skippedHelped ≤ t.skipped ∧
    t.injected + t.skipped = 1 := by
  unfold tallyOne
  cases e.injected
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases e.helped with
    | failed => simp
    | answer p =>
      cases ht : th.tri p <;> simp [ht]
  · simp only [↓reduceIte]
    cases e.helped with
    | failed => simp
    | answer p =>
      cases ht : th.tri p <;> simp [ht]

/-- **Partition**: `injected` splits exactly into `injectedHelped + injectedNotHelped + injectedUnsettled`,
`skippedHelped ≤ skipped`, and `injected + skipped = es.length`. -/
theorem tally_partition (th : Judge.Thresholds) (es : List RecallEvent) :
    let t := tally th es
    t.injected = t.injectedHelped + t.injectedNotHelped + t.injectedUnsettled ∧
    t.skippedHelped ≤ t.skipped ∧
    t.injected + t.skipped = es.length := by
  induction es with
  | nil => simp [tally, Tally.empty]
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := tallyOne_partition th e
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [tally, Tally.add, List.length_cons]
    omega

/-- **Additivity**: `tally` over appended event lists equals `Tally.add` of the parts. -/
theorem tally_append (th : Judge.Thresholds) (xs ys : List RecallEvent) :
    tally th (xs ++ ys) = Tally.add (tally th xs) (tally th ys) := by
  induction xs with
  | nil =>
    simp [tally, Tally.empty, Tally.add]
  | cons x xs ih =>
    simp only [List.cons_append, tally, ih, Tally.add]
    congr 1 <;> omega

/-! ## Per-note recall accounting (`NoteTally`, `noteAccounting`) -/

/-- Scope key for per-note accounting: `(noteId, project, className)`. -/
structure NoteKey where
  noteId : String
  project : String
  className : String
  deriving DecidableEq, Repr

/-- Typed run fate relevant to per-note accounting (`lung.outcome`). -/
inductive RunFate where
  | landed
  | blockedOrHarmful
  | other
  deriving DecidableEq, Repr

/-- Classify a `VbmWork.Outcome` into `RunFate` (`done`/`doneWithAssumptions` → `landed`, `blocked` → `blockedOrHarmful`). -/
def RunFate.ofOutcome : VbmWork.Outcome → RunFate
  | .done _ | .doneWithAssumptions _ _ => .landed
  | .blocked _ _ _ => .blockedOrHarmful
  | .needsClarification _ _ _ => .other

/-- One joined observation of a note in a judged recall event. -/
structure NoteRecallObs where
  key : NoteKey
  considered : Bool
  injected : Bool
  helped : Judge.Judgment
  fate : RunFate
  deriving DecidableEq, Repr

/-- Per-note recall accounting counters (`docs/memory-rollout.md` §5.3). -/
structure NoteTally where
  considered : Nat := 0
  recalled : Nat := 0
  used : Nat := 0
  failedAfterInject : Nat := 0
  deriving DecidableEq, Repr

def NoteTally.empty : NoteTally := {}

def NoteTally.add (a b : NoteTally) : NoteTally :=
  { considered := a.considered + b.considered
  , recalled := a.recalled + b.recalled
  , used := a.used + b.used
  , failedAfterInject := a.failedAfterInject + b.failedAfterInject }

def NoteTally.le (a b : NoteTally) : Prop :=
  a.considered ≤ b.considered ∧
  a.recalled ≤ b.recalled ∧
  a.used ≤ b.used ∧
  a.failedAfterInject ≤ b.failedAfterInject

private def isHelpedYes (th : Judge.Thresholds) : Judge.Judgment → Bool
  | .answer p => th.tri p == .yes
  | .failed => false

def noteObsTally (th : Judge.Thresholds) (o : NoteRecallObs) : NoteTally :=
  let c := if o.considered then 1 else 0
  let r := if o.injected then 1 else 0
  let u := if o.injected && (isHelpedYes th o.helped || o.fate == .landed) then 1 else 0
  let f := if o.injected && o.fate == .blockedOrHarmful then 1 else 0
  { considered := c, recalled := r, used := u, failedAfterInject := f }

/-- **Per-note accounting** for `(key)` over a list of `NoteRecallObs`.
A seed run starts with `[]`, giving the zeroed initial row (`noteAccounting_zero_seed`). -/
def noteAccounting (th : Judge.Thresholds) (k : NoteKey) : List NoteRecallObs → NoteTally
  | [] => NoteTally.empty
  | o :: os =>
    if o.key == k then
      NoteTally.add (noteObsTally th o) (noteAccounting th k os)
    else
      noteAccounting th k os

/-- **Seed zero row**: before any recall, a note's accounting row is zeroed (`0, 0, 0, 0`). -/
theorem noteAccounting_zero_seed (th : Judge.Thresholds) (k : NoteKey) :
    noteAccounting th k [] = NoteTally.empty := rfl

/-- **Additivity**: `noteAccounting` over appended observation lists equals `NoteTally.add` of the parts. -/
theorem noteAccounting_append (th : Judge.Thresholds) (k : NoteKey) (xs ys : List NoteRecallObs) :
    noteAccounting th k (xs ++ ys) = NoteTally.add (noteAccounting th k xs) (noteAccounting th k ys) := by
  induction xs with
  | nil => simp [noteAccounting, NoteTally.empty, NoteTally.add]
  | cons x xs ih =>
    simp only [List.cons_append, noteAccounting, ih]
    split
    · simp only [NoteTally.add]
      congr 1 <;> omega
    · rfl

/-- **Monotonicity**: appending more observations never decreases any counter in `NoteTally`. -/
theorem noteAccounting_mono (th : Judge.Thresholds) (k : NoteKey) (xs ys : List NoteRecallObs) :
    NoteTally.le (noteAccounting th k xs) (noteAccounting th k (xs ++ ys)) := by
  rw [noteAccounting_append]
  refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-! ## Evidence-gated review triggers (never a calendar) -/

/-- Owner-configured evidence floors for raising a note review `DecisionCard` (data, never hardcoded). -/
structure ReviewFloors where
  minConsideredForNeverRecalled : Nat
  minRecalledForIgnored : Nat
  minFailedAfterInject : Nat
  silenceDefault : SilenceDefault := .wait
  reminderSchedule : String := "owner-cadence"
  deriving DecidableEq, Repr

/-- Typed refusal when owner-configured `ReviewFloors` contain a zero floor. -/
inductive ReviewRefusal where
  | zeroFloor
  deriving DecidableEq, Repr



/-- Why a note was flagged for owner review (`rewrite its cue, merge, or delete`). -/
inductive ReviewReason where
  | neverRecalled
  | recalledIgnored
  | failedAfterInject
  deriving DecidableEq, Repr

def ReviewReason.label : ReviewReason → String
  | .neverRecalled => "never_recalled"
  | .recalledIgnored => "recalled_ignored"
  | .failedAfterInject => "failed_after_inject"

/-- Pure evidence-gated review trigger over `NoteTally` and owner-configured `ReviewFloors`
(never a calendar day count or wall-clock age). -/
def reviewTrigger (floors : ReviewFloors) (nt : NoteTally) : Except ReviewRefusal (Option ReviewReason) :=
  if floors.minConsideredForNeverRecalled == 0 ||
     floors.minRecalledForIgnored == 0 ||
     floors.minFailedAfterInject == 0 then
    .error .zeroFloor
  else if floors.minFailedAfterInject ≤ nt.failedAfterInject then
    .ok (some .failedAfterInject)
  else if floors.minRecalledForIgnored ≤ nt.recalled && nt.used == 0 then
    .ok (some .recalledIgnored)
  else if floors.minConsideredForNeverRecalled ≤ nt.considered && nt.recalled == 0 then
    .ok (some .neverRecalled)
  else
    .ok none

/-- **Zero floors refused**: any zero evidence floor fails closed with `.error .zeroFloor`. -/
theorem reviewTrigger_zero_floor_refused (floors : ReviewFloors) (nt : NoteTally)
    (hz : floors.minConsideredForNeverRecalled = 0 ∨
          floors.minRecalledForIgnored = 0 ∨
          floors.minFailedAfterInject = 0) :
    reviewTrigger floors nt = .error .zeroFloor := by
  unfold reviewTrigger
  rcases hz with h | h | h <;> simp [h]

/-- **Seed note never triggers**: a freshly seeded note (`NoteTally.empty`) never triggers review
when floors are positive. -/
theorem reviewTrigger_empty_none (floors : ReviewFloors)
    (h1 : 0 < floors.minConsideredForNeverRecalled)
    (h2 : 0 < floors.minRecalledForIgnored)
    (h3 : 0 < floors.minFailedAfterInject) :
    reviewTrigger floors NoteTally.empty = .ok none := by
  unfold reviewTrigger NoteTally.empty
  have c1 : floors.minConsideredForNeverRecalled ≠ 0 := Nat.ne_of_gt h1
  have c2 : floors.minRecalledForIgnored ≠ 0 := Nat.ne_of_gt h2
  have c3 : floors.minFailedAfterInject ≠ 0 := Nat.ne_of_gt h3
  have n1 : ¬ floors.minFailedAfterInject ≤ 0 := by omega
  have n2 : ¬ floors.minRecalledForIgnored ≤ 0 := by omega
  have n3 : ¬ floors.minConsideredForNeverRecalled ≤ 0 := by omega
  simp [c1, c2, c3, n1, n2, n3]

/-- **Failed-after-inject monotonicity**: once `failedAfterInject` meets the floor, adding more observations
keeps `reviewTrigger` firing with `.failedAfterInject`. -/
theorem reviewTrigger_failed_mono (floors : ReviewFloors) (a b : NoteTally)
    (h1 : 0 < floors.minConsideredForNeverRecalled)
    (h2 : 0 < floors.minRecalledForIgnored)
    (h3 : 0 < floors.minFailedAfterInject)
    (hle : a.failedAfterInject ≤ b.failedAfterInject)
    (hf : floors.minFailedAfterInject ≤ a.failedAfterInject) :
    reviewTrigger floors b = .ok (some .failedAfterInject) := by
  unfold reviewTrigger
  have c1 : floors.minConsideredForNeverRecalled ≠ 0 := Nat.ne_of_gt h1
  have c2 : floors.minRecalledForIgnored ≠ 0 := Nat.ne_of_gt h2
  have c3 : floors.minFailedAfterInject ≠ 0 := Nat.ne_of_gt h3
  have hb : floors.minFailedAfterInject ≤ b.failedAfterInject := Nat.le_trans hf hle
  simp [c1, c2, c3, hb]

/-- Build a 7-part `DecisionCard` ("rewrite its cue, merge, or delete") when `reviewTrigger` fires. -/
def reviewCard? (floors : ReviewFloors) (k : NoteKey) (nt : NoteTally) : Option DecisionCard :=
  match reviewTrigger floors nt with
  | .ok (some rsn) =>
    let decisionId := "memory-review:" ++ k.project ++ ":" ++ k.className ++ ":" ++ k.noteId ++ ":" ++ rsn.label
    let question :=
      "Memory note '" ++ k.noteId ++ "' (" ++ k.project ++ "/" ++ k.className ++ ") triggered review (" ++
        rsn.label ++ "): rewrite its cue, merge, or delete?"
    let whyText :=
      "Evidence counts: considered=" ++ toString nt.considered ++
        ", recalled=" ++ toString nt.recalled ++
        ", used=" ++ toString nt.used ++
        ", failedAfterInject=" ++ toString nt.failedAfterInject ++ "."
    let opts : List ImpactCard.CardOption :=
      [ { optionId := "rewrite_cue", label := "Rewrite its cue", costSummary := "updates staged cue"
        , reversibility := .undoable, isRecommended := true, isSmallest := true }
      , { optionId := "merge", label := "Merge with related note", costSummary := "consolidates bank"
        , reversibility := .undoable }
      , { optionId := "delete", label := "Delete / revoke note", costSummary := "stops future recall"
        , reversibility := .undoable }
      , { optionId := "decline_and_park", label := "Decline and park", costSummary := "no change"
        , reversibility := .undoable, isDecline := true } ]
    let sched := if ImpactKey.isNonEmpty floors.reminderSchedule then floors.reminderSchedule else "owner-cadence" 
    mkCard? decisionId .proposed question .floorCommitment whyText
      "Keeping an ignored or misleading note adds judge latency or steers future runs poorly."
      opts { silenceDefault := floors.silenceDefault, reminderSchedule := sched }
      { allowAcceptAsProposed := true, allowChooseOther := true, allowSayNo := true, allowLineActions := false }
      [decisionId]
  | _ => none

/-- **Silence never approves**: any `reviewCard?` built has `silenceDefault ≠ .accept`. -/
theorem reviewCard_silence_never_accept (floors : ReviewFloors) (k : NoteKey) (nt : NoteTally)
    (card : DecisionCard) (_h : reviewCard? floors k nt = some card) :
    card.silenceRule.silenceDefault.toOutcome ≠ .accept := by
  exact ImpactCard.silence_never_accept card.silenceRule.silenceDefault

/-! ## Non-vacuity witnesses -/

private def sampleTh : Judge.Thresholds := Judge.Thresholds.default

private def sampleRecallEvents : List RecallEvent :=
  [ { injected := true, helped := .answer 850 }
  , { injected := true, helped := .answer 100 }
  , { injected := true, helped := .failed }
  , { injected := false, helped := .answer 900 }
  , { injected := false, helped := .answer 200 } ]

/-- Witness for `tally_partition` and `tally_append`. -/
example :
    let t := tally sampleTh sampleRecallEvents
    t.injected = 3 ∧ t.injectedHelped = 1 ∧ t.injectedNotHelped = 1 ∧ t.injectedUnsettled = 1 ∧
    t.skipped = 2 ∧ t.skippedHelped = 1 ∧
    tally sampleTh (sampleRecallEvents ++ sampleRecallEvents) = Tally.add t t := by
  decide

private def sampleKey : NoteKey := ⟨"note-1", "proj-a", "engineer"⟩
private def sampleFloors : ReviewFloors :=
  { minConsideredForNeverRecalled := 3, minRecalledForIgnored := 2, minFailedAfterInject := 1 }

/-- Witness for `noteAccounting`, `reviewTrigger` (all three trigger reasons + none + zero-floor refusal),
and `reviewCard?` constructing a valid 7-part `DecisionCard`. -/
example :
    let obs : List NoteRecallObs :=
      [ { key := sampleKey, considered := true, injected := false, helped := .failed, fate := .other }
      , { key := sampleKey, considered := true, injected := true, helped := .answer 100, fate := .blockedOrHarmful } ]
    let nt := noteAccounting sampleTh sampleKey obs
    nt = { considered := 2, recalled := 1, used := 0, failedAfterInject := 1 } ∧
    reviewTrigger sampleFloors nt = .ok (some .failedAfterInject) ∧
    reviewTrigger sampleFloors { considered := 5, recalled := 2, used := 0, failedAfterInject := 0 } =
      .ok (some .recalledIgnored) ∧
    reviewTrigger sampleFloors { considered := 3, recalled := 0, used := 0, failedAfterInject := 0 } =
      .ok (some .neverRecalled) ∧
    reviewTrigger sampleFloors NoteTally.empty = .ok none ∧
    reviewTrigger { sampleFloors with minFailedAfterInject := 0 } nt = .error .zeroFloor ∧
    (reviewCard? sampleFloors sampleKey nt).isSome = true := by
  refine ⟨by decide, by rfl, by rfl, by rfl, by rfl, by rfl, ?_⟩
  simp [reviewCard?, reviewTrigger, sampleFloors, sampleKey, noteAccounting, noteObsTally,
    isHelpedYes, NoteTally.add, NoteTally.empty, sampleTh, Judge.Thresholds.default,
    Judge.Thresholds.tri, mkCard?, ImpactCard.DecisionCard.Valid, ImpactKey.isNonEmpty,
    ImpactCard.CardOption.Valid]

end LungSpec.MemoryMeasure
