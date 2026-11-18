import Lean.Data.Json
import LungSpec.Scoreboard
import LungSpec.Charter
/-! # LungSpec.Strategy: the model of a project's strategy, its coverage, and the scorecard derived from it (decision 0059), **unwired**

A scorecard of floors and targets is the observable half of a project's strategy. This module states the other half as typed data and derives the scorecard from it: a tree of GOALS (weights are the owner's data),
MEASURES (a metric, which way is better, a KIND, the goals it serves, an optional target), and first-class ASSUMPTIONS and OPEN QUESTIONS (each with an owner and what would settle it). Nothing imports it; no
`impl/` uses it. Generic: no project, host, person or vendor is named. Types are reused, never redefined: `Scoreboard.Direction`, `Scoreboard.Floor`, `Scoreboard.Reading`, `Scoreboard.progress`; the Charter's
`firstDup` and its `Except` equality are reused too (the strategy's own `Goal` carries a weight and a parent, so it is its own type).

* `decode` reads a JSON strategy (`goals`, `measures`, `assumptions`, `questions`; an absent list is empty; a measure's `direction` is `higher` or `lower`, its `kind` `outcome`, `leading` or `guard`) and then
  checks it, in this order: a duplicate goal id (`duplicateGoal`), a parent that is no goal (`unknownParent`), a parent cycle (`parentCycle`), a measure serving an unknown goal (`unknownGoal`), an assumption or
  question with an empty owner (`emptyOwner`) or an empty `settledBy` (`emptySettledBy`): principle 10, an uncertainty with no owner or no way to settle it is refused. Each refusal names the id.
* `covered` (fuel = the goal count, structural): a LEAF goal is covered iff some measure serves it; an INNER goal iff a measure serves it or every child is covered. `Covered` is the same rule as an inductive
  proposition, and `covered_sound` shows the function never says more than the rule. `children` and `descendants` (by fuel) walk the tree.
* `findings` (principles 1 and 9): `uncoveredGoal`, `orphanMeasure` (serves no goal of the strategy), `noOutcome` (a goal with measures and none an outcome), `proxyWithoutGuard` (a leading measure and no guard).
* `derive` is the projection: one `Row` per measure (metric, serves, kind, direction, floor, now, target, progress). `progress` is `Scoreboard.progress` when the measure has a target and a floor and a reading
  exist, else 0 (total, like the scoreboard's).

Proved, each beside a non-vacuity witness: `decode_refuses_missing_key`, `decode_refuses_duplicate_goal`, `decode_refuses_unknown_parent`, `decode_refuses_parent_cycle`, `decode_refuses_unknown_goal`,
`decode_refuses_empty_owner`, `decode_refuses_empty_settled_by`, and, the other way, `decode_ok_valid` (an accepted strategy has unique goal ids, known parents, rooted goals, known serves and owned notes);
`children_mem_descendants`; `covered_sound`, `covered_of_measure_serves`, `findings_uncovered_complete`, `findings_uncovered_sound`, `findings_orphan_iff`, `findings_no_outcome_iff`,
`findings_proxy_iff`, `no_findings_when_complete`; `derive_one_row_per_measure`, `derive_serves_known`, `derive_serves_known_of_decode`, `derive_monotone_in_measures`, `derive_deterministic`,
`derive_progress_bounds`, `derive_progress_needs_target`.

Not proved: that fuel = the goal count suffices for a deep tree (a too-small fuel only reports a goal uncovered: it fails closed); that a reading is true; the choice of weights (the owner's). -/
namespace LungSpec.Strategy
open Lean

/-! ## The model -/

/-- One goal: a weight (the owner's data) and an optional parent (a goal refines into sub-goals). -/
structure Goal where
  /-- Its id, unique within a strategy. -/
  id : String
  /-- What it says, carried and never read by code. -/
  text : String
  /-- Its weight, the owner's data. -/
  weight : Nat
  /-- The goal it refines, if any. -/
  parent : Option String
  deriving DecidableEq, Repr

/-- The kind of a measure: what the goal is really about, a cheap early predictor of it, or a counter-metric a proxy must not be bought at the expense of. -/
inductive Kind where
  | outcome
  | leading
  | guard
  deriving DecidableEq, Repr

/-- A measure: a metric, which way is better, its kind, the goals it serves and its target, if it has one. -/
structure Measure where
  /-- The metric's name. -/
  metric : String
  /-- Which way is better (the scoreboard's). -/
  direction : Scoreboard.Direction
  /-- Its kind. -/
  kind : Kind
  /-- The ids of the goals it serves. -/
  serves : List String
  /-- Where the owner wants it to be, if anywhere. -/
  target : Option Nat
  deriving DecidableEq, Repr

/-- An assumption or an open question: what it says, who owns it, what would settle it. -/
structure Note where
  /-- Its id. -/
  id : String
  /-- What it says, carried and never read by code. -/
  text : String
  /-- Who owns it. -/
  owner : String
  /-- What would settle it. -/
  settledBy : String
  deriving DecidableEq, Repr

/-- A strategy: goals, measures, assumptions and open questions. -/
structure Strategy where
  goals : List Goal
  measures : List Measure
  assumptions : List Note
  questions : List Note
  deriving DecidableEq, Repr

/-- Why a decoding was refused; each names the key or the id. -/
inductive Refusal where
  /-- A required key is absent. -/
  | missing (key : String)
  /-- A key holds a value of the wrong type. -/
  | wrongType (key : String)
  /-- A key holds a string that names no direction or kind. -/
  | unknownValue (key : String)
  /-- A goal id appears twice. -/
  | duplicateGoal (id : String)
  /-- A goal's parent is no goal (goal, parent). -/
  | unknownParent (id parent : String)
  /-- A goal's parent chain never reaches a root. -/
  | parentCycle (id : String)
  /-- A measure serves a goal that does not exist (metric, goal). -/
  | unknownGoal (metric goal : String)
  /-- An assumption or a question has no owner. -/
  | emptyOwner (id : String)
  /-- An assumption or a question has no way to settle it. -/
  | emptySettledBy (id : String)
  deriving DecidableEq, Repr

/-! ## Decoding -/

/-- A required string. -/
def reqStr (pre : String) (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.str s) => .ok s
  | .ok _ => .error (.wrongType (pre ++ k))

/-- A required natural number. -/
def reqNat (pre : String) (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType (pre ++ k))

/-- An optional string: absent or null is none. -/
def optStr (pre : String) (j : Json) (k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error (.wrongType (pre ++ k))

/-- An optional natural number: absent or null is none. -/
def optNat (pre : String) (j : Json) (k : String) : Except Refusal (Option Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error (.wrongType (pre ++ k))

/-- The direction a name stands for. -/
def directionOfName : String → Option Scoreboard.Direction
  | "higher" => some .higher
  | "lower" => some .lower
  | _ => none

/-- The kind a name stands for. -/
def kindOfName : String → Option Kind
  | "outcome" => some .outcome
  | "leading" => some .leading
  | "guard" => some .guard
  | _ => none

/-- Decode every element of a list, stopping at the first refusal. -/
def decodeList {α : Type} (f : Json → Except Refusal α) : List Json → Except Refusal (List α)
  | [] => .ok []
  | x :: r => match f x with
    | .error e => .error e
    | .ok a => match decodeList f r with
      | .error e => .error e
      | .ok l => .ok (a :: l)

/-- A list of strings. -/
def strOfJson (key : String) : Json → Except Refusal String
  | .str s => .ok s
  | _ => .error (.wrongType key)

/-- An optional array under a key: absent means empty. -/
def arrOf {α : Type} (j : Json) (k : String) (f : Json → Except Refusal α) : Except Refusal (List α) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok (.arr xs) => decodeList f xs.toList
  | .ok _ => .error (.wrongType k)

/-- One goal. -/
def goalOf (g : Json) : Except Refusal Goal :=
  match reqStr "goals." g "id" with
  | .error e => .error e
  | .ok i => match reqStr "goals." g "text" with
    | .error e => .error e
    | .ok t => match reqNat "goals." g "weight" with
      | .error e => .error e
      | .ok w => match optStr "goals." g "parent" with
        | .error e => .error e
        | .ok p => .ok ⟨i, t, w, p⟩

/-- One measure. -/
def measureOf (m : Json) : Except Refusal Measure :=
  match reqStr "measures." m "metric" with
  | .error e => .error e
  | .ok name => match reqStr "measures." m "direction" with
    | .error e => .error e
    | .ok d => match directionOfName d with
      | none => .error (.unknownValue "measures.direction")
      | some dir => match reqStr "measures." m "kind" with
        | .error e => .error e
        | .ok k => match kindOfName k with
          | none => .error (.unknownValue "measures.kind")
          | some kind => match arrOf m "serves" (strOfJson "measures.serves") with
            | .error e => .error e
            | .ok sv => match optNat "measures." m "target" with
              | .error e => .error e
              | .ok t => .ok ⟨name, dir, kind, sv, t⟩

/-- One assumption or question. -/
def noteOf (n : Json) : Except Refusal Note :=
  match reqStr "notes." n "id" with
  | .error e => .error e
  | .ok i => match reqStr "notes." n "text" with
    | .error e => .error e
    | .ok t => match reqStr "notes." n "owner" with
      | .error e => .error e
      | .ok o => match reqStr "notes." n "settledBy" with
        | .error e => .error e
        | .ok s => .ok ⟨i, t, o, s⟩

/-- The syntactic phase: every key read and typed. -/
def parse (j : Json) : Except Refusal Strategy :=
  match arrOf j "goals" goalOf with
  | .error e => .error e
  | .ok gs => match arrOf j "measures" measureOf with
    | .error e => .error e
    | .ok ms => match arrOf j "assumptions" noteOf with
      | .error e => .error e
      | .ok a => match arrOf j "questions" noteOf with
        | .error e => .error e
        | .ok q => .ok ⟨gs, ms, a, q⟩

/-- Does the strategy have a goal with this id? -/
def hasGoal (gs : List Goal) (id : String) : Bool := gs.any (·.id == id)

/-- Does the parent chain of `id` reach a root within `fuel` steps? (A chain through unique ids of `n` goals needs at most `n`.) -/
def rooted (gs : List Goal) : Nat → String → Bool
  | 0, _ => false
  | n + 1, i => match gs.find? (·.id == i) with
    | none => false
    | some g => match g.parent with
      | none => true
      | some p => rooted gs n p

/-- A goal id that appears twice. -/
def checkDup (s : Strategy) : Option Refusal := (Charter.firstDup (s.goals.map (·.id))).map Refusal.duplicateGoal

/-- The first goal whose parent is no goal. -/
def checkParent (s : Strategy) : Option Refusal :=
  s.goals.findSome? fun g => match g.parent with
    | none => none
    | some p => if hasGoal s.goals p then none else some (.unknownParent g.id p)

/-- The first goal whose parent chain does not reach a root. -/
def checkCycle (s : Strategy) : Option Refusal :=
  (s.goals.find? fun g => !rooted s.goals s.goals.length g.id).map fun g => Refusal.parentCycle g.id

/-- The first measure that serves a goal that does not exist. -/
def checkServes (s : Strategy) : Option Refusal :=
  s.measures.findSome? fun m => m.serves.findSome? fun x =>
    if hasGoal s.goals x then none else some (.unknownGoal m.metric x)

/-- The assumptions and the questions. -/
def notes (s : Strategy) : List Note := s.assumptions ++ s.questions

/-- The first note with no owner. -/
def checkOwners (s : Strategy) : Option Refusal :=
  (notes s).findSome? fun n => if n.owner = "" then some (.emptyOwner n.id) else none

/-- The first note with no way to settle it. -/
def checkSettled (s : Strategy) : Option Refusal :=
  (notes s).findSome? fun n => if n.settledBy = "" then some (.emptySettledBy n.id) else none

/-- The first refusal, in the order of the header. -/
def firstRefusal (s : Strategy) : Option Refusal :=
  match checkDup s with
  | some r => some r
  | none => match checkParent s with
    | some r => some r
    | none => match checkCycle s with
      | some r => some r
      | none => match checkServes s with
        | some r => some r
        | none => match checkOwners s with
          | some r => some r
          | none => checkSettled s

/-- A strategy that passes every check, or the refusal. -/
def validate (s : Strategy) : Except Refusal Strategy :=
  match firstRefusal s with
  | some r => .error r
  | none => .ok s

/-- A strategy from JSON, or the typed refusal naming the key or the id. -/
def decode (j : Json) : Except Refusal Strategy :=
  match parse j with
  | .error e => .error e
  | .ok s => validate s

/-! ### What the checks say -/

theorem checkDup_none_iff (s : Strategy) : checkDup s = none ↔ (s.goals.map (·.id)).Nodup := by
  have key : ∀ l : List String, Charter.firstDup l = none ↔ l.Nodup := by
    intro l
    induction l with
    | nil => simp [Charter.firstDup]
    | cons x xs ih =>
      unfold Charter.firstDup
      by_cases hx : x ∈ xs
      · simp [hx]
      · simp [hx, ih]
  unfold checkDup
  rw [Option.map_eq_none_iff]
  exact key _

theorem checkParent_none_iff (s : Strategy) :
    checkParent s = none ↔ ∀ g ∈ s.goals, ∀ p, g.parent = some p → hasGoal s.goals p = true := by
  unfold checkParent
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h g hg p hp
    have := h g hg
    by_cases hh : hasGoal s.goals p = true
    · exact hh
    · simp [hp, hh] at this
  · intro h g hg
    cases hp : g.parent with
    | none => simp
    | some p => simp [h g hg p hp]

theorem checkCycle_none_iff (s : Strategy) :
    checkCycle s = none ↔ ∀ g ∈ s.goals, rooted s.goals s.goals.length g.id = true := by
  unfold checkCycle
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp

theorem checkServes_none_iff (s : Strategy) :
    checkServes s = none ↔ ∀ m ∈ s.measures, ∀ x ∈ m.serves, hasGoal s.goals x = true := by
  unfold checkServes
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h m hm x hx
    have := List.findSome?_eq_none_iff.1 (h m hm) x hx
    by_cases hh : hasGoal s.goals x = true
    · exact hh
    · simp [hh] at this
  · intro h m hm
    rw [List.findSome?_eq_none_iff]
    intro x hx
    simp [h m hm x hx]

theorem checkOwners_none_iff (s : Strategy) : checkOwners s = none ↔ ∀ n ∈ notes s, n.owner ≠ "" := by
  unfold checkOwners
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h n hn
    have := h n hn
    intro he
    simp [he] at this
  · intro h n hn
    simp [h n hn]

theorem checkSettled_none_iff (s : Strategy) : checkSettled s = none ↔ ∀ n ∈ notes s, n.settledBy ≠ "" := by
  unfold checkSettled
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h n hn
    have := h n hn
    intro he
    simp [he] at this
  · intro h n hn
    simp [h n hn]

theorem validate_error_of (s : Strategy) (r : Refusal) (h : firstRefusal s = some r) : validate s = .error r := by
  simp [validate, h]

theorem decode_error_of (j : Json) (s : Strategy) (hp : parse j = .ok s) (r : Refusal) (h : firstRefusal s = some r) :
    decode j = .error r := by
  simp [decode, hp, validate_error_of s r h]

/-- A missing required key is refused, naming it (the first key read: a goal's `id` when `goals` has an element without one). -/
theorem decode_refuses_missing_key (j : Json) (r : Refusal) (hp : parse j = .error r) :
    decode j = .error r := by
  simp [decode, hp]

/-- **A repeated goal id is refused** (naming one of the repeated ids), when the rest parses. -/
theorem decode_refuses_duplicate_goal (j : Json) (s : Strategy) (hp : parse j = .ok s)
    (hd : ¬ (s.goals.map (·.id)).Nodup) :
    ∃ d, d ∈ s.goals.map (·.id) ∧ decode j = .error (.duplicateGoal d) := by
  have hne : checkDup s ≠ none := fun h => hd ((checkDup_none_iff s).1 h)
  cases hc : checkDup s with
  | none => exact absurd hc hne
  | some r =>
    unfold checkDup at hc
    obtain ⟨d, hd', hr⟩ := Option.map_eq_some_iff.1 hc
    subst hr
    refine ⟨d, ?_, decode_error_of j s hp _ (by simp [firstRefusal, checkDup, hd'])⟩
    revert hd'
    generalize s.goals.map (·.id) = l
    induction l with
    | nil => simp [Charter.firstDup]
    | cons x xs ih =>
      unfold Charter.firstDup
      by_cases hx : x ∈ xs
      · intro h; simp [hx] at h; subst h; simp [hx]
      · intro h; simp [hx] at h; exact List.mem_cons_of_mem _ (ih h)

/-- **A parent that is no goal is refused**, naming the goal and its parent, when the ids are unique. -/
theorem decode_refuses_unknown_parent (j : Json) (s : Strategy) (hp : parse j = .ok s)
    (hd : checkDup s = none) (g : Goal) (hg : g ∈ s.goals) (p : String) (hgp : g.parent = some p)
    (hn : hasGoal s.goals p = false) :
    ∃ g' p', g' ∈ s.goals ∧ g'.parent = some p' ∧ hasGoal s.goals p' = false ∧
      decode j = .error (.unknownParent g'.id p') := by
  have hne : checkParent s ≠ none := fun h => by
    have := (checkParent_none_iff s).1 h g hg p hgp
    simp [hn] at this
  cases hc : checkParent s with
  | none => exact absurd hc hne
  | some r =>
    have hc' := hc
    unfold checkParent at hc'
    obtain ⟨g', hg', hf⟩ := List.exists_of_findSome?_eq_some hc'
    cases hg'p : g'.parent with
    | none => simp [hg'p] at hf
    | some p' =>
      by_cases hh : hasGoal s.goals p' = true
      · simp [hg'p, hh] at hf
      · have hh' : hasGoal s.goals p' = false := by simpa using hh
        simp [hg'p, hh'] at hf
        subst hf
        exact ⟨g', p', hg', hg'p, hh', decode_error_of j s hp _ (by simp [firstRefusal, hd, hc])⟩

/-- **A parent cycle is refused**, naming a goal whose chain never reaches a root, when ids are unique and parents known. -/
theorem decode_refuses_parent_cycle (j : Json) (s : Strategy) (hp : parse j = .ok s)
    (hd : checkDup s = none) (hpar : checkParent s = none) (g : Goal) (hg : g ∈ s.goals)
    (hr : rooted s.goals s.goals.length g.id = false) :
    ∃ g', g' ∈ s.goals ∧ rooted s.goals s.goals.length g'.id = false ∧ decode j = .error (.parentCycle g'.id) := by
  have hne : checkCycle s ≠ none := fun h => by
    have := (checkCycle_none_iff s).1 h g hg
    simp [hr] at this
  cases hc : checkCycle s with
  | none => exact absurd hc hne
  | some r =>
    have hc' := hc
    unfold checkCycle at hc'
    obtain ⟨g', hg', hf⟩ := Option.map_eq_some_iff.1 hc'
    have hmem := List.mem_of_find?_eq_some hg'
    have hpred := List.find?_some hg'
    subst hf
    refine ⟨g', hmem, by simpa using hpred, decode_error_of j s hp _ (by simp [firstRefusal, hd, hpar, hc])⟩

/-- **A measure that serves an unknown goal is refused**, naming the metric and the goal. -/
theorem decode_refuses_unknown_goal (j : Json) (s : Strategy) (hp : parse j = .ok s)
    (hd : checkDup s = none) (hpar : checkParent s = none) (hcy : checkCycle s = none)
    (m : Measure) (hm : m ∈ s.measures) (x : String) (hx : x ∈ m.serves) (hn : hasGoal s.goals x = false) :
    ∃ m' x', m' ∈ s.measures ∧ x' ∈ m'.serves ∧ hasGoal s.goals x' = false ∧
      decode j = .error (.unknownGoal m'.metric x') := by
  have hne : checkServes s ≠ none := fun h => by
    have := (checkServes_none_iff s).1 h m hm x hx
    simp [hn] at this
  cases hc : checkServes s with
  | none => exact absurd hc hne
  | some r =>
    have hc' := hc
    unfold checkServes at hc'
    obtain ⟨m', hm', hf⟩ := List.exists_of_findSome?_eq_some hc'
    obtain ⟨x', hx', hf'⟩ := List.exists_of_findSome?_eq_some hf
    by_cases hh : hasGoal s.goals x' = true
    · simp [hh] at hf'
    · have hh' : hasGoal s.goals x' = false := by simpa using hh
      simp [hh'] at hf'
      subst hf'
      exact ⟨m', x', hm', hx', hh', decode_error_of j s hp _ (by simp [firstRefusal, hd, hpar, hcy, hc])⟩

/-- **An assumption or a question with no owner is refused**, naming it (principle 10). -/
theorem decode_refuses_empty_owner (j : Json) (s : Strategy) (hp : parse j = .ok s)
    (hd : checkDup s = none) (hpar : checkParent s = none) (hcy : checkCycle s = none) (hsv : checkServes s = none)
    (n : Note) (hn : n ∈ notes s) (ho : n.owner = "") :
    ∃ n', n' ∈ notes s ∧ n'.owner = "" ∧ decode j = .error (.emptyOwner n'.id) := by
  have hne : checkOwners s ≠ none := fun h => (checkOwners_none_iff s).1 h n hn ho
  cases hc : checkOwners s with
  | none => exact absurd hc hne
  | some r =>
    have hc' := hc
    unfold checkOwners at hc'
    obtain ⟨n', hn', hf⟩ := List.exists_of_findSome?_eq_some hc'
    by_cases hh : n'.owner = ""
    · simp [hh] at hf
      subst hf
      exact ⟨n', hn', hh, decode_error_of j s hp _ (by simp [firstRefusal, hd, hpar, hcy, hsv, hc])⟩
    · simp [hh] at hf

/-- **An assumption or a question with no way to settle it is refused**, naming it (principle 10). -/
theorem decode_refuses_empty_settled_by (j : Json) (s : Strategy) (hp : parse j = .ok s)
    (hd : checkDup s = none) (hpar : checkParent s = none) (hcy : checkCycle s = none) (hsv : checkServes s = none)
    (how : checkOwners s = none) (n : Note) (hn : n ∈ notes s) (hs : n.settledBy = "") :
    ∃ n', n' ∈ notes s ∧ n'.settledBy = "" ∧ decode j = .error (.emptySettledBy n'.id) := by
  have hne : checkSettled s ≠ none := fun h => (checkSettled_none_iff s).1 h n hn hs
  cases hc : checkSettled s with
  | none => exact absurd hc hne
  | some r =>
    have hc' := hc
    unfold checkSettled at hc'
    obtain ⟨n', hn', hf⟩ := List.exists_of_findSome?_eq_some hc'
    by_cases hh : n'.settledBy = ""
    · simp [hh] at hf
      subst hf
      exact ⟨n', hn', hh, decode_error_of j s hp _ (by simp [firstRefusal, hd, hpar, hcy, hsv, how, hc])⟩
    · simp [hh] at hf

/-- A strategy is valid: unique goal ids, known parents, every goal rooted, known serves, owned and settleable notes. -/
def Valid (s : Strategy) : Prop :=
  (s.goals.map (·.id)).Nodup ∧
  (∀ g ∈ s.goals, ∀ p, g.parent = some p → hasGoal s.goals p = true) ∧
  (∀ g ∈ s.goals, rooted s.goals s.goals.length g.id = true) ∧
  (∀ m ∈ s.measures, ∀ x ∈ m.serves, hasGoal s.goals x = true) ∧
  (∀ n ∈ notes s, n.owner ≠ "" ∧ n.settledBy ≠ "")

/-- **What is accepted is valid.** `decode` returns a strategy only when every check passed. -/
theorem decode_ok_valid (j : Json) (s : Strategy) (h : decode j = .ok s) : Valid s := by
  unfold decode at h
  cases hp : parse j with
  | error e => simp [hp] at h
  | ok s' =>
    simp only [hp] at h
    unfold validate at h
    cases hf : firstRefusal s' with
    | some r => simp [hf] at h
    | none =>
      simp only [hf] at h
      have hs : s' = s := by simpa using h
      subst hs
      simp only [firstRefusal] at hf
      cases h1 : checkDup s' with
      | some r => simp [h1] at hf
      | none =>
      simp only [h1] at hf
      cases h2 : checkParent s' with
      | some r => simp [h2] at hf
      | none =>
      simp only [h2] at hf
      cases h3 : checkCycle s' with
      | some r => simp [h3] at hf
      | none =>
      simp only [h3] at hf
      cases h4 : checkServes s' with
      | some r => simp [h4] at hf
      | none =>
      simp only [h4] at hf
      cases h5 : checkOwners s' with
      | some r => simp [h5] at hf
      | none =>
      simp only [h5] at hf
      exact ⟨(checkDup_none_iff _).1 h1, (checkParent_none_iff _).1 h2, (checkCycle_none_iff _).1 h3,
        (checkServes_none_iff _).1 h4,
        fun n hn => ⟨(checkOwners_none_iff _).1 h5 n hn, (checkSettled_none_iff _).1 hf n hn⟩⟩

/-! ### Witnesses for decoding -/

def gJ (i : String) (parent : Option String) : Json :=
  match parent with
  | none => Json.mkObj [("id", Json.str i), ("text", Json.str "t"), ("weight", 1)]
  | some p => Json.mkObj [("id", Json.str i), ("text", Json.str "t"), ("weight", 1), ("parent", Json.str p)]

def mJ (name : String) (kind : String) (sv : List String) : Json :=
  Json.mkObj [("metric", Json.str name), ("direction", Json.str "higher"), ("kind", Json.str kind),
    ("serves", Json.arr (sv.map Json.str).toArray), ("target", 100)]

def nJ (i owner settled : String) : Json :=
  Json.mkObj [("id", Json.str i), ("text", Json.str "t"), ("owner", Json.str owner), ("settledBy", Json.str settled)]

def sJ (gs ms as qs : List Json) : Json :=
  Json.mkObj [("goals", Json.arr gs.toArray), ("measures", Json.arr ms.toArray),
    ("assumptions", Json.arr as.toArray), ("questions", Json.arr qs.toArray)]

example : decode (Json.mkObj []) = .ok ⟨[], [], [], []⟩ := by decide +kernel
example : decode (sJ [gJ "r" none, gJ "a" (some "r")] [mJ "m" "outcome" ["a"]] [nJ "x" "me" "a study"] [nJ "y" "me" "an answer"]) =
    .ok ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩], [⟨"m", .higher, .outcome, ["a"], some 100⟩],
      [⟨"x", "t", "me", "a study"⟩], [⟨"y", "t", "me", "an answer"⟩]⟩ := by decide +kernel
example : decode (Json.mkObj [("goals", Json.arr #[Json.mkObj [("text", Json.str "t")]])]) = .error (.missing "goals.id") := by
  decide +kernel
example : decode (Json.mkObj [("goals", Json.str "x")]) = .error (.wrongType "goals") := by decide +kernel
example : decode (sJ [] [Json.mkObj [("metric", Json.str "m"), ("direction", Json.str "up"), ("kind", Json.str "guard")]] [] []) =
    .error (.unknownValue "measures.direction") := by decide +kernel
/-- The duplicate goal. -/
example : decode (sJ [gJ "a" none, gJ "b" none, gJ "a" none] [] [] []) = .error (.duplicateGoal "a") := by decide +kernel
/-- The unknown parent. -/
example : decode (sJ [gJ "a" none, gJ "b" (some "zz")] [] [] []) = .error (.unknownParent "b" "zz") := by decide +kernel
/-- The cycle: two goals each the other's parent, and a goal that is its own parent. -/
example : decode (sJ [gJ "a" (some "b"), gJ "b" (some "a")] [] [] []) = .error (.parentCycle "a") := by decide +kernel
example : decode (sJ [gJ "r" none, gJ "s" (some "s")] [] [] []) = .error (.parentCycle "s") := by decide +kernel
/-- The measure that serves an unknown goal. -/
example : decode (sJ [gJ "a" none] [mJ "m" "outcome" ["a", "nope"]] [] []) = .error (.unknownGoal "m" "nope") := by decide +kernel
/-- The note with no owner, and the one with no way to settle it (an assumption and a question). -/
example : decode (sJ [] [] [nJ "x" "" "a study"] []) = .error (.emptyOwner "x") := by decide +kernel
example : decode (sJ [] [] [] [nJ "y" "" "a study"]) = .error (.emptyOwner "y") := by decide +kernel
example : decode (sJ [] [] [nJ "x" "me" ""] []) = .error (.emptySettledBy "x") := by decide +kernel
example : decode (sJ [] [] [] [nJ "y" "me" ""]) = .error (.emptySettledBy "y") := by decide +kernel
/-- Non-vacuity of the hypotheses of the `decode_refuses_*` theorems, each on a concrete strategy. -/
example : ¬ (([⟨"a", "t", 1, none⟩, ⟨"a", "t", 1, none⟩] : List Goal).map (·.id)).Nodup := by decide +kernel
example : ∃ d, d ∈ ([⟨"a", "t", 1, none⟩, ⟨"a", "t", 1, none⟩] : List Goal).map (·.id) ∧
    decode (sJ [gJ "a" none, gJ "a" none] [] [] []) = .error (.duplicateGoal d) :=
  decode_refuses_duplicate_goal _ ⟨[⟨"a", "t", 1, none⟩, ⟨"a", "t", 1, none⟩], [], [], []⟩ (by decide +kernel) (by decide +kernel)
example : ∃ g' p', g' ∈ [(⟨"b", "t", 1, some "zz"⟩ : Goal)] ∧ g'.parent = some p' ∧
    hasGoal [(⟨"b", "t", 1, some "zz"⟩ : Goal)] p' = false ∧ decode (sJ [gJ "b" (some "zz")] [] [] []) = .error (.unknownParent g'.id p') :=
  decode_refuses_unknown_parent _ ⟨[⟨"b", "t", 1, some "zz"⟩], [], [], []⟩ (by decide +kernel) (by decide +kernel)
    ⟨"b", "t", 1, some "zz"⟩ (by decide +kernel) "zz" rfl (by decide +kernel)
example : ∃ g', g' ∈ [(⟨"s", "t", 1, some "s"⟩ : Goal)] ∧ rooted [(⟨"s", "t", 1, some "s"⟩ : Goal)] 1 g'.id = false ∧
    decode (sJ [gJ "s" (some "s")] [] [] []) = .error (.parentCycle g'.id) :=
  decode_refuses_parent_cycle _ ⟨[⟨"s", "t", 1, some "s"⟩], [], [], []⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨"s", "t", 1, some "s"⟩ (by decide +kernel) (by decide +kernel)
example : ∃ m' x', m' ∈ [(⟨"m", .higher, .outcome, ["nope"], some 100⟩ : Measure)] ∧ x' ∈ m'.serves ∧
    hasGoal [(⟨"a", "t", 1, none⟩ : Goal)] x' = false ∧ decode (sJ [gJ "a" none] [mJ "m" "outcome" ["nope"]] [] []) = .error (.unknownGoal m'.metric x') :=
  decode_refuses_unknown_goal _ ⟨[⟨"a", "t", 1, none⟩], [⟨"m", .higher, .outcome, ["nope"], some 100⟩], [], []⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨"m", .higher, .outcome, ["nope"], some 100⟩ (by decide +kernel) "nope"
    (by decide +kernel) (by decide +kernel)
example : ∃ n', n' ∈ notes ⟨[], [], [⟨"x", "t", "", "s"⟩], []⟩ ∧ n'.owner = "" ∧
    decode (sJ [] [] [nJ "x" "" "s"] []) = .error (.emptyOwner n'.id) :=
  decode_refuses_empty_owner _ ⟨[], [], [⟨"x", "t", "", "s"⟩], []⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨"x", "t", "", "s"⟩ (by decide +kernel) rfl
example : ∃ n', n' ∈ notes ⟨[], [], [], [⟨"y", "t", "o", ""⟩]⟩ ∧ n'.settledBy = "" ∧
    decode (sJ [] [] [] [nJ "y" "o" ""]) = .error (.emptySettledBy n'.id) :=
  decode_refuses_empty_settled_by _ ⟨[], [], [], [⟨"y", "t", "o", ""⟩]⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨"y", "t", "o", ""⟩ (by decide +kernel) rfl
example : decode (Json.mkObj [("goals", Json.str "x")]) = .error (.wrongType "goals") :=
  decode_refuses_missing_key _ _ (by decide +kernel)
/-- Non-vacuity of `decode_ok_valid`: a strategy that decodes. -/
example : Valid ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩], [⟨"m", .higher, .outcome, ["a"], some 100⟩], [⟨"x", "t", "me", "a study"⟩], []⟩ :=
  decode_ok_valid (sJ [gJ "r" none, gJ "a" (some "r")] [mJ "m" "outcome" ["a"]] [nJ "x" "me" "a study"] []) _ (by decide +kernel)

/-! ## The tree -/

/-- The goals whose parent is `id`. -/
def children (s : Strategy) (id : String) : List Goal := s.goals.filter fun g => g.parent == some id

/-- The ids of the goals whose parent is in the frontier. -/
def childIds (s : Strategy) (frontier : List String) : List String :=
  (s.goals.filter fun g => match g.parent with | none => false | some p => decide (p ∈ frontier)).map (·.id)

/-- The ids under a frontier, level by level, by fuel. -/
def descAux (s : Strategy) : Nat → List String → List String
  | 0, _ => []
  | n + 1, frontier => childIds s frontier ++ descAux s n (childIds s frontier)

/-- Every id below `id`, by fuel = the goal count (a chain through unique ids is no longer). -/
def descendants (s : Strategy) (id : String) : List String := descAux s s.goals.length [id]

/-- A child is a descendant. -/
theorem children_mem_descendants (s : Strategy) (id : String) (c : Goal) (hc : c ∈ children s id) :
    c.id ∈ descendants s id := by
  have hg : c ∈ s.goals := (List.mem_filter.1 hc).1
  have hp : c.parent = some id := by simpa using (List.mem_filter.1 hc).2
  have hlen : s.goals.length = (s.goals.length - 1) + 1 := by
    have := List.length_pos_of_mem hg
    omega
  unfold descendants
  rw [hlen]
  simp only [descAux, List.mem_append]
  left
  unfold childIds
  exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hg, by simp [hp]⟩, rfl⟩

example : (children ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩, ⟨"b", "t", 1, some "r"⟩], [], [], []⟩ "r").map (·.id) = ["a", "b"] := by
  decide +kernel
example : descendants ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩, ⟨"c", "t", 1, some "a"⟩], [], [], []⟩ "r" = ["a", "c"] := by
  decide +kernel
example : descendants ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩, ⟨"c", "t", 1, some "a"⟩], [], [], []⟩ "c" = [] := by
  decide +kernel
example : (⟨"a", "t", 1, some "r"⟩ : Goal) ∈ children ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩], [], [], []⟩ "r" := by decide +kernel
example : "a" ∈ descendants ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩], [], [], []⟩ "r" :=
  children_mem_descendants _ "r" ⟨"a", "t", 1, some "r"⟩ (by decide +kernel)

/-! ## Coverage -/

/-- Does some measure serve the goal? -/
def served (s : Strategy) (id : String) : Bool := s.measures.any fun m => m.serves.contains id

/-- Covered, by fuel: served, or an inner goal all of whose children are covered. A leaf is covered iff served. -/
def covered (s : Strategy) : Nat → String → Bool
  | 0, _ => false
  | n + 1, id => served s id ||
    (match children s id with
     | [] => false
     | cs => cs.all fun c => covered s n c.id)

/-- The coverage rule as a proposition: served, or an inner goal all of whose children are covered. -/
inductive Covered (s : Strategy) : String → Prop where
  | served {id : String} : served s id = true → Covered s id
  | inner {id : String} : children s id ≠ [] → (∀ c ∈ children s id, Covered s c.id) → Covered s id

/-- **The function never says more than the rule.** -/
theorem covered_sound (s : Strategy) (n : Nat) (id : String) (h : covered s n id = true) : Covered s id := by
  induction n generalizing id with
  | zero => simp [covered] at h
  | succ n ih =>
    unfold covered at h
    by_cases hs : served s id = true
    · exact .served hs
    · simp only [hs, Bool.false_or] at h
      cases hc : children s id with
      | nil => simp [hc] at h
      | cons c cs =>
        rw [hc] at h
        simp only [List.all_eq_true] at h
        refine .inner (by simp [hc]) ?_
        intro x hx
        rw [hc] at hx
        exact ih x.id (h x hx)

/-- A goal with a measure serving it is covered, given any fuel at all. -/
theorem covered_of_serves (s : Strategy) (n : Nat) (id : String) (m : Measure) (hm : m ∈ s.measures) (hx : id ∈ m.serves) :
    covered s (n + 1) id = true := by
  have : served s id = true := by
    simp only [served, List.any_eq_true]
    exact ⟨m, hm, by simpa using hx⟩
  simp [covered, this]

/-- **A goal with a measure serving it is covered** (with the strategy's own fuel). -/
theorem covered_of_measure_serves (s : Strategy) (g : Goal) (hg : g ∈ s.goals) (m : Measure) (hm : m ∈ s.measures)
    (hx : g.id ∈ m.serves) : covered s s.goals.length g.id = true := by
  have hlen : s.goals.length = (s.goals.length - 1) + 1 := by
    have := List.length_pos_of_mem hg
    omega
  rw [hlen]
  exact covered_of_serves s _ g.id m hm hx

/-! ## Findings -/

/-- A gap in the strategy, typed. -/
inductive Finding where
  /-- A goal no measure serves, and not covered through its children. -/
  | uncoveredGoal (id : String)
  /-- A measure that serves no goal of the strategy. -/
  | orphanMeasure (metric : String)
  /-- A goal with measures and none of kind outcome. -/
  | noOutcome (goal : String)
  /-- A goal with a leading measure and no guard. -/
  | proxyWithoutGuard (goal : String)
  deriving DecidableEq, Repr

/-- The measures that serve a goal. -/
def measuresOf (s : Strategy) (id : String) : List Measure := s.measures.filter fun m => m.serves.contains id

/-- A goal with measures and none an outcome. -/
def noOutcomeB (s : Strategy) (id : String) : Bool :=
  !(measuresOf s id).isEmpty && !(measuresOf s id).any fun m => decide (m.kind = .outcome)

/-- A goal with a leading measure and no guard. -/
def proxyB (s : Strategy) (id : String) : Bool :=
  ((measuresOf s id).any fun m => decide (m.kind = .leading)) && !(measuresOf s id).any fun m => decide (m.kind = .guard)

/-- A measure that serves no goal of the strategy. -/
def orphanB (s : Strategy) (m : Measure) : Bool := !(m.serves.any fun x => hasGoal s.goals x)

/-- The goals not covered. -/
def uncoveredOf (s : Strategy) : List Goal := s.goals.filter fun g => !covered s s.goals.length g.id

/-- Every gap: uncovered goals, orphan measures, goals with no outcome, proxies with no guard. -/
def findings (s : Strategy) : List Finding :=
  (uncoveredOf s).map (fun g => Finding.uncoveredGoal g.id) ++
  (s.measures.filter (orphanB s)).map (fun m => Finding.orphanMeasure m.metric) ++
  (s.goals.filter fun g => noOutcomeB s g.id).map (fun g => Finding.noOutcome g.id) ++
  (s.goals.filter fun g => proxyB s g.id).map (fun g => Finding.proxyWithoutGuard g.id)

/-- **Complete**: a goal that is not covered is reported. -/
theorem findings_uncovered_complete (s : Strategy) (g : Goal) (hg : g ∈ s.goals)
    (hn : covered s s.goals.length g.id = false) : Finding.uncoveredGoal g.id ∈ findings s := by
  simp only [findings, List.mem_append, List.mem_map, List.mem_filter, uncoveredOf]
  left; left; left
  exact ⟨g, ⟨hg, by simp [hn]⟩, rfl⟩

/-- **Sound**: a goal reported uncovered is a goal of the strategy and is not covered. -/
theorem findings_uncovered_sound (s : Strategy) (id : String) (h : Finding.uncoveredGoal id ∈ findings s) :
    ∃ g ∈ s.goals, g.id = id ∧ covered s s.goals.length g.id = false := by
  simp only [findings, List.mem_append, List.mem_map, List.mem_filter, uncoveredOf] at h
  rcases h with ((⟨g, ⟨hg, hc⟩, he⟩ | ⟨m, _, he⟩) | ⟨g, _, he⟩) | ⟨g, _, he⟩
  · exact ⟨g, hg, by simpa using he, by simpa using hc⟩
  all_goals simp at he

/-- **An orphan is reported iff a measure serves no goal.** -/
theorem findings_orphan_iff (s : Strategy) (metric : String) :
    Finding.orphanMeasure metric ∈ findings s ↔
      ∃ m ∈ s.measures, m.metric = metric ∧ ∀ x ∈ m.serves, hasGoal s.goals x = false := by
  simp only [findings, List.mem_append, List.mem_map, List.mem_filter, uncoveredOf, orphanB]
  constructor
  · rintro (((⟨g, _, he⟩ | ⟨m, ⟨hm, ho⟩, he⟩) | ⟨g, _, he⟩) | ⟨g, _, he⟩)
    · simp at he
    · refine ⟨m, hm, by simpa using he, fun x hx => ?_⟩
      have : (m.serves.any fun x => hasGoal s.goals x) = false := by simpa using ho
      simpa using (List.any_eq_false.1 this) x hx
    · simp at he
    · simp at he
  · rintro ⟨m, hm, he, hall⟩
    left; left; right
    refine ⟨m, ⟨hm, ?_⟩, by simp [he]⟩
    have : (m.serves.any fun x => hasGoal s.goals x) = false := by
      rw [List.any_eq_false]; intro x hx; simp [hall x hx]
    simp [this]

/-- **`noOutcome` is reported iff a goal has a measure and none is an outcome.** -/
theorem findings_no_outcome_iff (s : Strategy) (id : String) :
    Finding.noOutcome id ∈ findings s ↔ ∃ g ∈ s.goals, g.id = id ∧ noOutcomeB s g.id = true := by
  simp only [findings, List.mem_append, List.mem_map, List.mem_filter, uncoveredOf]
  constructor
  · rintro (((⟨g, _, he⟩ | ⟨m, _, he⟩) | ⟨g, ⟨hg, hb⟩, he⟩) | ⟨g, _, he⟩)
    · simp at he
    · simp at he
    · exact ⟨g, hg, by simpa using he, hb⟩
    · simp at he
  · rintro ⟨g, hg, he, hb⟩
    left; right
    exact ⟨g, ⟨hg, hb⟩, by simp [he]⟩

/-- **`proxyWithoutGuard` is reported iff a goal has a leading measure and no guard.** -/
theorem findings_proxy_iff (s : Strategy) (id : String) :
    Finding.proxyWithoutGuard id ∈ findings s ↔ ∃ g ∈ s.goals, g.id = id ∧ proxyB s g.id = true := by
  simp only [findings, List.mem_append, List.mem_map, List.mem_filter, uncoveredOf]
  constructor
  · rintro (((⟨g, _, he⟩ | ⟨m, _, he⟩) | ⟨g, _, he⟩) | ⟨g, ⟨hg, hb⟩, he⟩)
    · simp at he
    · simp at he
    · simp at he
    · exact ⟨g, hg, by simpa using he, hb⟩
  · rintro ⟨g, hg, he, hb⟩
    right
    exact ⟨g, ⟨hg, hb⟩, by simp [he]⟩

/-- **Nothing to report when the strategy is complete**: every goal covered, no orphan, no goal with measures but no outcome, no proxy without a guard. -/
theorem no_findings_when_complete (s : Strategy)
    (h1 : ∀ g ∈ s.goals, covered s s.goals.length g.id = true)
    (h2 : ∀ m ∈ s.measures, ∃ x ∈ m.serves, hasGoal s.goals x = true)
    (h3 : ∀ g ∈ s.goals, noOutcomeB s g.id = false)
    (h4 : ∀ g ∈ s.goals, proxyB s g.id = false) : findings s = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro f hf
  cases f with
  | uncoveredGoal id =>
    obtain ⟨g, hg, _, hc⟩ := findings_uncovered_sound s id hf
    simp [h1 g hg] at hc
  | orphanMeasure metric =>
    obtain ⟨m, hm, _, hall⟩ := (findings_orphan_iff s metric).1 hf
    obtain ⟨x, hx, hh⟩ := h2 m hm
    simp [hall x hx] at hh
  | noOutcome goal =>
    obtain ⟨g, hg, _, hb⟩ := (findings_no_outcome_iff s goal).1 hf
    simp [h3 g hg] at hb
  | proxyWithoutGuard goal =>
    obtain ⟨g, hg, _, hb⟩ := (findings_proxy_iff s goal).1 hf
    simp [h4 g hg] at hb

/-! ### Witnesses for coverage and findings -/

/-- A complete strategy: a root with two sub-goals; `a` has an outcome, a leading indicator and a guard, `b` an outcome; the root has no measure of its own and is covered through its children. -/
def complete : Strategy :=
  ⟨[⟨"root", "t", 10, none⟩, ⟨"a", "t", 5, some "root"⟩, ⟨"b", "t", 5, some "root"⟩],
   [⟨"m1", .higher, .outcome, ["a"], some 90⟩, ⟨"m2", .lower, .guard, ["a"], none⟩,
    ⟨"m3", .higher, .leading, ["a"], some 50⟩, ⟨"m4", .higher, .outcome, ["b"], some 10⟩],
   [], []⟩

example : findings complete = [] := by decide +kernel
example : covered complete 3 "root" = true ∧ served complete "root" = false := by decide +kernel
example : covered complete 1 "root" = false := by decide +kernel
/-- Non-vacuity of `no_findings_when_complete`. -/
example : findings complete = [] :=
  no_findings_when_complete complete (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Non-vacuity of `covered_sound` and `covered_of_measure_serves`. -/
example : Covered complete "root" := covered_sound complete 3 "root" (by decide +kernel)
example : covered complete complete.goals.length "a" = true :=
  covered_of_measure_serves complete ⟨"a", "t", 5, some "root"⟩ (by decide +kernel)
    ⟨"m1", .higher, .outcome, ["a"], some 90⟩ (by decide +kernel) (by decide +kernel)

/-- A strategy with every gap: `x` has no measure (uncovered), `m1` serves nothing known (orphan), `y` has only a leading measure (no outcome, and a proxy without a guard). -/
def gappy : Strategy :=
  ⟨[⟨"x", "t", 1, none⟩, ⟨"y", "t", 1, none⟩],
   [⟨"m1", .higher, .outcome, ["nope"], none⟩, ⟨"m2", .higher, .leading, ["y"], none⟩], [], []⟩

example : findings gappy = [.uncoveredGoal "x", .orphanMeasure "m1", .noOutcome "y", .proxyWithoutGuard "y"] := by decide +kernel
example : Finding.uncoveredGoal "x" ∈ findings gappy := findings_uncovered_complete gappy ⟨"x", "t", 1, none⟩ (by decide +kernel) (by decide +kernel)
example : ∃ g ∈ gappy.goals, g.id = "x" ∧ covered gappy gappy.goals.length g.id = false :=
  findings_uncovered_sound gappy "x" (by decide +kernel)
example : Finding.orphanMeasure "m1" ∈ findings gappy ↔ ∃ m ∈ gappy.measures, m.metric = "m1" ∧ ∀ x ∈ m.serves, hasGoal gappy.goals x = false :=
  findings_orphan_iff gappy "m1"
example : ∃ m ∈ gappy.measures, m.metric = "m1" ∧ ∀ x ∈ m.serves, hasGoal gappy.goals x = false :=
  (findings_orphan_iff gappy "m1").1 (by decide +kernel)
example : ∃ g ∈ gappy.goals, g.id = "y" ∧ noOutcomeB gappy g.id = true := (findings_no_outcome_iff gappy "y").1 (by decide +kernel)
example : ∃ g ∈ gappy.goals, g.id = "y" ∧ proxyB gappy g.id = true := (findings_proxy_iff gappy "y").1 (by decide +kernel)
/-- A goal covered through its children is not uncovered; a leaf with no measure is. -/
example : findings ⟨[⟨"r", "t", 1, none⟩, ⟨"a", "t", 1, some "r"⟩, ⟨"b", "t", 1, some "r"⟩],
    [⟨"m", .higher, .outcome, ["a"], none⟩], [], []⟩ = [.uncoveredGoal "r", .uncoveredGoal "b"] := by decide +kernel

/-! ## The derived scorecard -/

/-- One row of the derived scorecard. -/
structure Row where
  /-- The metric. -/
  metric : String
  /-- The goals it serves. -/
  serves : List String
  /-- Its kind. -/
  kind : Kind
  /-- Which way is better. -/
  direction : Scoreboard.Direction
  /-- Its floor, when the baseline has one. -/
  floor : Option Nat
  /-- Its reading, when there is one. -/
  now : Option Nat
  /-- Its target, when it has one. -/
  target : Option Nat
  /-- Permille of the way from the floor to the target (0 when the target, the floor or the reading is missing). -/
  progress : Nat
  deriving DecidableEq, Repr

/-- The row of one measure. -/
def rowOf (floors : List Scoreboard.Floor) (readings : List Scoreboard.Reading) (m : Measure) : Row :=
  let fl := (Scoreboard.floorOf floors m.metric).map (·.value)
  let nw := Scoreboard.lookup readings m.metric
  { metric := m.metric, serves := m.serves, kind := m.kind, direction := m.direction, floor := fl, now := nw, target := m.target,
    progress := match m.target, fl, nw with
      | some t, some f, some n => Scoreboard.progress m.direction f t n
      | _, _, _ => 0 }

/-- The scorecard derived from the strategy: one row per measure, in order. -/
def derive (s : Strategy) (floors : List Scoreboard.Floor) (readings : List Scoreboard.Reading) : List Row :=
  s.measures.map (rowOf floors readings)

/-- **One row per measure**, in order, each named by its metric. -/
theorem derive_one_row_per_measure (s : Strategy) (fs : List Scoreboard.Floor) (rs : List Scoreboard.Reading) :
    (derive s fs rs).length = s.measures.length ∧ (derive s fs rs).map (·.metric) = s.measures.map (·.metric) := by
  refine ⟨by simp [derive], ?_⟩
  simp [derive, List.map_map, Function.comp_def, rowOf]

/-- **No orphan row**: in a valid strategy, every goal a row serves is a goal of the strategy. -/
theorem derive_serves_known (s : Strategy) (hv : Valid s) (fs : List Scoreboard.Floor) (rs : List Scoreboard.Reading)
    (r : Row) (hr : r ∈ derive s fs rs) : ∀ x ∈ r.serves, hasGoal s.goals x = true := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
  exact hv.2.2.2.1 m hm

/-- The same for a decoded strategy: what `decode` accepts derives rows that serve only known goals. -/
theorem derive_serves_known_of_decode (j : Json) (s : Strategy) (h : decode j = .ok s) (fs : List Scoreboard.Floor)
    (rs : List Scoreboard.Reading) (r : Row) (hr : r ∈ derive s fs rs) : ∀ x ∈ r.serves, hasGoal s.goals x = true :=
  derive_serves_known s (decode_ok_valid j s h) fs rs r hr

/-- **Adding a measure never removes a row**, at the front or at the back. -/
theorem derive_monotone_in_measures (s : Strategy) (m : Measure) (fs : List Scoreboard.Floor) (rs : List Scoreboard.Reading) :
    (∀ r ∈ derive s fs rs, r ∈ derive { s with measures := m :: s.measures } fs rs) ∧
    (∀ r ∈ derive s fs rs, r ∈ derive { s with measures := s.measures ++ [m] } fs rs) := by
  constructor
  · intro r hr
    simp only [derive, List.map_cons] at hr ⊢
    exact List.mem_cons_of_mem _ hr
  · intro r hr
    simp only [derive, List.map_append] at hr ⊢
    exact List.mem_append_left _ hr

/-- **A permutation of the measures permutes the rows**: the scorecard does not depend on the order the measures are written in. -/
theorem derive_deterministic (s : Strategy) (ms : List Measure) (hp : s.measures.Perm ms)
    (fs : List Scoreboard.Floor) (rs : List Scoreboard.Reading) :
    (derive s fs rs).Perm (derive { s with measures := ms } fs rs) := by
  unfold derive
  exact hp.map _

/-- **Progress is in thousandths.** -/
theorem derive_progress_bounds (s : Strategy) (fs : List Scoreboard.Floor) (rs : List Scoreboard.Reading)
    (r : Row) (hr : r ∈ derive s fs rs) : r.progress ≤ 1000 := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hr
  unfold rowOf
  dsimp only
  split
  · exact (Scoreboard.progress_bounds _ _ _ _).2
  · exact Nat.zero_le _

/-- **A measure with no target has no progress.** -/
theorem derive_progress_needs_target (s : Strategy) (fs : List Scoreboard.Floor) (rs : List Scoreboard.Reading)
    (r : Row) (hr : r ∈ derive s fs rs) (ht : r.target = none) : r.progress = 0 := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hr
  simp only [rowOf] at ht ⊢
  simp [ht]

/-! ### Witnesses for `derive` -/

/-- Floors and readings for the witness: `m1` (higher, floor 50) reads 70 against a target of 90; `m2` has a reading and no target; `m3` has no reading; `m4` has no floor. -/
def floors : List Scoreboard.Floor := [⟨"m1", .higher, 50⟩, ⟨"m2", .lower, 5⟩, ⟨"m3", .higher, 10⟩]

def readings : List Scoreboard.Reading := [⟨"m1", 70⟩, ⟨"m2", 4⟩, ⟨"m4", 10⟩]

example : derive complete floors readings =
    [⟨"m1", ["a"], .outcome, .higher, some 50, some 70, some 90, 500⟩,
     ⟨"m2", ["a"], .guard, .lower, some 5, some 4, none, 0⟩,
     ⟨"m3", ["a"], .leading, .higher, some 10, none, some 50, 0⟩,
     ⟨"m4", ["b"], .outcome, .higher, none, some 10, some 10, 0⟩] := by decide +kernel
example : (derive complete floors readings).length = complete.measures.length ∧
    (derive complete floors readings).map (·.metric) = complete.measures.map (·.metric) :=
  derive_one_row_per_measure complete floors readings
/-- Non-vacuity of `derive_serves_known`: `complete` is valid, and its rows serve known goals. -/
example : Valid complete := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
example : ∀ x ∈ (⟨"m1", ["a"], .outcome, .higher, some 50, some 70, some 90, 500⟩ : Row).serves, hasGoal complete.goals x = true :=
  derive_serves_known complete ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ floors readings _
    (by decide +kernel)
/-- Non-vacuity of `derive_serves_known_of_decode`. -/
example : ∀ x ∈ (⟨"m", ["a"], .outcome, .higher, none, none, some 100, 0⟩ : Row).serves,
    hasGoal [(⟨"a", "t", 1, none⟩ : Goal)] x = true :=
  derive_serves_known_of_decode (sJ [gJ "a" none] [mJ "m" "outcome" ["a"]] [] [])
    ⟨[⟨"a", "t", 1, none⟩], [⟨"m", .higher, .outcome, ["a"], some 100⟩], [], []⟩ (by decide +kernel) [] [] _ (by decide +kernel)
/-- Non-vacuity of `derive_monotone_in_measures`. -/
example : derive complete floors readings ⊆ [] ∨ (derive complete floors readings).length = 4 := Or.inr (by decide +kernel)
example : ∀ r ∈ derive complete floors readings,
    r ∈ derive { complete with measures := ⟨"m5", .lower, .guard, ["b"], none⟩ :: complete.measures } floors readings :=
  (derive_monotone_in_measures complete ⟨"m5", .lower, .guard, ["b"], none⟩ floors readings).1
example : (derive { complete with measures := complete.measures ++ [⟨"m5", .lower, .guard, ["b"], none⟩] } floors readings).length = 5 := by
  decide +kernel
/-- Non-vacuity of `derive_deterministic`: a reversal of the measures. -/
example : (derive complete floors readings).Perm (derive { complete with measures := complete.measures.reverse } floors readings) :=
  derive_deterministic complete _ (List.reverse_perm _).symm floors readings
example : (derive { complete with measures := complete.measures.reverse } floors readings).map (·.metric) = ["m4", "m3", "m2", "m1"] := by
  decide +kernel
/-- Non-vacuity of the progress theorems. -/
example : ∀ r ∈ derive complete floors readings, r.progress ≤ 1000 := fun r hr => derive_progress_bounds complete floors readings r hr
example : (⟨"m2", ["a"], .guard, .lower, some 5, some 4, none, 0⟩ : Row).progress = 0 :=
  derive_progress_needs_target complete floors readings _ (by decide +kernel) rfl
example : derive complete [] [] = complete.measures.map fun m => ⟨m.metric, m.serves, m.kind, m.direction, none, none, m.target, 0⟩ := by
  decide +kernel

end LungSpec.Strategy
