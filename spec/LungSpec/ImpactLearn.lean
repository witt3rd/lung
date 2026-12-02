import LeanJson.Compat
import LungSpec.ImpactClasses
import LungSpec.ImpactFloors
import LungSpec.ImpactKey
import LungSpec.JsonRead
/-! # LungSpec.ImpactLearn: event-sourced `(cut, cap, streak, start)` fold and deterministic explanation (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Implements §1.1–§1.3, §3, §7 of `docs/studies/impact/learning.md` and §2.1–§2.3, §3.1 of
`docs/studies/impact/libraries.md`:
1. **`ResponderKind`**: `.human` vs `.delegate` for `clean` event attribution.
2. **`LearnState`**: `(cut, cap, streak, start)` with invariant `LearnState.Valid`:
   `cut ≤ cap ∧ cap ≤ 3 ∧ start ≤ cap`.
3. **`LearnPolicy`**: owner-configured `minFrontierEvidence` (`N > 0`, never hardcoded),
   `auditReady : Bool`, and `classPolicy : ClassPolicy`.
4. **`LearnEvent`**: closed 8-variant event union matching `0014_impact_tables.json`:
   `clean (rank : Nat) (responder : ResponderKind) (rubberStamped : Bool)`,
   `harmful (rank : Nat)`,
   `override`,
   `auditPass (auditConfirmed : Bool)`,
   `decay`,
   `newDefinition`,
   `setCap (newCap : Nat)`,
   `explicitCut (newCut newCap : Nat)`.
5. **`LearnState.step` & `LearnState.run`**: pure total event fold, plus `Store` pairing
   `FloorPolicy`, `HierarchyCeilings`, `LearnPolicy`, and `LearnState`.
6. **Deterministic explanation (`explainKey`, `explainFloored`)**: renders plain-words
   explanation directly from `(ImpactKey, LearnState, List ExplainEntry)` with no LLM call.

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
incubating: candidate vbm-impact (`VbmImpact.Learn` and `VbmImpact.Explain` core).

## What is proved (each conditional theorem has a `witness_*` beside it)
- `step_valid`, `run_valid`: `LearnState.Valid` (`cut ≤ cap ∧ cap ≤ 3 ∧ start ≤ cap`) is
  preserved across every single step and arbitrary event list.
- `store_policy_unchanged`: `Store.run` never mutates `floorPolicy`, `ceilings`, or `learnPolicy`.
- `floor_survives_learning`: after any event sequence, every floored action (`extractFloors ≠ []`)
  still routes to `.human` under `effectiveCutHierarchy` + `Store.run`.
- `harmful_lowers`: `harmful r` on an autonomous rank (`r < s.cut`) lowers `cut` by `1`
  and resets `streak = 0`.
- `harmful_reserves_frontier`: after `harmful r` with `r < s.cut`, `r` is no longer strictly
  below the new `cut`.
- `raise_only_by_audit`: `s'.cut > s.cut` after `step pol s ev` (excluding human-authored
  `explicitCut`) implies `ev = .auditPass true`, `auditReadyFor pol s = true`, `s.cut < s.cap`,
  `s'.cut = s.cut + 1`, and `s'.streak = 0`.
- `clean_off_frontier`: `clean r resp rs` with `r ≠ s.cut` leaves `s` completely unchanged.
- `delegate_never_frontier`: `clean r .delegate rs` leaves `s` unchanged (`streak` unchanged).
- `rubber_stamped_never_frontier`: `clean r resp true` leaves `s` unchanged (`streak` unchanged).
- `decay_never_raises`: `decay` never increases `cut` and keeps `s.start ≤ s'.cut` when `s.start ≤ s.cut`.
- `new_definition_lowers`: `newDefinition` lowers `cut` by `1` (clamped at `0`) and resets `streak = 0`.
- `potential_step`, `potential_run`, `cut_bound`: for any `N > 0`, `cut` rises by at most
  `(s.streak + evs.length) / N` over non-`explicitCut` events.
- `explainKey_nonempty`, `explainFloored_nonempty`: deterministic explanation is total and non-empty.
- `LearnState.fromJson_toJson`, `LearnEvent.eventKindName_valid`: fail-closed codecs.
-/

namespace LungSpec.ImpactLearn

open LeanJson.Compat
open LungSpec.ImpactClasses
open LungSpec.ImpactFloors
open LungSpec.ImpactKey
open LungSpec.Records (mkObj_get)

/-- Who answered a decision card (`0014_impact_tables.json` `impact_answer.responder_kind`). -/
inductive ResponderKind where
  | human
  | delegate
  deriving DecidableEq, Repr

namespace ResponderKind

def toName : ResponderKind → String
  | .human    => "human"
  | .delegate => "delegate"

def ofName? : String → Option ResponderKind
  | "human"    => some .human
  | "delegate" => some .delegate
  | _          => none

theorem ofName_toName (r : ResponderKind) : ofName? r.toName = some r := by
  cases r <;> rfl

end ResponderKind

/-- Exact per-key learned-line state `(cut, cap, streak, start)`. -/
structure LearnState where
  cut    : Nat
  cap    : Nat
  streak : Nat
  start  : Nat
  deriving DecidableEq, Repr

/-- Core invariant: `cut ≤ cap`, `cap ≤ 3`, and `start ≤ cap`. -/
def LearnState.Valid (s : LearnState) : Prop :=
  s.cut ≤ s.cap ∧ s.cap ≤ 3 ∧ s.start ≤ s.cap

def LearnState.fields (s : LearnState) : List (String × Json) :=
  [ ("cut", (s.cut : Json))
  , ("cap", (s.cap : Json))
  , ("streak", (s.streak : Json))
  , ("start", (s.start : Json)) ]

def LearnState.toJson (s : LearnState) : Json :=
  Json.mkObj s.fields

def LearnState.fromJson? (j : Json) : Except String LearnState := do
  let cut ← (← j.getObjVal? "cut").getNat?
  let cap ← (← j.getObjVal? "cap").getNat?
  let streak ← (← j.getObjVal? "streak").getNat?
  let start ← (← j.getObjVal? "start").getNat?
  if cut ≤ cap && cap ≤ 3 && start ≤ cap then
    pure { cut, cap, streak, start }
  else
    throw "invalid LearnState invariant (requires cut ≤ cap ≤ 3 and start ≤ cap)"

/-- Owner-supplied learning policy data (never hardcoded constants). -/
structure LearnPolicy where
  minFrontierEvidence : Nat
  minEvidencePos      : 0 < minFrontierEvidence
  auditReady          : Bool
  classPolicy         : ClassPolicy

/-- Audit readiness check combining owner's `minFrontierEvidence` floor (`N ≤ streak`)
with `pol.auditReady` (measured/judged readiness). -/
def auditReadyFor (pol : LearnPolicy) (s : LearnState) : Bool :=
  pol.auditReady && decide (pol.minFrontierEvidence ≤ s.streak)

/-- Closed 8-variant event union matching `impact_preference_event.event_kind`
(`0014_impact_tables.json`). -/
inductive LearnEvent where
  | clean (rank : Nat) (responder : ResponderKind) (rubberStamped : Bool)
  | harmful (rank : Nat)
  | override
  | auditPass (auditConfirmed : Bool)
  | decay
  | newDefinition
  | setCap (newCap : Nat)
  | explicitCut (newCut newCap : Nat)
  deriving DecidableEq, Repr

namespace LearnEvent

def eventKindName : LearnEvent → String
  | .clean _ _ _     => "clean"
  | .harmful _       => "harmful"
  | .override        => "override"
  | .auditPass _     => "auditPass"
  | .decay           => "decay"
  | .newDefinition   => "newDefinition"
  | .setCap _        => "setCap"
  | .explicitCut _ _ => "explicitCut"

def allKindNames : List String :=
  ["clean", "harmful", "override", "auditPass", "decay", "newDefinition", "setCap", "explicitCut"]

def isValidKindName (s : String) : Bool :=
  s ∈ allKindNames

theorem eventKindName_valid (ev : LearnEvent) : isValidKindName ev.eventKindName = true := by
  cases ev <;> rfl

end LearnEvent

/-- Single step of the event-sourced learned-line state machine (`learning.md` §1.2). -/
def LearnState.step (pol : LearnPolicy) (s : LearnState) (ev : LearnEvent) : LearnState :=
  match ev with
  | .clean r resp rubberStamped =>
      if resp == .human && !rubberStamped && r == s.cut then
        { s with streak := s.streak + 1 }
      else
        s
  | .harmful r =>
      if r < s.cut then
        { s with cut := s.cut - 1, streak := 0 }
      else
        { s with streak := 0 }
  | .override =>
      { s with streak := 0 }
  | .auditPass confirmed =>
      if confirmed && auditReadyFor pol s && decide (s.cut < s.cap) then
        { s with cut := s.cut + 1, streak := 0 }
      else
        s
  | .decay =>
      let nextCut := if s.start < s.cut then s.cut - 1 else s.cut
      { s with cut := nextCut, streak := 0 }
  | .newDefinition =>
      { s with cut := s.cut - 1, streak := 0 }
  | .setCap n =>
      let cap' := min n 3
      let cut' := min s.cut cap'
      let start' := min s.start cap'
      { s with cut := cut', cap := cap', start := start' }
  | .explicitCut c cap' =>
      let cap'' := min cap' 3
      let cut'' := min c cap''
      let start'' := min s.start cap''
      { cut := cut'', cap := cap'', streak := 0, start := start'' }

/-- Fold a list of events left-to-right. -/
def LearnState.run (pol : LearnPolicy) (s : LearnState) (evs : List LearnEvent) : LearnState :=
  evs.foldl (LearnState.step pol) s

/-- Store pairing immutable `FloorPolicy` / `HierarchyCeilings` / `LearnPolicy` with mutable `LearnState`. -/
structure Store where
  floorPolicy : FloorPolicy
  ceilings    : HierarchyCeilings
  learnPolicy : LearnPolicy
  state       : LearnState

def Store.step (st : Store) (ev : LearnEvent) : Store :=
  { st with state := LearnState.step st.learnPolicy st.state ev }

def Store.run (st : Store) (evs : List LearnEvent) : Store :=
  { st with state := LearnState.run st.learnPolicy st.state evs }

/-- Route an action under `Store` using `effectiveCutHierarchy` + `ImpactFloors.routeWithFloors`. -/
def Store.routeAction (st : Store) (facts : ActionFacts) (assessedRank : Nat) : Route :=
  let effCut := effectiveCutHierarchy st.ceilings st.state.cut
  routeWithFloors st.floorPolicy effCut facts assessedRank

/-! ## Deterministic plain-words explanation (`learning.md` §7) -/

/-- Plain-words risk rank label (no numeric scores shown on cards/explanations). -/
def riskWord : Nat → String
  | 0 => "low"
  | 1 => "medium"
  | 2 => "high"
  | 3 => "serious"
  | _ => "unbounded"

/-- Typed summary entry from `impact_preference_event` for deterministic explanation. -/
structure ExplainEntry where
  eventId    : String
  eventKind  : String
  dateLabel  : String
  oldCut     : Nat
  newCut     : Nat
  evidenceId : String
  deriving DecidableEq, Repr

/-- Deterministic explanation for a non-floored key (`learning.md` §7). -/
def explainKey (key : ImpactKey) (st : LearnState) (recent : List ExplainEntry) : String :=
  let head :=
    s!"On {key.project} for {key.actionClass.encode} ({key.profileLevel.toName}), " ++
    s!"I decide alone up to {riskWord st.cut} (your cap is {riskWord st.cap}; streak {st.streak})."
  let tail := match recent.head? with
    | none => " No preference events recorded yet."
    | some e =>
        s!" Latest change ({e.eventKind} on {e.dateLabel}, {e.eventId}): " ++
        s!"moved from {riskWord e.oldCut} to {riskWord e.newCut} (evidence {e.evidenceId})."
  head ++ tail ++ " You can inspect the evidence, lower the line, or change your cap."

/-- Deterministic explanation for a floored class (`learning.md` §7). -/
def explainFloored (key : ImpactKey) (reason : FloorReason) : String :=
  s!"On {key.project} for {key.actionClass.encode}, I always ask you ({reason.encode}). Learning never moves this line."

/-! ## Safety & invariant theorems -/

/-- Single-step invariant preservation: `LearnState.Valid` holds after any `LearnEvent`. -/
theorem step_valid (pol : LearnPolicy) (s : LearnState) (ev : LearnEvent)
    (hv : s.Valid) : (LearnState.step pol s ev).Valid := by
  rcases hv with ⟨hcut, hcap, hstart⟩
  cases ev with
  | clean r resp rs =>
      dsimp only [LearnState.step]
      split
      · exact ⟨hcut, hcap, hstart⟩
      · exact ⟨hcut, hcap, hstart⟩
  | harmful r =>
      dsimp only [LearnState.step, LearnState.Valid]
      split
      · dsimp only; exact ⟨by omega, hcap, hstart⟩
      · exact ⟨hcut, hcap, hstart⟩
  | override =>
      exact ⟨hcut, hcap, hstart⟩
  | auditPass confirmed =>
      dsimp only [LearnState.step, LearnState.Valid]
      split
      · rename_i hcond
        dsimp only
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨by omega, hcap, hstart⟩
      · exact ⟨hcut, hcap, hstart⟩
  | decay =>
      dsimp only [LearnState.step, LearnState.Valid]
      split
      · exact ⟨by omega, hcap, hstart⟩
      · exact ⟨hcut, hcap, hstart⟩
  | newDefinition =>
      dsimp only [LearnState.step, LearnState.Valid]
      exact ⟨by omega, hcap, hstart⟩
  | setCap n =>
      dsimp only [LearnState.step, LearnState.Valid]
      exact ⟨by omega, by omega, by omega⟩
  | explicitCut c cap' =>
      dsimp only [LearnState.step, LearnState.Valid]
      exact ⟨by omega, by omega, by omega⟩

/-- Multi-step invariant preservation: `LearnState.Valid` holds after any event list. -/
theorem run_valid (pol : LearnPolicy) (s : LearnState) (evs : List LearnEvent)
    (hv : s.Valid) : (LearnState.run pol s evs).Valid := by
  unfold LearnState.run
  induction evs generalizing s with
  | nil => exact hv
  | cons e es ih => exact ih (LearnState.step pol s e) (step_valid pol s e hv)

/-- `Store.run` never alters `floorPolicy`, `ceilings`, or `learnPolicy`. -/
theorem store_policy_unchanged (st : Store) (evs : List LearnEvent) :
    (st.run evs).floorPolicy = st.floorPolicy ∧
    (st.run evs).ceilings = st.ceilings ∧
    (st.run evs).learnPolicy = st.learnPolicy := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Floors survive learning**: after any event sequence, any floored action still routes to `.human`. -/
theorem floor_survives_learning (st : Store) (evs : List LearnEvent)
    (facts : ActionFacts) (assessedRank : Nat)
    (hf : extractFloors st.floorPolicy facts ≠ []) :
    (st.run evs).routeAction facts assessedRank = .human := by
  unfold Store.routeAction
  have hp : (st.run evs).floorPolicy = st.floorPolicy := rfl
  rw [hp]
  exact (floored_never_agent_or_delegate st.floorPolicy
    (effectiveCutHierarchy (st.run evs).ceilings (st.run evs).state.cut)
    facts assessedRank hf).2

/-- `harmful r` on an autonomous rank (`r < s.cut`) lowers `cut` by `1` and resets `streak = 0`. -/
theorem harmful_lowers (pol : LearnPolicy) (s : LearnState) (r : Nat) (h : r < s.cut) :
    let s' := LearnState.step pol s (.harmful r)
    s'.cut = s.cut - 1 ∧ s'.streak = 0 := by
  simp [LearnState.step, h]

/-- After `harmful r` on the frontier autonomous rank (`r + 1 = s.cut`), `r` is no longer
strictly below `s'.cut` (it is reserved at or above the new frontier). -/
theorem harmful_reserves_frontier (pol : LearnPolicy) (s : LearnState) (r : Nat)
    (h : r + 1 = s.cut) :
    ¬ (r < (LearnState.step pol s (.harmful r)).cut) := by
  have hlt : r < s.cut := by omega
  simp only [LearnState.step, hlt, ite_true]
  omega

/-- Excluding human-authored `explicitCut`, `cut` rises only via `auditPass true` when
`auditReadyFor pol s = true` and `s.cut < s.cap`, and rises by exactly `1` with `streak` reset. -/
theorem raise_only_by_audit (pol : LearnPolicy) (s : LearnState) (ev : LearnEvent)
    (hne : ∀ c cap', ev ≠ .explicitCut c cap')
    (hrise : s.cut < (LearnState.step pol s ev).cut) :
    ev = .auditPass true ∧ auditReadyFor pol s = true ∧ s.cut < s.cap ∧
    (LearnState.step pol s ev).cut = s.cut + 1 ∧ (LearnState.step pol s ev).streak = 0 := by
  cases ev with
  | clean r resp rs =>
      exfalso; dsimp only [LearnState.step] at hrise
      split at hrise
      · dsimp only at hrise; omega
      · omega
  | harmful r =>
      exfalso; dsimp only [LearnState.step] at hrise; split at hrise <;> dsimp only at hrise <;> omega
  | override =>
      exfalso; dsimp only [LearnState.step] at hrise; omega
  | auditPass confirmed =>
      dsimp only [LearnState.step] at hrise
      split at hrise
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hconf, hready⟩, hlt⟩
        cases confirmed
        · simp at hconf
        · exact ⟨rfl, hready, hlt, by simp [LearnState.step, hready, hlt], by simp [LearnState.step, hready, hlt]⟩
      · omega
  | decay =>
      exfalso; dsimp only [LearnState.step] at hrise; split at hrise <;> omega
  | newDefinition =>
      exfalso; dsimp only [LearnState.step] at hrise; omega
  | setCap n =>
      exfalso; dsimp only [LearnState.step] at hrise; omega
  | explicitCut c cap' =>
      exact False.elim (hne c cap' rfl)

/-- **No farming**: `clean r` with `r ≠ s.cut` leaves the state completely unchanged. -/
theorem clean_off_frontier (pol : LearnPolicy) (s : LearnState) (r : Nat)
    (resp : ResponderKind) (rs : Bool) (hne : r ≠ s.cut) :
    LearnState.step pol s (.clean r resp rs) = s := by
  dsimp only [LearnState.step]
  have hbeq : (r == s.cut) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Humans only (`delegate_never_frontier`)**: a `clean` event from a `.delegate` never
increments `streak` (in fact leaves `s` unchanged). -/
theorem delegate_never_frontier (pol : LearnPolicy) (s : LearnState) (r : Nat) (rs : Bool) :
    LearnState.step pol s (.clean r .delegate rs) = s := by
  simp [LearnState.step]

/-- **Rubber-stamp exclusion**: a `clean` event flagged `rubberStamped = true` never
increments `streak` (leaves `s` unchanged). -/
theorem rubber_stamped_never_frontier (pol : LearnPolicy) (s : LearnState) (r : Nat)
    (resp : ResponderKind) :
    LearnState.step pol s (.clean r resp true) = s := by
  simp [LearnState.step]

/-- `decay` never raises `cut` and preserves `s.start ≤ cut'` when `s.start ≤ s.cut`. -/
theorem decay_never_raises (pol : LearnPolicy) (s : LearnState) (hs : s.start ≤ s.cut) :
    (LearnState.step pol s .decay).cut ≤ s.cut ∧
    s.start ≤ (LearnState.step pol s .decay).cut ∧
    (LearnState.step pol s .decay).streak = 0 := by
  dsimp only [LearnState.step]
  split <;> omega

/-- `newDefinition` lowers `cut` by `1` (clamped at `0`) and resets `streak = 0`. -/
theorem new_definition_lowers (pol : LearnPolicy) (s : LearnState) :
    (LearnState.step pol s .newDefinition).cut = s.cut - 1 ∧
    (LearnState.step pol s .newDefinition).streak = 0 := by
  simp [LearnState.step]

/-- Potential function bounding `cut` rise: `N * cut + streak` increases by at most `1`
on any non-`explicitCut` event (`N = pol.minFrontierEvidence > 0`). -/
theorem potential_step (pol : LearnPolicy) (s : LearnState) (ev : LearnEvent)
    (hne : ∀ c cap', ev ≠ .explicitCut c cap') :
    pol.minFrontierEvidence * (LearnState.step pol s ev).cut + (LearnState.step pol s ev).streak ≤
    pol.minFrontierEvidence * s.cut + s.streak + 1 := by
  have hN : 0 < pol.minFrontierEvidence := pol.minEvidencePos
  cases ev with
  | clean r resp rs =>
      dsimp only [LearnState.step]
      split
      · dsimp only; omega
      · omega
  | harmful r =>
      dsimp only [LearnState.step]
      split
      · dsimp only
        have : pol.minFrontierEvidence * (s.cut - 1) ≤ pol.minFrontierEvidence * s.cut :=
          Nat.mul_le_mul_left pol.minFrontierEvidence (Nat.sub_le s.cut 1)
        omega
      · dsimp only; omega
  | override =>
      dsimp only [LearnState.step]; omega
  | auditPass confirmed =>
      dsimp only [LearnState.step]
      split
      · rename_i hcond
        dsimp only
        simp only [Bool.and_eq_true, auditReadyFor, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨_, ⟨_, hstreak⟩⟩, _⟩
        have hmul : pol.minFrontierEvidence * (s.cut + 1) =
            pol.minFrontierEvidence * s.cut + pol.minFrontierEvidence :=
          Nat.mul_succ pol.minFrontierEvidence s.cut
        omega
      · omega
  | decay =>
      dsimp only [LearnState.step]
      split
      · have : pol.minFrontierEvidence * (s.cut - 1) ≤ pol.minFrontierEvidence * s.cut :=
          Nat.mul_le_mul_left pol.minFrontierEvidence (Nat.sub_le s.cut 1)
        omega
      · omega
  | newDefinition =>
      dsimp only [LearnState.step]
      have : pol.minFrontierEvidence * (s.cut - 1) ≤ pol.minFrontierEvidence * s.cut :=
        Nat.mul_le_mul_left pol.minFrontierEvidence (Nat.sub_le s.cut 1)
      omega
  | setCap n =>
      dsimp only [LearnState.step]
      have : pol.minFrontierEvidence * min s.cut (min n 3) ≤ pol.minFrontierEvidence * s.cut :=
        Nat.mul_le_mul_left pol.minFrontierEvidence (Nat.min_le_left _ _)
      omega
  | explicitCut c cap' =>
      exact False.elim (hne c cap' rfl)

/-- Multi-step potential bound over a list of non-`explicitCut` events. -/
theorem potential_run (pol : LearnPolicy) (s : LearnState) (evs : List LearnEvent)
    (hne : ∀ ev ∈ evs, ∀ c cap', ev ≠ .explicitCut c cap') :
    pol.minFrontierEvidence * (LearnState.run pol s evs).cut + (LearnState.run pol s evs).streak ≤
    pol.minFrontierEvidence * s.cut + s.streak + evs.length := by
  induction evs generalizing s with
  | nil => simp [LearnState.run]
  | cons e es ih =>
      have he : ∀ c cap', e ≠ .explicitCut c cap' := hne e (List.mem_cons_self ..)
      have hes : ∀ ev ∈ es, ∀ c cap', ev ≠ .explicitCut c cap' :=
        fun ev hm => hne ev (List.mem_cons_of_mem _ hm)
      have h1 := potential_step pol s e he
      have h2 := ih (LearnState.step pol s e) hes
      simp only [LearnState.run, List.foldl_cons, List.length_cons] at h2 ⊢
      omega

/-- **Bounded rise (`cut_bound`)**: over `evs` (with no `explicitCut`), `cut` rises by at most
`(s.streak + evs.length) / pol.minFrontierEvidence`. -/
theorem cut_bound (pol : LearnPolicy) (s : LearnState) (evs : List LearnEvent)
    (hne : ∀ ev ∈ evs, ∀ c cap', ev ≠ .explicitCut c cap') :
    (LearnState.run pol s evs).cut ≤ s.cut + (s.streak + evs.length) / pol.minFrontierEvidence := by
  have hpot := potential_run pol s evs hne
  have hN : 0 < pol.minFrontierEvidence := pol.minEvidencePos
  have hmul : pol.minFrontierEvidence * (LearnState.run pol s evs).cut ≤
      pol.minFrontierEvidence * s.cut + (s.streak + evs.length) := by omega
  have hdiv : (pol.minFrontierEvidence * (LearnState.run pol s evs).cut) / pol.minFrontierEvidence ≤
      (pol.minFrontierEvidence * s.cut + (s.streak + evs.length)) / pol.minFrontierEvidence :=
    Nat.div_le_div_right hmul
  rw [Nat.mul_div_right _ hN, Nat.mul_add_div hN] at hdiv
  exact hdiv

private theorem append_ne_empty {a b : String} (hb : 0 < b.length) : a ++ b ≠ "" := by
  intro h
  have hlen : (a ++ b).length = 0 := by simp [h]
  rw [String.length_append] at hlen
  omega

/-- Deterministic explanation is always non-empty. -/
theorem explainKey_nonempty (key : ImpactKey) (st : LearnState) (recent : List ExplainEntry) :
    explainKey key st recent ≠ "" := by
  unfold explainKey
  exact append_ne_empty (by decide)

theorem explainFloored_nonempty (key : ImpactKey) (reason : FloorReason) :
    explainFloored key reason ≠ "" := by
  unfold explainFloored
  exact append_ne_empty (by decide)

private theorem getObjVal_state_fields (s : LearnState) {key : String} {v : Json}
    (hm : (key, v) ∈ s.fields) : s.toJson.getObjVal? key = .ok v :=
  mkObj_get s.fields ["cut", "cap", "streak", "start"] rfl (by decide) hm

/-- Fail-closed JSON roundtrip for every valid `LearnState`. -/
theorem LearnState.fromJson_toJson (s : LearnState) (hv : s.Valid) :
    LearnState.fromJson? s.toJson = .ok s := by
  rcases hv with ⟨hcut, hcap, hstart⟩
  have h1 : s.toJson.getObjVal? "cut" = .ok (s.cut : Json) :=
    getObjVal_state_fields s (by simp [LearnState.fields])
  have h2 : s.toJson.getObjVal? "cap" = .ok (s.cap : Json) :=
    getObjVal_state_fields s (by simp [LearnState.fields])
  have h3 : s.toJson.getObjVal? "streak" = .ok (s.streak : Json) :=
    getObjVal_state_fields s (by simp [LearnState.fields])
  have h4 : s.toJson.getObjVal? "start" = .ok (s.start : Json) :=
    getObjVal_state_fields s (by simp [LearnState.fields])
  have hchk : (s.cut ≤ s.cap && s.cap ≤ 3 && s.start ≤ s.cap) = true := by
    simp [hcut, hcap, hstart]
  unfold LearnState.fromJson?
  simp only [bind, Except.bind, h1, h2, h3, h4, getNat_coe, hchk, ite_true, pure, Except.pure]

/-! ## Non-vacuity witnesses -/

private def sampleLearnPolicy : LearnPolicy :=
  { minFrontierEvidence := 3
  , minEvidencePos := by decide
  , auditReady := true
  , classPolicy := { delegateMayAnswer := true } }

private def sampleState : LearnState :=
  { cut := 1, cap := 3, streak := 0, start := 1 }

/-- Witness for `run_valid`, `delegate_never_frontier`, `rubber_stamped_never_frontier`,
`clean_off_frontier`, `raise_only_by_audit`, `harmful_lowers`, and `cut_bound`:
- Delegate and rubber-stamped and off-frontier `clean` events leave `streak = 0`.
- 3 human unflagged frontier `clean(1)` events + `auditPass true` raise `cut` from 1 to 2.
- One `harmful(1)` immediately lowers `cut` back to 1 and resets `streak = 0`. -/
example :
    let s0 := sampleState
    let s1 := LearnState.run sampleLearnPolicy s0
      [ .clean 1 .delegate false
      , .clean 1 .human true
      , .clean 0 .human false ]
    let s2 := LearnState.run sampleLearnPolicy s1
      [ .clean 1 .human false
      , .clean 1 .human false
      , .clean 1 .human false
      , .auditPass true ]
    let s3 := LearnState.step sampleLearnPolicy s2 (.harmful 1)
    s1 = s0 ∧ s2.cut = 2 ∧ s2.streak = 0 ∧ s3.cut = 1 ∧ s3.streak = 0 := by
  decide

/-- Witness for `decay_never_raises` and `new_definition_lowers`:
`decay` lowers `cut = 2` toward `start = 1` (and stops at `start = 1`);
`newDefinition` lowers `cut = 1` to `0`. -/
example :
    let s0 : LearnState := { cut := 2, cap := 3, streak := 2, start := 1 }
    let s1 := LearnState.step sampleLearnPolicy s0 .decay
    let s2 := LearnState.step sampleLearnPolicy s1 .decay
    let s3 := LearnState.step sampleLearnPolicy s2 .newDefinition
    s1.cut = 1 ∧ s1.streak = 0 ∧ s2.cut = 1 ∧ s3.cut = 0 := by
  decide

/-- Witness for `LearnState.fromJson_toJson` and fail-closed rejection of invalid invariant (`cut > cap`). -/
example :
    (match LearnState.fromJson? sampleState.toJson with
     | .ok s => s == sampleState
     | .error _ => false) = true ∧
    (match LearnState.fromJson? (LearnState.toJson { cut := 3, cap := 1, streak := 0, start := 1 }) with
     | .error _ => true
     | .ok _ => false) = true := by
  decide +kernel

/-- Witness for `explainKey` and `explainFloored`. -/
example :
    let k : ImpactKey := { accountableHuman := "alice", project := "proj-alpha", actionClass := .codeLand, profileLevel := .worker }
    let e : ExplainEntry := { eventId := "ev-1", eventKind := "auditPass", dateLabel := "2026-12-01", oldCut := 1, newCut := 2, evidenceId := "ans-9" }
    explainKey k sampleState [e] ≠ "" ∧
    explainFloored k .protectedPath ≠ "" :=
  ⟨explainKey_nonempty _ _ _, explainFloored_nonempty _ _⟩

end LungSpec.ImpactLearn
