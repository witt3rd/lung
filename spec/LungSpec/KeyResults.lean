import LeanJson.Compat
import LungSpec.PlanState
/-! # LungSpec.KeyResults: typed OKR key results and live initiative `next_step` derivation

Pure specification for:
1. `KeyResult`: typed OKR key result (`metric_key`, `label`, `comparator`, `target`, `current`, `unit`, derived `status`).
   * `Comparator`: `.le` (`<=`), `.ge` (`>=`), `.eq` (`==`).
   * `KrStatus`: `.met`, `.onTrack`, `.atRisk`, `.red`.
   * Exact integer arithmetic (scaled integers, never floats) for `deriveStatus`:
     - `.le`: `current ≤ target` => `.met`; `current * 100 ≤ target * 125` => `.onTrack`; `current * 100 ≤ target * 200` => `.atRisk`; else `.red`.
       (Special case `target = 0`: `current = 0` => `.met`; `current = 1` => `.atRisk`; `current ≥ 2` => `.red`.)
     - `.ge`: `current ≥ target` => `.met`; `current * 100 ≥ target * 75` => `.onTrack`; `current * 100 ≥ target * 50` => `.atRisk`; else `.red`.
     - `.eq`: `current = target` => `.met`; `absDiff current target * 100 ≤ target * 25` => `.onTrack`; `absDiff current target * 100 ≤ target * 50` => `.atRisk`; else `.red`.
       (Special case `target = 0`: `current = 0` => `.met`; `current = 1` => `.atRisk`; `current ≥ 2` => `.red`.)
   * `LeanJson.Compat` `ToJson` / `FromJson` instances + round-trip proofs.
2. `InitiativeContext` and `deriveNextStep`: deterministic derivation of an initiative's `NextStep` from its live
   `status`, `waitingOnKind`, `waitingAskId`, and child item counts (`readyCount`, `queuedCount`, `claimedCount`,
   `blockedCount`, `landedCount`, `cancelledCount`, `totalItems`), replacing the static `'plan_items'` default.

Proved theorems (each with non-vacuity witnesses):
* `deriveStatus_met_iff`: `deriveStatus c target current = .met` iff the comparator relation holds (`current ≤ target`, `current ≥ target`, or `current = target`).
* `deriveStatus_le_mono`: worsening (`current₁ ≤ current₂`) for `.le` never improves status (`statusRank` is monotone).
* `deriveStatus_ge_mono`: improving (`current₁ ≤ current₂`) for `.ge` never worsens status (`statusRank` is antitone).
* `deriveNextStep_terminal_none`: terminal initiatives (`completed` / `abandoned`) always derive `.none`.
* `deriveNextStep_waiting_decision`: `waitingDecision` always derives `.waitForAsk`.
* `deriveNextStep_active_dispatch`: active initiative with ready/queued items and no blocker derives `.dispatchReady`.
* `deriveNextStep_active_close`: active initiative with all items terminal (at least one landed) and no blocker derives `.close`.
* `json_roundtrip_comparator`, `json_roundtrip_krStatus`, `json_roundtrip_keyResult`: exact `LeanJson.Compat` round-trips.

Nothing here names a project, host, person, or vendor; everything is data. -/
namespace LungSpec.KeyResults

open LeanJson.Compat
open LungSpec.PlanState

/-- Comparator for an OKR key result. -/
inductive Comparator where
  | le
  | ge
  | eq
  deriving DecidableEq, Repr

/-- Derived health status of a key result. -/
inductive KrStatus where
  | met
  | onTrack
  | atRisk
  | red
  deriving DecidableEq, Repr

def Comparator.wire : Comparator → String
  | .le => "<="
  | .ge => ">="
  | .eq => "=="

def Comparator.ofWire : String → Except String Comparator
  | "<=" => .ok .le
  | ">=" => .ok .ge
  | "==" => .ok .eq
  | s => .error s!"invalid comparator: {s}"

def KrStatus.wire : KrStatus → String
  | .met => "met"
  | .onTrack => "on_track"
  | .atRisk => "at_risk"
  | .red => "red"

def KrStatus.ofWire : String → Except String KrStatus
  | "met" => .ok .met
  | "on_track" => .ok .onTrack
  | "at_risk" => .ok .atRisk
  | "red" => .ok .red
  | s => .error s!"invalid status: {s}"

/-- Severity rank of a key result status (`0 = met`, `1 = on_track`, `2 = at_risk`, `3 = red`). -/
def KrStatus.rank : KrStatus → Nat
  | .met => 0
  | .onTrack => 1
  | .atRisk => 2
  | .red => 3

/-- Absolute difference on `Nat`. -/
def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Pure total derivation of `KrStatus` from `(comparator, target, current)` using exact `Nat` arithmetic. -/
def deriveStatus (c : Comparator) (target current : Nat) : KrStatus :=
  match c with
  | .le =>
    if current ≤ target then .met
    else if target == 0 then
      if current == 1 then .atRisk else .red
    else if current * 100 ≤ target * 125 then .onTrack
    else if current * 100 ≤ target * 200 then .atRisk
    else .red
  | .ge =>
    if target ≤ current then .met
    else if current * 100 ≥ target * 75 then .onTrack
    else if current * 100 ≥ target * 50 then .atRisk
    else .red
  | .eq =>
    if current == target then .met
    else if target == 0 then
      if current == 1 then .atRisk else .red
    else
      let d := absDiff current target
      if d * 100 ≤ target * 25 then .onTrack
      else if d * 100 ≤ target * 50 then .atRisk
      else .red

/-- Typed OKR Key Result attached to a goal. -/
structure KeyResult where
  metricKey : String
  label : String
  comparator : Comparator
  target : Nat
  current : Nat
  unit : String
  status : KrStatus
  deriving DecidableEq, Repr

/-- Construct a `KeyResult` with its derived `status`. -/
def KeyResult.mkDerived (metricKey label : String) (comparator : Comparator)
    (target current : Nat) (unit : String) : KeyResult :=
  { metricKey, label, comparator, target, current, unit, status := deriveStatus comparator target current }

/-! ## JSON encoding / decoding (`LeanJson.Compat`) -/

instance : ToJson Comparator where
  toJson c := Json.str c.wire

instance : FromJson Comparator where
  fromJson? j := do
    let s ← j.getStr?
    Comparator.ofWire s

instance : ToJson KrStatus where
  toJson s := Json.str s.wire

instance : FromJson KrStatus where
  fromJson? j := do
    let s ← j.getStr?
    KrStatus.ofWire s

def KeyResult.toJson (kr : KeyResult) : Json :=
  Json.mkObj
    [ ("metric_key", .str kr.metricKey)
    , ("label", .str kr.label)
    , ("comparator", LeanJson.Compat.toJson kr.comparator)
    , ("target", LeanJson.Compat.toJson kr.target)
    , ("current", LeanJson.Compat.toJson kr.current)
    , ("unit", .str kr.unit)
    , ("status", LeanJson.Compat.toJson kr.status) ]

def KeyResult.fromJson? (j : Json) : Except String KeyResult := do
  let metricKey ← j.getObjValAs? String "metric_key"
  let label ← j.getObjValAs? String "label"
  let comparator ← j.getObjValAs? Comparator "comparator"
  let target ← j.getObjValAs? Nat "target"
  let current ← j.getObjValAs? Nat "current"
  let unit ← j.getObjValAs? String "unit"
  let status ← j.getObjValAs? KrStatus "status"
  .ok { metricKey, label, comparator, target, current, unit, status }

instance : ToJson KeyResult := ⟨KeyResult.toJson⟩
instance : FromJson KeyResult := ⟨KeyResult.fromJson?⟩

/-! ## Live Initiative `next_step` Derivation -/

/-- Live typed summary of an initiative's state and child item counts. -/
structure InitiativeContext where
  status : InitiativeStatus
  waitingOnKind : WaitingOnKind
  hasOpenAsk : Bool
  totalItems : Nat
  readyItems : Nat
  queuedItems : Nat
  claimedItems : Nat
  blockedItems : Nat
  landedItems : Nat
  cancelledItems : Nat
  deriving DecidableEq, Repr

/-- Derive an initiative's live `NextStep` from its status, blocker state, and child item counts. -/
def deriveNextStep (ctx : InitiativeContext) : NextStep :=
  match ctx.status with
  | .completed | .abandoned => .none
  | .paused => .none
  | .waitingDecision => .waitForAsk
  | .blocked =>
    match ctx.waitingOnKind with
    | .ask => .waitForAsk
    | .upstreamProject => .waitForUpstream
    | _ => .planItems
  | .proposed | .active =>
    if ctx.hasOpenAsk || ctx.waitingOnKind == .ask then .waitForAsk
    else if ctx.waitingOnKind == .upstreamProject then .waitForUpstream
    else if ctx.totalItems == 0 then .planItems
    else if ctx.readyItems > 0 || ctx.queuedItems > 0 then .dispatchReady
    else if ctx.claimedItems > 0 then .verifyOutcome
    else if ctx.blockedItems > 0 then .planItems
    else if ctx.landedItems + ctx.cancelledItems == ctx.totalItems then
      if ctx.landedItems > 0 then .close else .planItems
    else .planItems

/-! ## Theorems & Non-Vacuity Witnesses -/

/-- Comparator satisfaction predicate (exact `Nat` semantics). -/
def satisfies (c : Comparator) (target current : Nat) : Prop :=
  match c with
  | .le => current ≤ target
  | .ge => target ≤ current
  | .eq => current = target

/-- `deriveStatus` returns `.met` if and only if the comparator relation holds. -/
theorem deriveStatus_met_iff (c : Comparator) (target current : Nat) :
    deriveStatus c target current = .met ↔ satisfies c target current := by
  cases c <;> simp only [deriveStatus, satisfies]
  · by_cases h1 : current ≤ target
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h0 : target = 0
      · subst h0; by_cases hEq : current = 1 <;> simp [hEq]
      · simp only [h0, beq_iff_eq, ↓reduceIte]
        by_cases h2 : current * 100 ≤ target * 125
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : current * 100 ≤ target * 200 <;> simp [h3]
  · by_cases h1 : target ≤ current
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : current * 100 ≥ target * 75
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : current * 100 ≥ target * 50 <;> simp [h3]
  · by_cases h1 : current = target
    · simp [h1]
    · simp only [h1, beq_iff_eq, ↓reduceIte]
      by_cases h0 : target = 0
      · subst h0; by_cases hEq : current = 1 <;> simp [hEq]
      · simp only [h0, ↓reduceIte]
        by_cases h2 : absDiff current target * 100 ≤ target * 25
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : absDiff current target * 100 ≤ target * 50 <;> simp [h3]

/-- For `.le` key results, increasing `current` never improves `KrStatus.rank`. -/
theorem deriveStatus_le_mono (target c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    (deriveStatus .le target c₁).rank ≤ (deriveStatus .le target c₂).rank := by
  unfold deriveStatus
  by_cases h1 : c₁ ≤ target
  · simp [h1, KrStatus.rank]
  · have h1' : ¬ (c₂ ≤ target) := by omega
    simp only [h1, h1', ↓reduceIte]
    by_cases h0 : target = 0
    · subst h0
      by_cases hc1 : c₁ = 1 <;> by_cases hc2 : c₂ = 1 <;> simp [hc1, hc2, KrStatus.rank] <;> omega
    · simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases h2a : c₁ * 100 ≤ target * 125
      · by_cases h2b : c₂ * 100 ≤ target * 125
        · simp [h2a, h2b, KrStatus.rank]
        · by_cases h3b : c₂ * 100 ≤ target * 200 <;> simp [h2a, h2b, h3b, KrStatus.rank]
      · have h2b : ¬ (c₂ * 100 ≤ target * 125) := by omega
        by_cases h3a : c₁ * 100 ≤ target * 200
        · by_cases h3b : c₂ * 100 ≤ target * 200 <;> simp [h2a, h2b, h3a, h3b, KrStatus.rank]
        · have h3b : ¬ (c₂ * 100 ≤ target * 200) := by omega
          simp [h2a, h2b, h3a, h3b, KrStatus.rank]

/-- For `.ge` key results, increasing `current` never worsens `KrStatus.rank`. -/
theorem deriveStatus_ge_mono (target c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    (deriveStatus .ge target c₂).rank ≤ (deriveStatus .ge target c₁).rank := by
  unfold deriveStatus
  by_cases h1b : target ≤ c₂
  · simp [h1b, KrStatus.rank]
  · have h1a : ¬ (target ≤ c₁) := by omega
    simp only [h1a, h1b, ↓reduceIte]
    by_cases h2b : c₂ * 100 ≥ target * 75
    · by_cases h2a : c₁ * 100 ≥ target * 75
      · simp [h2a, h2b, KrStatus.rank]
      · by_cases h3a : c₁ * 100 ≥ target * 50 <;> simp [h2a, h2b, h3a, KrStatus.rank]
    · have h2a : ¬ (c₁ * 100 ≥ target * 75) := by omega
      by_cases h3b : c₂ * 100 ≥ target * 50
      · by_cases h3a : c₁ * 100 ≥ target * 50 <;> simp [h2a, h2b, h3a, h3b, KrStatus.rank]
      · have h3a : ¬ (c₁ * 100 ≥ target * 50) := by omega
        simp [h2a, h2b, h3a, h3b, KrStatus.rank]

/-- Terminal initiatives (`completed`, `abandoned`) always derive `.none`. -/
theorem deriveNextStep_terminal_none (ctx : InitiativeContext)
    (hterm : ctx.status.isTerminal = true) :
    deriveNextStep ctx = .none := by
  cases hst : ctx.status <;> simp [InitiativeStatus.isTerminal, hst] at hterm
  · simp [deriveNextStep, hst]
  · simp [deriveNextStep, hst]

/-- Initiatives in `waitingDecision` always derive `.waitForAsk`. -/
theorem deriveNextStep_waiting_decision (ctx : InitiativeContext)
    (hw : ctx.status = .waitingDecision) :
    deriveNextStep ctx = .waitForAsk := by
  simp [deriveNextStep, hw]

/-- An active initiative with ready/queued items and no ask/upstream blocker derives `.dispatchReady`. -/
theorem deriveNextStep_active_dispatch (ctx : InitiativeContext)
    (hact : ctx.status = .active)
    (hask : ctx.hasOpenAsk = false)
    (hwait : ctx.waitingOnKind ≠ .ask ∧ ctx.waitingOnKind ≠ .upstreamProject)
    (htot : ctx.totalItems > 0)
    (hrq : ctx.readyItems > 0 ∨ ctx.queuedItems > 0) :
    deriveNextStep ctx = .dispatchReady := by
  have h1 : (ctx.waitingOnKind == .ask) = false := beq_false_of_ne hwait.1
  have h2 : (ctx.waitingOnKind == .upstreamProject) = false := beq_false_of_ne hwait.2
  have h3 : (ctx.totalItems == 0) = false := beq_false_of_ne (Nat.ne_of_gt htot)
  have h4 : (decide (ctx.readyItems > 0) || decide (ctx.queuedItems > 0)) = true := by
    rcases hrq with h | h <;> simp [h]
  simp [deriveNextStep, hact, hask, h1, h2, h3, h4]

/-- An active initiative with all items terminal (and at least one landed) derives `.close`. -/
theorem deriveNextStep_active_close (ctx : InitiativeContext)
    (hact : ctx.status = .active)
    (hask : ctx.hasOpenAsk = false)
    (hwait : ctx.waitingOnKind ≠ .ask ∧ ctx.waitingOnKind ≠ .upstreamProject)
    (htot : ctx.totalItems > 0)
    (hnone : ctx.readyItems = 0 ∧ ctx.queuedItems = 0 ∧ ctx.claimedItems = 0 ∧ ctx.blockedItems = 0)
    (hdone : ctx.landedItems + ctx.cancelledItems = ctx.totalItems)
    (hland : ctx.landedItems > 0) :
    deriveNextStep ctx = .close := by
  have h1 : (ctx.waitingOnKind == .ask) = false := beq_false_of_ne hwait.1
  have h2 : (ctx.waitingOnKind == .upstreamProject) = false := beq_false_of_ne hwait.2
  have h3 : (ctx.totalItems == 0) = false := beq_false_of_ne (Nat.ne_of_gt htot)
  simp [deriveNextStep, hact, hask, h1, h2, h3, hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2, hdone, hland]

/-! ## JSON Round-Trip Theorems (`LeanJson.Compat`) -/

theorem json_roundtrip_comparator (c : Comparator) :
    (fromJson? (toJson c) : Except String Comparator) = .ok c := by
  cases c <;> rfl

theorem json_roundtrip_krStatus (s : KrStatus) :
    (fromJson? (toJson s) : Except String KrStatus) = .ok s := by
  cases s <;> rfl

theorem json_roundtrip_keyResult (kr : KeyResult) :
    (fromJson? (toJson kr) : Except String KeyResult) = .ok kr := by
  cases kr with
  | mk metricKey label comparator target current unit status =>
    simp +decide [toJson, fromJson?, KeyResult.toJson, KeyResult.fromJson?,
      Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
      Json.getStr?, Json.getNat?, JsonNumber.fromNat, pure, Except.pure, bind, Except.bind,
      Except.toOption, Option.getD]
    have hc : Comparator.ofWire comparator.wire = .ok comparator := by cases comparator <;> rfl
    have hs : KrStatus.ofWire status.wire = .ok status := by cases status <;> rfl
    simp [hc, hs]; rfl

/-! ## Non-Vacuity Witnesses -/

example : deriveStatus .le 100 80 = .met := by decide
example : deriveStatus .le 100 115 = .onTrack := by decide
example : deriveStatus .le 100 160 = .atRisk := by decide
example : deriveStatus .le 100 250 = .red := by decide
example : deriveStatus .ge 10 10 = .met := by decide
example : deriveStatus .ge 10 8 = .onTrack := by decide
example : deriveStatus .ge 10 5 = .atRisk := by decide
example : deriveStatus .ge 10 2 = .red := by decide
example : deriveStatus .eq 0 0 = .met := by decide
example : deriveStatus .eq 0 1 = .atRisk := by decide
example : deriveStatus .eq 0 2 = .red := by decide

example :
    (KeyResult.mkDerived "block_rate_pm" "Block rate" .le 100 80 "permille").status = .met := by
  decide

example :
    deriveNextStep ⟨.completed, .none, false, 3, 0, 0, 0, 0, 3, 0⟩ = .none :=
  deriveNextStep_terminal_none _ rfl

example :
    deriveNextStep ⟨.waitingDecision, .ask, true, 2, 1, 0, 0, 0, 1, 0⟩ = .waitForAsk :=
  deriveNextStep_waiting_decision _ rfl

example :
    deriveNextStep ⟨.active, .none, false, 4, 2, 0, 1, 0, 1, 0⟩ = .dispatchReady :=
  deriveNextStep_active_dispatch _ rfl rfl ⟨by decide, by decide⟩ (by decide) (Or.inl (by decide))

example :
    deriveNextStep ⟨.active, .none, false, 3, 0, 0, 0, 0, 2, 1⟩ = .close :=
  deriveNextStep_active_close _ rfl rfl ⟨by decide, by decide⟩ (by decide)
    ⟨rfl, rfl, rfl, rfl⟩ rfl (by decide)

end LungSpec.KeyResults
