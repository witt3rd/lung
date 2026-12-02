import LungSpec.ImpactClasses
import LungSpec.ImpactFloors
import LungSpec.Spend
/-! # LungSpec.ImpactWindow: windowed Spend.Pico & Reach anti-splitting (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Prevents action splitting (`docs/studies/impact/model.md` §5, `docs/studies/impact/learning.md` §5,
`docs/studies/impact/libraries.md` §3.1 `VbmImpact.Window`):
an agent cannot split one costly or wide-blast-radius action into many small autonomous ones to stay
below `cut` or `Spend.Limits.allowance`/`fuse`.

## Design
1. **Window key (`WindowKey`)**: `(identity, project, actionClass)` scopes the active observation
   window.
2. **Ordinal `Reach`**: `self (0) | team (1) | outsiders (2)`, matching `VbmImpact.Risk.Reach`, with
   monotonic `Reach.worst` composition.
3. **Cumulative window state (`WindowState`, `WindowState.record`)**:
   - Accumulates `totalCostPico : Spend.Pico` (exact picodollars, never floats) and flags
     `unpriced : Bool` (if any action in the window has `costPico = none` or `unknownCost = true`,
     the whole window fails closed to unpriced/overCap).
   - Tracks `count : Nat`, `maxSingleRank : Nat`, and `worstReach : Reach`.
   - Computes **combined windowed risk rank (`windowedRank`)**:
     - `4` (`unbounded`) when `st.anyFloored` or `isWindowOverCap policy st` holds.
     - Otherwise `min 4 (max st.maxSingleRank (min 3 (st.maxSingleRank + windowAggravation policy st)))`,
       which is always `≤ 4` and monotone under `WindowState.record`.
4. **Routing (`routeWindowed`)**:
   - Any floor, cumulative over-cap (`totalCostPico ≥ fuse` / `charterEnvelopePico`), or `unpriced`
     entry routes strictly to `.human`.
   - Otherwise routes at `windowedRank`, so once a split sequence's combined rank reaches `min cut 3`,
     the next action is reserved (`≠ .agent`).

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
incubating: candidate vbm-impact (`VbmImpact.Window` core accumulation; lung `Spend.Pico`/`ImpactFloors`
bindings stay in `LungSpec`).

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `windowedRank_le_four`: `windowedRank policy st ≤ 4` for every `WindowState`.
- `windowedRank_mono`: recording an additional `WindowEntry` never lowers `windowedRank`.
- `windowed_unpriced_floored`: any `none` cost or `unknownCost = true` in the window yields
  `windowedRank = 4` and `routeWindowed = .human`.
- `windowed_fuse_floored`: cumulative `totalCostPico ≥ fuse` (or `charterEnvelopePico`) yields
  `windowedRank = 4` and `routeWindowed = .human`.
- `windowed_floor_preserves_human`: any floored entry in the window forces `routeWindowed = .human`.
- `split_eventually_reserves`: repeated actions with positive `costPico` eventually cross `fuse`
  (within `n` steps where `n * cost ≥ fuse`) and reserve strictly to `.human` (and crossing `allowance`
  lifts `windowAggravation`), defeating action splitting.
-/

namespace LungSpec.ImpactWindow

open LungSpec.ImpactClasses
open LungSpec.ImpactFloors
open LungSpec.Spend

/-- Blast radius of an action (`VbmImpact.Risk.Reach` mirror). -/
inductive Reach where
  | self
  | team
  | outsiders
  deriving DecidableEq, Repr

/-- Ordinal rank of `Reach`: `self = 0`, `team = 1`, `outsiders = 2`. -/
def Reach.rank : Reach → Nat
  | .self      => 0
  | .team      => 1
  | .outsiders => 2

/-- Worst of two `Reach` values by ordinal rank. -/
def Reach.worst (a b : Reach) : Reach :=
  if a.rank ≤ b.rank then b else a

/-- Window key scoping anti-splitting accumulation (`(identity, project, actionClass)`). -/
structure WindowKey where
  identity    : String
  project     : String
  actionClass : ActionClass
  deriving DecidableEq, Repr

/-- One action entry recorded in the active observation window. -/
structure WindowEntry where
  assessedRank : Nat
  costPico     : Option Pico
  unknownCost  : Bool := false
  reach        : Reach := .self
  floored      : Bool := false
  deriving DecidableEq, Repr

/-- Accumulated state over an active observation window for a `WindowKey`. -/
structure WindowState where
  count         : Nat := 0
  totalCostPico : Pico := 0
  unpriced      : Bool := false
  maxSingleRank : Nat := 0
  worstReach    : Reach := .self
  anyFloored    : Bool := false
  deriving DecidableEq, Repr

/-- Empty window state at the start of an observation window. -/
def WindowState.empty : WindowState := {}

/-- Record one `WindowEntry` into `WindowState` (monotone accumulation). -/
def WindowState.record (st : WindowState) (e : WindowEntry) : WindowState :=
  { count         := st.count + 1
  , totalCostPico := st.totalCostPico + e.costPico.getD 0
  , unpriced      := st.unpriced || e.unknownCost || e.costPico.isNone
  , maxSingleRank := max st.maxSingleRank (min e.assessedRank 4)
  , worstReach    := Reach.worst st.worstReach e.reach
  , anyFloored    := st.anyFloored || e.floored }

/-- Fold a list of entries into a `WindowState`. -/
def WindowState.ofList (entries : List WindowEntry) : WindowState :=
  entries.foldl WindowState.record WindowState.empty

/-- Record `n` identical entries into `WindowState`. -/
def WindowState.recordRepeat (st : WindowState) (e : WindowEntry) : Nat → WindowState
  | 0     => st
  | n + 1 => WindowState.recordRepeat (st.record e) e n

/-- Whether the cumulative window state hits a cap or unpriced floor. -/
def isWindowOverCap (policy : FloorPolicy) (st : WindowState) : Bool :=
  st.unpriced ||
  policy.spendLimits.fuse ≤ st.totalCostPico ||
  match policy.charterEnvelopePico with
  | some env => env ≤ st.totalCostPico
  | none     => false

/-- Monotone aggravation lift from cumulative window spend, blast radius, and split count.
Every crossing contributes non-negatively and caps at `2`. -/
def windowAggravation (policy : FloorPolicy) (st : WindowState) : Nat :=
  let spendLift :=
    if policy.spendLimits.allowance ≤ st.totalCostPico then 1 else 0
  let countLift :=
    if 2 ≤ st.count && 1 ≤ st.worstReach.rank then 1
    else if 3 ≤ st.count then 1
    else 0
  min 2 (spendLift + countLift)

/-- Combined windowed risk rank (`0..4`).
- `4` (`unbounded`) when `st.anyFloored` or `isWindowOverCap policy st` holds.
- Otherwise `min 4 (max st.maxSingleRank (min 3 (st.maxSingleRank + windowAggravation policy st)))`. -/
def windowedRank (policy : FloorPolicy) (st : WindowState) : Nat :=
  if st.anyFloored || isWindowOverCap policy st then 4
  else min 4 (max st.maxSingleRank (min 3 (st.maxSingleRank + windowAggravation policy st)))

/-- Route an action after recording `e` into the prior window `st`.
Any floor, cumulative over-cap, or unpriced entry routes strictly to `.human`;
otherwise routes via `windowedRank` against `min cut 3`. -/
def routeWindowed (policy : FloorPolicy) (cut : Nat) (c : ActionClass)
    (st : WindowState) (e : WindowEntry) : Route :=
  let st' := st.record e
  if st'.anyFloored || isWindowOverCap policy st' || isFloored policy.classPolicy c then .human
  else
    let r := windowedRank policy st'
    if r < min cut 3 then .agent
    else if policy.classPolicy.delegateMayAnswer then .delegate
    else .human

/-! ## Theorems -/

theorem Reach.worst_rank_ge_left (a b : Reach) : a.rank ≤ (Reach.worst a b).rank := by
  unfold Reach.worst
  split <;> omega

theorem Reach.worst_rank_ge_right (a b : Reach) : b.rank ≤ (Reach.worst a b).rank := by
  unfold Reach.worst
  split <;> omega

theorem windowedRank_le_four (policy : FloorPolicy) (st : WindowState) :
    windowedRank policy st ≤ 4 := by
  unfold windowedRank
  split <;> omega

theorem windowAggravation_mono {policy : FloorPolicy} {st st' : WindowState}
    (hc : st.count ≤ st'.count)
    (ht : st.totalCostPico ≤ st'.totalCostPico)
    (hr : st.worstReach.rank ≤ st'.worstReach.rank) :
    windowAggravation policy st ≤ windowAggravation policy st' := by
  unfold windowAggravation
  have h1 : (if policy.spendLimits.allowance ≤ st.totalCostPico then 1 else 0) ≤
            (if policy.spendLimits.allowance ≤ st'.totalCostPico then 1 else 0) := by
    by_cases ha : policy.spendLimits.allowance ≤ st.totalCostPico
    · have ha' : policy.spendLimits.allowance ≤ st'.totalCostPico := Nat.le_trans ha ht
      simp [ha, ha']
    · simp only [ha, ite_false]
      split <;> omega
  have h2 : (if 2 ≤ st.count && 1 ≤ st.worstReach.rank then 1
             else if 3 ≤ st.count then 1 else 0) ≤
            (if 2 ≤ st'.count && 1 ≤ st'.worstReach.rank then 1
             else if 3 ≤ st'.count then 1 else 0) := by
    by_cases hA : (2 ≤ st.count && 1 ≤ st.worstReach.rank) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
      have hA' : (2 ≤ st'.count && 1 ≤ st'.worstReach.rank) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      simp [hA, hA']
    · simp only [hA, Bool.false_eq_true, ite_false]
      by_cases hB : 3 ≤ st.count
      · have hB' : 3 ≤ st'.count := Nat.le_trans hB hc
        simp only [hB, ite_true, hB']
        by_cases hA' : (2 ≤ st'.count && 1 ≤ st'.worstReach.rank) = true
        · simp [hA']
        · simp [hA']
      · simp only [hB, ite_false]
        exact Nat.zero_le _
  dsimp only
  omega

/-- **Monotonicity**: recording an additional `WindowEntry` never lowers `windowedRank`. -/
theorem windowedRank_mono (policy : FloorPolicy) (st : WindowState) (e : WindowEntry) :
    windowedRank policy st ≤ windowedRank policy (st.record e) := by
  have hc : st.count ≤ (st.record e).count := by simp [WindowState.record]
  have ht : st.totalCostPico ≤ (st.record e).totalCostPico := by simp [WindowState.record]
  have hr : st.worstReach.rank ≤ (st.record e).worstReach.rank := by
    simp only [WindowState.record]
    exact Reach.worst_rank_ge_left st.worstReach e.reach
  have hm : st.maxSingleRank ≤ (st.record e).maxSingleRank := by
    simp only [WindowState.record]
    exact Nat.le_max_left _ _
  have hagg : windowAggravation policy st ≤ windowAggravation policy (st.record e) :=
    windowAggravation_mono hc ht hr
  have hover : isWindowOverCap policy st = true →
      isWindowOverCap policy (st.record e) = true := by
    intro h
    unfold isWindowOverCap at *
    simp only [WindowState.record, Bool.or_eq_true, decide_eq_true_eq] at *
    rcases h with (hu | hfuse) | hch
    · left; left; simp [hu]
    · left; right; exact decide_eq_true (Nat.le_trans hfuse (Nat.le_add_right _ _))
    · right
      cases henv : policy.charterEnvelopePico with
      | none => simp [henv] at hch
      | some env =>
        simp only [henv] at hch ⊢
        exact decide_eq_true (Nat.le_trans (of_decide_eq_true hch) (Nat.le_add_right _ _))
  have hfl : st.anyFloored = true → (st.record e).anyFloored = true := by
    intro h; simp [WindowState.record, h]
  unfold windowedRank
  by_cases h1 : (st.anyFloored || isWindowOverCap policy st) = true
  · have h2 : ((st.record e).anyFloored || isWindowOverCap policy (st.record e)) = true := by
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hf | ho
      · left; exact hfl hf
      · right; exact hover ho
    simp [h1, h2]
  · by_cases h2 : ((st.record e).anyFloored || isWindowOverCap policy (st.record e)) = true
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      omega

/-- **Unpriced entry floor**: any `costPico = none` or `unknownCost = true` forces
`windowedRank = 4` and `routeWindowed = .human`. -/
theorem windowed_unpriced_floored (policy : FloorPolicy) (cut : Nat) (c : ActionClass)
    (st : WindowState) (e : WindowEntry)
    (h : e.unknownCost = true ∨ e.costPico = none) :
    isWindowOverCap policy (st.record e) = true ∧
    windowedRank policy (st.record e) = 4 ∧
    routeWindowed policy cut c st e = .human := by
  have hunp : (st.record e).unpriced = true := by
    rcases h with hu | hn
    · simp [WindowState.record, hu]
    · simp [WindowState.record, hn]
  have hover : isWindowOverCap policy (st.record e) = true := by
    simp [isWindowOverCap, hunp]
  refine ⟨hover, ?_, ?_⟩
  · simp [windowedRank, hover]
  · simp [routeWindowed, hover]

/-- **Cumulative fuse / charter envelope floor**: when cumulative `totalCostPico` reaches
`spendLimits.fuse` or `charterEnvelopePico`, `windowedRank = 4` and `routeWindowed = .human`. -/
theorem windowed_fuse_floored (policy : FloorPolicy) (cut : Nat) (c : ActionClass)
    (st : WindowState) (e : WindowEntry)
    (h : policy.spendLimits.fuse ≤ (st.record e).totalCostPico ∨
         ∃ env, policy.charterEnvelopePico = some env ∧ env ≤ (st.record e).totalCostPico) :
    isWindowOverCap policy (st.record e) = true ∧
    windowedRank policy (st.record e) = 4 ∧
    routeWindowed policy cut c st e = .human := by
  have hover : isWindowOverCap policy (st.record e) = true := by
    rcases h with hfuse | ⟨env, henv, hlim⟩
    · simp [isWindowOverCap, hfuse]
    · simp [isWindowOverCap, henv, hlim]
  refine ⟨hover, ?_, ?_⟩
  · simp [windowedRank, hover]
  · simp [routeWindowed, hover]

/-- Any floored entry in the window forces `routeWindowed = .human` at every cut. -/
theorem windowed_floor_preserves_human (policy : FloorPolicy) (cut : Nat) (c : ActionClass)
    (st : WindowState) (e : WindowEntry) (h : st.anyFloored = true ∨ e.floored = true) :
    (st.record e).anyFloored = true ∧
    windowedRank policy (st.record e) = 4 ∧
    routeWindowed policy cut c st e = .human := by
  have hfl : (st.record e).anyFloored = true := by
    rcases h with hs | he
    · simp [WindowState.record, hs]
    · simp [WindowState.record, he]
  refine ⟨hfl, ?_, ?_⟩
  · simp [windowedRank, hfl]
  · simp [routeWindowed, hfl]

theorem recordRepeat_totalCostPico (st : WindowState) (e : WindowEntry) (n : Nat) :
    (WindowState.recordRepeat st e n).totalCostPico = st.totalCostPico + n * e.costPico.getD 0 := by
  induction n generalizing st with
  | zero => simp [WindowState.recordRepeat]
  | succ k ih =>
    simp only [WindowState.recordRepeat]
    rw [ih (st.record e)]
    simp only [WindowState.record]
    rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (k * e.costPico.getD 0) (e.costPico.getD 0), ← Nat.add_assoc]

/-- **Anti-splitting**: repeating an action with positive `costPico = some cost` (`0 < cost`)
eventually crosses `spendLimits.fuse` within `n + 1` steps (`policy.spendLimits.fuse ≤ (n + 1) * cost`),
forcing `routeWindowed = .human`. -/
theorem split_eventually_reserves (policy : FloorPolicy) (cut : Nat) (c : ActionClass)
    (st : WindowState) (e : WindowEntry) (cost n : Nat)
    (hcost : e.costPico = some cost)
    (hreach : policy.spendLimits.fuse ≤ st.totalCostPico + (n + 1) * cost) :
    routeWindowed policy cut c (WindowState.recordRepeat st e n) e = .human := by
  have htot : ((WindowState.recordRepeat st e n).record e).totalCostPico =
      st.totalCostPico + (n + 1) * cost := by
    simp only [WindowState.record, recordRepeat_totalCostPico, hcost, Option.getD_some]
    rw [Nat.succ_mul, Nat.add_assoc]
  have hfuse : policy.spendLimits.fuse ≤ ((WindowState.recordRepeat st e n).record e).totalCostPico := by
    rw [htot]
    exact hreach
  exact (windowed_fuse_floored policy cut c (WindowState.recordRepeat st e n) e (Or.inl hfuse)).2.2

/-! ## Non-vacuity witnesses (concrete 3-item split sequence crossing `cut`) -/

private def sampleFloorPolicy : FloorPolicy :=
  { classPolicy := { delegateMayAnswer := true }
  , protectedPaths := [".land/", "scripts/tier1.sh"]
  , spendLimits := { allowance := 1000, fuse := 3000 }
  , charterEnvelopePico := none }

private def splitItem : WindowEntry :=
  { assessedRank := 1
  , costPico := some 500
  , unknownCost := false
  , reach := .team
  , floored := false }

/-- Concrete 3-item split sequence:
- Item 1 (`500` pico, `team`, rank `1`) is `.agent` at `cut = 2` (`windowedRank = 1`).
- Item 2 (`1000` pico cumulative ≥ `allowance`, `count = 2`, `reach = .team`) lifts
  `windowAggravation = 2`, reaching `windowedRank = 3 ≥ 2`, so it reserves (`.delegate`).
- Item 3 (`1500` pico cumulative) stays reserved (`.delegate`), and reaching `fuse = 3000`
  routes strictly to `.human`. -/
example :
    let st1 := WindowState.empty.record splitItem
    let st2 := st1.record splitItem
    let st6 := WindowState.recordRepeat WindowState.empty splitItem 5
    routeWindowed sampleFloorPolicy 2 .codeLand WindowState.empty splitItem = .agent ∧
    windowedRank sampleFloorPolicy st1 = 1 ∧
    windowedRank sampleFloorPolicy st2 = 3 ∧
    routeWindowed sampleFloorPolicy 2 .codeLand st1 splitItem = .delegate ∧
    routeWindowed sampleFloorPolicy 2 .codeLand st2 splitItem = .delegate ∧
    routeWindowed sampleFloorPolicy 3 .codeLand st6 splitItem = .human := by
  decide +kernel

/-- Unpriced entry (`costPico = none`) in the window forces `.human` even at `cut = 3`. -/
example :
    let unpricedItem := { splitItem with costPico := none }
    routeWindowed sampleFloorPolicy 3 .codeLand WindowState.empty unpricedItem = .human := by
  decide +kernel

end LungSpec.ImpactWindow
