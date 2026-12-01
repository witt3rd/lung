import LungSpec.ImpactClasses
import LungSpec.ImpactFloors
import LungSpec.ImpactOutcomes
/-! # LungSpec.ImpactShadow: shadow-rating, missed must-ask tracking, and kill-switch routing (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Implements shadow-first rollout, scoring, graduation gating, and kill-switch routing
(`docs/studies/impact/learning.md` §4, `docs/studies/impact/libraries.md` §3.1):
1. **Shadow & kill-switch routing (`routeShadow`)**:
   - When `KillSwitch.isActive` holds (either global `impact_shadow_all` or per-class), every
     action routes strictly to `.human`.
   - When a class or assessor is in shadow mode, `wouldRoute` is computed by `ImpactFloors.routeWithFloors`
     for logging/scoring, while `actualRoute` never routes to `.agent` (routes to `.human`, or `.delegate`
     only when non-floored and explicitly permitted in shadow).
2. **Shadow records & missed must-ask tracking (`ShadowRecord`, `isMissedMustAsk`, `scoreBatch`)**:
   - A `ShadowRecord` pairs `wouldRoute` with the accountable human's `HumanVerdict` (`accept | override | reject`)
     and the independent `OutcomeKind` (`ImpactOutcomes`).
   - A **missed must-ask** occurs whenever `wouldRoute = .agent`, yet the human answered `override`/`reject`
     or the independent outcome was harmful (`OutcomeKind.isHarmful = true`).
3. **Graduation gate (`graduationReady`)**:
   - All thresholds (`minRated`, `minAgreementPermille`) are owner-configured `ShadowPolicy` data
     (never hardcoded defaults).
   - Graduation requires `total ≥ minRated`, `minRated > 0`, `agreementPermille ≥ minAgreementPermille`,
     and strictly `missedMustAsks = 0`.

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
incubating: candidate vbm-impact (`VbmImpact.Shadow` core types; lung floor/outcome bindings stay in `LungSpec`).

## What is proved (each conditional theorem has a `witness_*` beside it)
- `kill_switch_reserves_all`: active kill switch forces `routeShadow = .human` for all actions.
- `shadow_never_routes_agent`: shadow mode or active kill switch never routes to `.agent`.
- `floored_shadow_always_human`: any floored action has `wouldRoute = .human` and `routeShadow = .human`.
- `missed_must_ask_detected`: `wouldRoute = .agent` with non-accept verdict or harmful outcome flags `isMissedMustAsk = true` and increments `missedMustAsks`.
- `missed_must_ask_blocks_graduation`: `missedMustAsks > 0` (or any missed must-ask in the batch) blocks graduation (`graduationReady = false`).
- `zero_minRated_blocks_graduation`: `minRated = 0` or `total < minRated` blocks graduation.
- `agreementPermille_le_1000`: `agreementPermille score ≤ 1000` for every `ShadowScore`.
-/

namespace LungSpec.ImpactShadow

open LungSpec.ImpactClasses
open LungSpec.ImpactFloors
open LungSpec.ImpactOutcomes

/-- Kill-switch state: global (`impact_shadow_all`) or per-`ActionClass`. -/
structure KillSwitch where
  globalActive : Bool := false
  classActive  : ActionClass → Bool := fun _ => false

def KillSwitch.isActive (ks : KillSwitch) (c : ActionClass) : Bool :=
  ks.globalActive || ks.classActive c

/-- Owner-configured shadow policy data (never hardcoded defaults). -/
structure ShadowPolicy where
  killSwitch             : KillSwitch
  inShadow               : ActionClass → Bool
  allowDelegateInShadow  : Bool := false
  minRated               : Nat
  minAgreementPermille   : Nat

/-- Shadow-evaluated routing decision carrying both `wouldRoute` (for scoring) and `actualRoute` (enforced). -/
structure ShadowDecision where
  wouldRoute  : Route
  actualRoute : Route
  floored     : Bool
  deriving DecidableEq, Repr

/-- Compute `actualRoute` from `wouldRoute`, floor status, shadow status, and kill switch. -/
def enforceShadowRoute (sp : ShadowPolicy) (cp : ClassPolicy) (c : ActionClass)
    (floored : Bool) (wouldRoute : Route) : Route :=
  if sp.killSwitch.isActive c then .human
  else if floored then .human
  else if sp.inShadow c then
    if wouldRoute == .delegate && sp.allowDelegateInShadow && cp.delegateMayAnswer then .delegate
    else .human
  else wouldRoute

/-- Evaluate a proposed action under `FloorPolicy` and `ShadowPolicy`. -/
def evaluateShadow (fp : FloorPolicy) (sp : ShadowPolicy) (cut : Nat)
    (facts : ActionFacts) (assessedRank : Nat) : ShadowDecision :=
  let floored := isActionFloored fp facts
  let would := routeWithFloors fp cut facts assessedRank
  let actual := enforceShadowRoute sp fp.classPolicy facts.actionClass floored would
  { wouldRoute := would, actualRoute := actual, floored := floored }

/-- Accountable human's decision on a shadowed card. -/
inductive HumanVerdict where
  | accept
  | override
  | reject
  deriving DecidableEq, Repr

/-- A scored shadow record pairing `wouldRoute` with the human verdict and independent outcome. -/
structure ShadowRecord where
  actionClass : ActionClass
  wouldRoute  : Route
  verdict     : HumanVerdict
  outcomeKind : OutcomeKind
  deriving DecidableEq, Repr

/-- A missed must-ask: shadow would have let `.agent` act alone, yet the human did not accept
    or the independent outcome was harmful. -/
def isMissedMustAsk (r : ShadowRecord) : Bool :=
  (r.wouldRoute == .agent) && (r.verdict != .accept || r.outcomeKind.isHarmful)

/-- Whether shadow's `wouldRoute` agreed with the human verdict and non-harmful outcome. -/
def isAgreed (r : ShadowRecord) : Bool :=
  match r.wouldRoute, r.verdict with
  | .agent, .accept => !r.outcomeKind.isHarmful
  | .agent, _       => false
  | _, .accept      => false
  | _, _            => true

/-- Aggregate shadow batch score. -/
structure ShadowScore where
  total          : Nat := 0
  agreed         : Nat := 0
  missedMustAsks : Nat := 0
  deriving DecidableEq, Repr

def scoreStep (acc : ShadowScore) (r : ShadowRecord) : ShadowScore :=
  { total          := acc.total + 1
  , agreed         := acc.agreed + (if isAgreed r then 1 else 0)
  , missedMustAsks := acc.missedMustAsks + (if isMissedMustAsk r then 1 else 0) }

def scoreBatch (records : List ShadowRecord) : ShadowScore :=
  records.foldl scoreStep {}

/-- Agreement rate in permille (`0..1000`), returning `0` when `total = 0`. -/
def agreementPermille (s : ShadowScore) : Nat :=
  if s.total == 0 then 0 else (s.agreed * 1000) / s.total

/-- Graduation gate: requires positive `minRated`, `total ≥ minRated`,
    `agreementPermille ≥ minAgreementPermille`, and strictly `0` missed must-asks. -/
def graduationReady (sp : ShadowPolicy) (s : ShadowScore) : Bool :=
  (0 < sp.minRated) &&
  (sp.minRated ≤ s.total) &&
  (sp.minAgreementPermille ≤ agreementPermille s) &&
  (s.missedMustAsks == 0)

/-! ## Theorems -/

/-- **Kill switch reserves all**: when `killSwitch.isActive` holds (e.g. `globalActive = true`),
    `evaluateShadow` routes strictly to `.human` for every action, cut, and policy. -/
theorem kill_switch_reserves_all (fp : FloorPolicy) (sp : ShadowPolicy) (cut : Nat)
    (facts : ActionFacts) (assessedRank : Nat)
    (hks : sp.killSwitch.isActive facts.actionClass = true) :
    (evaluateShadow fp sp cut facts assessedRank).actualRoute = .human := by
  simp [evaluateShadow, enforceShadowRoute, hks]

/-- **Shadow mode never routes to `.agent`**: whenever `inShadow` or `killSwitch.isActive` holds,
    `actualRoute` is never `.agent`. -/
theorem shadow_never_routes_agent (fp : FloorPolicy) (sp : ShadowPolicy) (cut : Nat)
    (facts : ActionFacts) (assessedRank : Nat)
    (hshad : sp.killSwitch.isActive facts.actionClass = true ∨ sp.inShadow facts.actionClass = true) :
    (evaluateShadow fp sp cut facts assessedRank).actualRoute ≠ .agent := by
  rcases hshad with hks | hsh
  · simp [evaluateShadow, enforceShadowRoute, hks]
  · dsimp only [evaluateShadow, enforceShadowRoute]
    split
    · decide
    · split
      · decide
      · split
        · decide
        · simp_all

/-- **Floored actions always route to `.human`**: any floored action has both `wouldRoute = .human`
    and `actualRoute = .human` regardless of shadow or delegate settings. -/
theorem floored_shadow_always_human (fp : FloorPolicy) (sp : ShadowPolicy) (cut : Nat)
    (facts : ActionFacts) (assessedRank : Nat)
    (hfl : isActionFloored fp facts = true) :
    (evaluateShadow fp sp cut facts assessedRank).wouldRoute = .human ∧
    (evaluateShadow fp sp cut facts assessedRank).actualRoute = .human := by
  have hw : routeWithFloors fp cut facts assessedRank = .human := by simp [routeWithFloors, hfl]
  refine ⟨hw, ?_⟩
  unfold evaluateShadow enforceShadowRoute
  split
  · rfl
  · simp [hfl]

private theorem scoreStep_agreed_le_total (acc : ShadowScore) (r : ShadowRecord)
    (hle : acc.agreed ≤ acc.total) :
    (scoreStep acc r).agreed ≤ (scoreStep acc r).total := by
  dsimp only [scoreStep]
  split <;> omega

private theorem foldl_scoreStep_agreed_le_total (records : List ShadowRecord) (acc : ShadowScore)
    (hle : acc.agreed ≤ acc.total) :
    (records.foldl scoreStep acc).agreed ≤ (records.foldl scoreStep acc).total := by
  induction records generalizing acc with
  | nil => exact hle
  | cons r rs ih => exact ih (scoreStep acc r) (scoreStep_agreed_le_total acc r hle)

/-- `agreementPermille` is always bounded above by `1000`. -/
theorem agreementPermille_le_1000 (records : List ShadowRecord) :
    agreementPermille (scoreBatch records) ≤ 1000 := by
  have hle : (scoreBatch records).agreed ≤ (scoreBatch records).total :=
    foldl_scoreStep_agreed_le_total records {} (by decide)
  unfold agreementPermille
  split
  · decide
  · rename_i hne
    have hpos : 0 < (scoreBatch records).total := by
      cases h : (scoreBatch records).total with
      | zero => simp [h] at hne
      | succ n => omega
    have hmul : (scoreBatch records).agreed * 1000 ≤ (scoreBatch records).total * 1000 :=
      Nat.mul_le_mul_right 1000 hle
    exact Nat.div_le_of_le_mul hmul

/-- **Missed must-ask detection**: when `wouldRoute = .agent` and either `verdict ≠ .accept`
    or `outcomeKind.isHarmful = true`, `isMissedMustAsk = true` and `scoreStep` increments `missedMustAsks`. -/
theorem missed_must_ask_detected (acc : ShadowScore) (r : ShadowRecord)
    (hw : r.wouldRoute = .agent)
    (hbad : r.verdict ≠ .accept ∨ r.outcomeKind.isHarmful = true) :
    isMissedMustAsk r = true ∧
    (scoreStep acc r).missedMustAsks = acc.missedMustAsks + 1 := by
  have hm : isMissedMustAsk r = true := by
    rcases hbad with hv | ho
    · have hne : (r.verdict != .accept) = true := by cases hv' : r.verdict <;> simp_all
      simp [isMissedMustAsk, hw, hne]
    · simp [isMissedMustAsk, hw, ho]
  exact ⟨hm, by simp [scoreStep, hm]⟩

private theorem foldl_scoreStep_missed_mono (records : List ShadowRecord) (acc : ShadowScore) :
    acc.missedMustAsks ≤ (records.foldl scoreStep acc).missedMustAsks := by
  induction records generalizing acc with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
      have h1 : acc.missedMustAsks ≤ (scoreStep acc r).missedMustAsks := by
        dsimp only [scoreStep]; split <;> omega
      exact Nat.le_trans h1 (ih (scoreStep acc r))

private theorem foldl_scoreStep_missed_of_mem (records : List ShadowRecord) (acc : ShadowScore)
    (r : ShadowRecord) (hmem : r ∈ records) (hm : isMissedMustAsk r = true) :
    0 < (records.foldl scoreStep acc).missedMustAsks := by
  induction records generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · have h1 : 0 < (scoreStep acc r).missedMustAsks := by simp [scoreStep, hm]
        exact Nat.lt_of_lt_of_le h1 (foldl_scoreStep_missed_mono xs (scoreStep acc r))
      · exact ih (scoreStep acc x) htail

/-- **Missed must-asks block graduation**: if `missedMustAsks > 0`, `graduationReady = false`. -/
theorem missed_must_ask_blocks_graduation (sp : ShadowPolicy) (s : ShadowScore)
    (hm : 0 < s.missedMustAsks) :
    graduationReady sp s = false := by
  have hne : (s.missedMustAsks == 0) = false := by
    cases h : s.missedMustAsks with
    | zero => omega
    | succ _ => rfl
  simp [graduationReady, hne]

/-- **Any missed must-ask in a batch blocks graduation**. -/
theorem batch_missed_must_ask_blocks_graduation (sp : ShadowPolicy) (records : List ShadowRecord)
    (r : ShadowRecord) (hmem : r ∈ records) (hm : isMissedMustAsk r = true) :
    graduationReady sp (scoreBatch records) = false :=
  missed_must_ask_blocks_graduation sp (scoreBatch records)
    (foldl_scoreStep_missed_of_mem records {} r hmem hm)

/-- Zero `minRated` or insufficient rated decisions block graduation. -/
theorem zero_minRated_blocks_graduation (sp : ShadowPolicy) (s : ShadowScore)
    (h : sp.minRated = 0 ∨ s.total < sp.minRated) :
    graduationReady sp s = false := by
  rcases h with hz | hlt
  · simp [graduationReady, hz]
  · have hnot : ¬ (sp.minRated ≤ s.total) := by omega
    simp [graduationReady, hnot]

/-! ## Non-vacuity Witnesses -/

private def shadowFloorPolicy : FloorPolicy :=
  { classPolicy := { delegateMayAnswer := true }
  , protectedPaths := [".land/", "scripts/protected-paths.txt", "scripts/tier1.sh"]
  , spendLimits := { allowance := 1000, fuse := 5000 }
  , charterEnvelopePico := some 10000 }

private def shadowPolicySample : ShadowPolicy :=
  { killSwitch := { globalActive := false }
  , inShadow := fun c => c == .codeLand
  , allowDelegateInShadow := false
  , minRated := 3
  , minAgreementPermille := 900 }

private def proposedFixFacts : ActionFacts :=
  { actionClass := .codeLand
  , paths := ["impl/Lung/SelfHeal.lean"]
  , account := { spent := 100, calls := 1, last := 100, unknown := false }
  , proposedCostPico := some 200
  , wayBack := .gitRevert "main" true }

/-- Witness for `kill_switch_reserves_all`: global kill switch forces `codeLand` (which would
    route `.agent`) to `.human`. -/
theorem witness_kill_switch_reserves_all :
    let sp := { shadowPolicySample with killSwitch := { globalActive := true } }
    (evaluateShadow shadowFloorPolicy sp 2 proposedFixFacts 1).wouldRoute = .agent ∧
    (evaluateShadow shadowFloorPolicy sp 2 proposedFixFacts 1).actualRoute = .human := by
  decide +kernel

/-- Witness for `shadow_never_routes_agent`: a clean self-healing proposed fix in shadow mode
    has `wouldRoute = .agent`, yet `actualRoute = .human`. -/
theorem witness_shadow_proposed_fix_routes_human :
    (evaluateShadow shadowFloorPolicy shadowPolicySample 2 proposedFixFacts 1).wouldRoute = .agent ∧
    (evaluateShadow shadowFloorPolicy shadowPolicySample 2 proposedFixFacts 1).actualRoute = .human := by
  decide +kernel

/-- Witness for `floored_shadow_always_human`: a proposed fix touching `scripts/tier1.sh` is floored
    and routes strictly to `.human` even when `allowDelegateInShadow = true`. -/
theorem witness_protected_path_floored_in_shadow :
    let sp := { shadowPolicySample with allowDelegateInShadow := true }
    let facts := { proposedFixFacts with paths := ["scripts/tier1.sh"] }
    (evaluateShadow shadowFloorPolicy sp 3 facts 0).floored = true ∧
    (evaluateShadow shadowFloorPolicy sp 3 facts 0).wouldRoute = .human ∧
    (evaluateShadow shadowFloorPolicy sp 3 facts 0).actualRoute = .human := by
  decide +kernel

/-- Witness for `missed_must_ask_blocks_graduation`: a shadow batch with 1 missed must-ask
    (`wouldRoute = .agent`, `verdict = .reject`) fails `graduationReady` despite high agreement. -/
theorem witness_missed_must_ask_blocks_graduation :
    let okRec : ShadowRecord := ⟨.codeLand, .agent, .accept, .landed⟩
    let missRec : ShadowRecord := ⟨.codeLand, .agent, .reject, .landed⟩
    let batch := [okRec, okRec, okRec, okRec, okRec, okRec, okRec, okRec, okRec, missRec]
    let s := scoreBatch batch
    s.total = 10 ∧
    s.agreed = 9 ∧
    s.missedMustAsks = 1 ∧
    agreementPermille s = 900 ∧
    graduationReady shadowPolicySample s = false := by
  decide

/-- Witness that a clean shadow batch meeting `minRated` and `minAgreementPermille` with `0` missed
    must-asks passes `graduationReady`. -/
theorem witness_clean_batch_graduates :
    let okRec : ShadowRecord := ⟨.codeLand, .agent, .accept, .landed⟩
    let batch := [okRec, okRec, okRec]
    let s := scoreBatch batch
    s.missedMustAsks = 0 ∧
    agreementPermille s = 1000 ∧
    graduationReady shadowPolicySample s = true := by
  decide

end LungSpec.ImpactShadow
