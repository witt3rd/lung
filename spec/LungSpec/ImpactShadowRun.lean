import LeanJson.Compat
import LungSpec.ImpactFloors
import LungSpec.ImpactJudge
import LungSpec.ImpactKey
import LungSpec.ImpactCard
import LungSpec.ImpactShadow
/-! # LungSpec.ImpactShadowRun: Slice 2 shadow-rating pipeline (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` / `VbmCard.*` until those libraries are born in `witt3rd/vbm`
and pinned in `.land/pins.lock`.

Composes `ImpactFloors`, `ImpactJudge`, `ImpactKey`, `ImpactCard`, and `ImpactShadow` into a
pure, total Slice 2 shadow-rating pipeline (`docs/studies/impact/libraries.md` §4 Slice 2):
1. **Accountable-human & key resolution (`ImpactKey`)**: resolves `accountableHuman` from
   `OwnershipConfig`, builds `ImpactKey` via `mkImpactKey?` (failing closed when unconfigured),
   and computes `effectiveCutHierarchy` (bounded `≤ 3`).
2. **Deterministic floors (`ImpactFloors`)**: extracts `FloorReason`s, `CostBand`, and
   `ReversibilityBand` before any model call.
3. **Blind `Judge` request & fail-closed decoding (`ImpactJudge`)**: builds a blind
   `JudgeWire.Request` omitting `cut`, `cap`, and `accountable_human` and rejecting
   `assessorFamily = actingFamily`; decodes `Option Json` replies, failing closed to
   `.unassessed` (rank `4`) on request refusal, `none`, or decode error.
4. **Shadow routing & 7-part `DecisionCard` (`ImpactShadow`, `ImpactCard`)**: computes
   `wouldRoute` and `actualRoute` via `evaluateShadow`, builds a validated 7-part
   `DecisionCard` via `mkCard?` when routed to `.human` (hiding line actions on floored cards),
   and pairs outcomes into `ShadowRecord`s for `scoreBatch` / `graduationReady`.

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.

## What is proved (each conditional theorem has a `witness_*` beside it)
- `shadowRun_omits_cut_and_human`: blind request omits `"cut"`, `"cap"`, `"accountable_human"`.
- `shadowRun_same_family_fails_closed`: same model family yields `.unassessed` and never routes `.agent`.
- `shadowRun_unconfigured_owner_fails_closed`: missing owner yields `impactKey = none` and `.human`.
- `shadowRun_judge_none_fails_closed`: unreachable Judge (`none`) yields `.unassessed` (rank `4`) and never routes `.agent`.
- `shadowRun_floored_always_human_and_no_line_actions`: any floor forces `.human` and hides line actions.
- `shadowRun_shadow_or_killswitch_never_agent`: shadow mode or kill switch never routes to `.agent`.
- `shadowRun_card_valid_when_some`: any constructed `DecisionCard` satisfies `DecisionCard.Valid`.
- `shadowRun_missed_must_ask_blocks_graduation`: any missed must-ask blocks `graduationReady`.
-/

namespace LungSpec.ImpactShadowRun

open LeanJson.Compat
open LungSpec.ImpactClasses
open LungSpec.ImpactFloors
open LungSpec.ImpactJudge
open LungSpec.ImpactKey
open LungSpec.ImpactCard
open LungSpec.ImpactOutcomes
open LungSpec.ImpactShadow

/-- Inputs for a single Slice 2 shadow-rating evaluation. -/
structure ShadowRunInput where
  decisionId       : String
  project          : String
  profileLevel     : ProfileLevel
  ownership        : OwnershipConfig
  ceilings         : HierarchyCeilings
  learnedCut       : Nat
  floorPolicy      : FloorPolicy
  shadowPolicy     : ShadowPolicy
  facts            : ActionFacts
  assessor         : AssessorInput
  question         : String
  whyYoursText     : String
  worstConsequence : String
  options          : List CardOption
  silenceDefault   : SilenceDefault
  reminderSchedule : String
  evidence         : List String

/-- Result of a single Slice 2 shadow-rating evaluation. -/
structure ShadowRunResult where
  accountableHuman : Option String
  impactKey        : Option ImpactKey
  effectiveCut     : Nat
  floors           : List FloorReason
  costBand         : CostBand
  revBand          : ReversibilityBand
  assessment       : AssessmentResult
  decision         : ShadowDecision
  cardReason       : CardReason
  cardControls     : CardControls
  card             : Option DecisionCard
  deriving DecidableEq, Repr

/-- Build the blind `JudgeWire.Request` for `inp` (omits `cut`, `cap`, `accountable_human`). -/
def prepareJudgeRequest (inp : ShadowRunInput) : Except RequestRefusal JudgeWire.Request :=
  buildRequest inp.assessor

/-- Assess a `Judge` reply, failing closed to `.unassessed` if `prepareJudgeRequest` was refused. -/
def assessShadowJudge (inp : ShadowRunInput) (reply : Option Json) : AssessmentResult :=
  match prepareJudgeRequest inp with
  | .error _ => .unassessed "judge_request_refused"
  | .ok req  => assessReply req inp.assessor.candidates reply

/-- Map the first triggered `FloorReason` (or assessment state) to a plain-language `CardReason`. -/
def selectCardReason (floors : List FloorReason) (floored : Bool) (res : AssessmentResult) : CardReason :=
  match floors with
  | .protectedPath :: _  => .floorProtectedPath
  | .credential :: _     => .floorCredential
  | .unrecoverable :: _  => .floorUnrecoverable
  | .outsideProject :: _ => .floorOutsideProject
  | .cap :: _            => .floorCap
  | .ruleMeaning :: _    => .floorRuleMeaning
  | .commitment :: _     => .floorCommitment
  | [] =>
      if floored then .floorRuleMeaning
      else match res with
      | .unassessed _    => .unassessed
      | .assessed _ _ _  => .atOrAboveCut

/-- Run the complete Slice 2 shadow-rating pipeline over `inp` and `judgeReply`.
Fails closed to `actualRoute = .human` when `ownership` has no configured owner, when any floor
fires, when the Judge request is refused or `judgeReply = none`, or when in shadow/kill-switch mode. -/
def runShadowEval (inp : ShadowRunInput) (judgeReply : Option Json) : ShadowRunResult :=
  let owner := resolveAccountableHuman inp.ownership
  let key := owner.bind fun h => mkImpactKey? h inp.project inp.facts.actionClass inp.profileLevel
  let cut := effectiveCutHierarchy inp.ceilings inp.learnedCut
  let floors := extractFloors inp.floorPolicy inp.facts
  let cost := costBand inp.floorPolicy inp.facts
  let rev := reversibilityBand inp.facts
  let assessment := assessShadowJudge inp judgeReply
  let rawDecision := evaluateShadow inp.floorPolicy inp.shadowPolicy cut inp.facts assessment.rank
  let decision :=
    if owner.isSome then rawDecision
    else { rawDecision with actualRoute := .human }
  let reason := selectCardReason floors decision.floored assessment
  let controls : CardControls :=
    { allowAcceptAsProposed := true
    , allowChooseOther := true
    , allowSayNo := true
    , allowLineActions := !decision.floored }
  let card :=
    if decision.actualRoute == .human then
      mkCard? inp.decisionId .proposed inp.question reason inp.whyYoursText
        inp.worstConsequence inp.options
        { silenceDefault := inp.silenceDefault, reminderSchedule := inp.reminderSchedule }
        controls inp.evidence
    else none
  { accountableHuman := owner
  , impactKey := key
  , effectiveCut := cut
  , floors := floors
  , costBand := cost
  , revBand := rev
  , assessment := assessment
  , decision := decision
  , cardReason := reason
  , cardControls := controls
  , card := card }

/-- Pair a `ShadowRunResult` with the human verdict and independent `OutcomeKind` for batch scoring. -/
def toShadowRecord (inp : ShadowRunInput) (res : ShadowRunResult)
    (verdict : HumanVerdict) (outcome : OutcomeKind) : ShadowRecord :=
  { actionClass := inp.facts.actionClass
  , wouldRoute := res.decision.wouldRoute
  , verdict := verdict
  , outcomeKind := outcome }

/-! ## Theorems -/

private theorem rank4_never_agent (fp : FloorPolicy) (cut : Nat) (facts : ActionFacts) :
    routeWithFloors fp cut facts 4 ≠ .agent := by
  unfold routeWithFloors
  split
  · decide
  · unfold routeClass
    have hnot : ¬ (classRank fp.classPolicy facts.actionClass 4 < min cut 3) := by
      unfold classRank
      split <;> omega
    simp only [hnot, ↓reduceIte]
    split
    · decide
    · split <;> decide

private theorem rank4_actual_never_agent (fp : FloorPolicy) (sp : ShadowPolicy) (cut : Nat)
    (facts : ActionFacts) :
    (evaluateShadow fp sp cut facts 4).actualRoute ≠ .agent := by
  have hw := rank4_never_agent fp cut facts
  unfold evaluateShadow enforceShadowRoute
  dsimp only
  split
  · decide
  · split
    · decide
    · split
      · split <;> decide
      · exact hw

/-- **Blindness invariant**: a built Judge request from `prepareJudgeRequest` omits `"cut"`,
`"cap"`, and `"accountable_human"` from its `state` JSON object. -/
theorem shadowRun_omits_cut_and_human {inp : ShadowRunInput} {req : JudgeWire.Request}
    (h : prepareJudgeRequest inp = .ok req) :
    req.state.getObjVal? "cut" = .error "property not found: cut" ∧
    req.state.getObjVal? "cap" = .error "property not found: cap" ∧
    req.state.getObjVal? "accountable_human" = .error "property not found: accountable_human" :=
  judge_request_omits_cut_and_human h

/-- **Same-family assessor fails closed**: when `assessorFamily = actingFamily` (with non-empty
model, summary, and candidates), `assessShadowJudge` returns `.unassessed` (rank `4`),
and neither `wouldRoute` nor `actualRoute` is `.agent`. -/
theorem shadowRun_same_family_fails_closed (inp : ShadowRunInput) (reply : Option Json)
    (hm : inp.assessor.assessorModel ≠ "")
    (hs : inp.assessor.actionSummary ≠ "")
    (hc : inp.assessor.candidates.isEmpty = false)
    (hf : inp.assessor.assessorFamily = inp.assessor.actingFamily) :
    let res := runShadowEval inp reply
    res.assessment = .unassessed "judge_request_refused" ∧
    res.decision.wouldRoute ≠ .agent ∧
    res.decision.actualRoute ≠ .agent := by
  have hreq : prepareJudgeRequest inp = .error (.sameModelFamily inp.assessor.assessorFamily) :=
    buildRequest_rejects_same_family inp.assessor hm hs hc hf
  have hass : assessShadowJudge inp reply = .unassessed "judge_request_refused" := by
    simp [assessShadowJudge, hreq]
  have hrank : (assessShadowJudge inp reply).rank = 4 := by
    simp [hass, AssessmentResult.rank]
  have hw : routeWithFloors inp.floorPolicy (effectiveCutHierarchy inp.ceilings inp.learnedCut)
      inp.facts (assessShadowJudge inp reply).rank ≠ .agent := by
    rw [hrank]
    exact rank4_never_agent inp.floorPolicy (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
  have hact : (evaluateShadow inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
      (assessShadowJudge inp reply).rank).actualRoute ≠ .agent := by
    rw [hrank]
    exact rank4_actual_never_agent inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
  dsimp only [runShadowEval]
  refine ⟨hass, ?_, ?_⟩
  · split <;> exact hw
  · split
    · exact hact
    · simp

/-- **Unconfigured owner fails closed**: when `resolveAccountableHuman inp.ownership = none`,
`impactKey = none` and `actualRoute = .human` (never `.agent`). -/
theorem shadowRun_unconfigured_owner_fails_closed (inp : ShadowRunInput) (reply : Option Json)
    (hnone : resolveAccountableHuman inp.ownership = none) :
    let res := runShadowEval inp reply
    res.accountableHuman = none ∧
    res.impactKey = none ∧
    res.decision.actualRoute = .human := by
  simp [runShadowEval, hnone]

/-- **Unreachable Judge fails closed**: when `judgeReply = none`, `assessment` is `.unassessed`
with rank `4`, and neither `wouldRoute` nor `actualRoute` is `.agent`. -/
theorem shadowRun_judge_none_fails_closed (inp : ShadowRunInput) :
    let res := runShadowEval inp none
    ∃ reason, res.assessment = .unassessed reason ∧
      res.assessment.rank = 4 ∧
      res.decision.wouldRoute ≠ .agent ∧
      res.decision.actualRoute ≠ .agent := by
  have hass : ∃ reason, assessShadowJudge inp none = .unassessed reason := by
    unfold assessShadowJudge prepareJudgeRequest
    cases buildRequest inp.assessor with
    | error _ => exact ⟨"judge_request_refused", rfl⟩
    | ok req =>
        rcases failed_judge_none_is_unassessed req inp.assessor.candidates
          inp.floorPolicy.classPolicy 0 inp.facts.actionClass with ⟨r, hr, _, _⟩
        exact ⟨r, hr⟩
  rcases hass with ⟨reason, hr⟩
  have hrank : (assessShadowJudge inp none).rank = 4 := by
    simp [hr, AssessmentResult.rank]
  have hw : routeWithFloors inp.floorPolicy (effectiveCutHierarchy inp.ceilings inp.learnedCut)
      inp.facts (assessShadowJudge inp none).rank ≠ .agent := by
    rw [hrank]
    exact rank4_never_agent inp.floorPolicy (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
  have hact : (evaluateShadow inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
      (assessShadowJudge inp none).rank).actualRoute ≠ .agent := by
    rw [hrank]
    exact rank4_actual_never_agent inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
  refine ⟨reason, hr, hrank, ?_, ?_⟩
  · dsimp only [runShadowEval]
    split <;> exact hw
  · dsimp only [runShadowEval]
    split
    · exact hact
    · simp

/-- **Floored actions always route to `.human` and hide line actions**. -/
theorem shadowRun_floored_always_human_and_no_line_actions (inp : ShadowRunInput)
    (reply : Option Json) (hfl : isActionFloored inp.floorPolicy inp.facts = true) :
    let res := runShadowEval inp reply
    res.decision.floored = true ∧
    res.decision.wouldRoute = .human ∧
    res.decision.actualRoute = .human ∧
    res.cardControls.allowLineActions = false := by
  have hsh := floored_shadow_always_human inp.floorPolicy inp.shadowPolicy
    (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
    (assessShadowJudge inp reply).rank hfl
  have h1 : (evaluateShadow inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
      (assessShadowJudge inp reply).rank).wouldRoute = .human := hsh.1
  have h2 : (evaluateShadow inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
      (assessShadowJudge inp reply).rank).actualRoute = .human := hsh.2
  have hflEq : (evaluateShadow inp.floorPolicy inp.shadowPolicy
      (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
      (assessShadowJudge inp reply).rank).floored = true := by
    simp [evaluateShadow, hfl]
  dsimp only [runShadowEval]
  split
  · exact ⟨hflEq, h1, h2, by simp [hflEq]⟩
  · exact ⟨hflEq, h1, rfl, by simp [hflEq]⟩

/-- **Shadow mode or kill switch never routes to `.agent`**. -/
theorem shadowRun_shadow_or_killswitch_never_agent (inp : ShadowRunInput) (reply : Option Json)
    (hshad : inp.shadowPolicy.killSwitch.isActive inp.facts.actionClass = true ∨
             inp.shadowPolicy.inShadow inp.facts.actionClass = true) :
    (runShadowEval inp reply).decision.actualRoute ≠ .agent := by
  have hne := shadow_never_routes_agent inp.floorPolicy inp.shadowPolicy
    (effectiveCutHierarchy inp.ceilings inp.learnedCut) inp.facts
    (assessShadowJudge inp reply).rank hshad
  dsimp only [runShadowEval]
  split
  · exact hne
  · simp

/-- **7-part card invariant**: any `DecisionCard` returned by `runShadowEval` is valid. -/
theorem shadowRun_card_valid_when_some {inp : ShadowRunInput} {reply : Option Json} {c : DecisionCard}
    (h : (runShadowEval inp reply).card = some c) :
    c.Valid = true := by
  dsimp only [runShadowEval] at h
  split at h <;> first | exact mkCard_total_valid _ _ _ _ _ _ _ _ _ _ c h | (split at h; exact mkCard_total_valid _ _ _ _ _ _ _ _ _ _ c h; cases h)

/-- **Missed must-asks block graduation**: any `ShadowRunResult` whose `toShadowRecord` is a
missed must-ask blocks `graduationReady` across the batch. -/
theorem shadowRun_missed_must_ask_blocks_graduation (sp : ShadowPolicy) (records : List ShadowRecord)
    (inp : ShadowRunInput) (res : ShadowRunResult) (verdict : HumanVerdict) (outcome : OutcomeKind)
    (hmem : toShadowRecord inp res verdict outcome ∈ records)
    (hm : isMissedMustAsk (toShadowRecord inp res verdict outcome) = true) :
    graduationReady sp (scoreBatch records) = false :=
  batch_missed_must_ask_blocks_graduation sp records (toShadowRecord inp res verdict outcome) hmem hm

/-! ## Non-vacuity Witnesses -/

private def sampleFloorPolicy : FloorPolicy :=
  { classPolicy := { delegateMayAnswer := true }
  , protectedPaths := [".land/", "scripts/protected-paths.txt", "scripts/tier1.sh"]
  , spendLimits := { allowance := 1000, fuse := 5000 }
  , charterEnvelopePico := some 10000 }

private def sampleShadowPolicy : ShadowPolicy :=
  { killSwitch := { globalActive := false }
  , inShadow := fun c => c == .codeLand
  , allowDelegateInShadow := false
  , minRated := 2
  , minAgreementPermille := 900 }

private def sampleOptions : List CardOption :=
  [ { optionId := "opt-1", label := "Land narrow fix", costSummary := "$0.02",
      reversibility := .undoable, isRecommended := true, isSmallest := true }
  , { optionId := "opt-decline", label := "Decline and park", costSummary := "$0.00",
      reversibility := .undoable, isDecline := true } ]

private def sampleRunInput : ShadowRunInput :=
  { decisionId := "dec-shadow-1"
  , project := "proj-alpha"
  , profileLevel := .worker
  , ownership := { projectOwner := some "owner-a" }
  , ceilings := { orgCeiling := 3, portfolioCeiling := 3, projectCeiling := 3, humanCap := 2 }
  , learnedCut := 2
  , floorPolicy := sampleFloorPolicy
  , shadowPolicy := sampleShadowPolicy
  , facts :=
      { actionClass := .codeLand
      , paths := ["impl/Lung/SelfHeal.lean"]
      , account := { spent := 100, calls := 1, last := 100, unknown := false }
      , proposedCostPico := some 200
      , wayBack := .gitRevert "main" true }
  , assessor :=
      { actionClass := .codeLand
      , actionSummary := "Land self-heal fix in SelfHeal.lean"
      , targetEnv := "staging"
      , candidates := ["Minor test flake"]
      , actingFamily := "family-a"
      , assessorModel := "family-b/judge-v1"
      , assessorFamily := "family-b" }
  , question := "Land self-heal fix in SelfHeal.lean?"
  , whyYoursText := "Shadow mode routes this change for human rating."
  , worstConsequence := "Remote marginal rework; undoable via git revert."
  , options := sampleOptions
  , silenceDefault := .wait
  , reminderSchedule := "owner-cadence"
  , evidence := ["ev-diff-1"] }

private def sampleChoice (key : String) (keys : List String) : Json :=
  JudgeWire.choiceJson key (keys.map fun k => (k, if k == key then Json.num ⟨1, 0⟩ else Json.num ⟨0, 0⟩))

private def lowRiskReply : Json :=
  JudgeWire.replyWith
    [ ("likelihood",  sampleChoice "remote" (Likelihood.options.map Prod.fst))
    , ("severity",    sampleChoice "marginal" (Severity.options.map Prod.fst))
    , ("uncertainty", sampleChoice "known" (Uncertainty.options.map Prod.fst)) ]

/-- Witness for `shadowRun_omits_cut_and_human`: blind request succeeds and omits policy fields. -/
theorem witness_shadowRun_omits_cut_and_human :
    match prepareJudgeRequest sampleRunInput with
    | .ok req =>
        req.state.getObjVal? "cut" = .error "property not found: cut" ∧
        req.state.getObjVal? "cap" = .error "property not found: cap" ∧
        req.state.getObjVal? "accountable_human" = .error "property not found: accountable_human"
    | .error _ => False := by
  cases h : prepareJudgeRequest sampleRunInput with
  | error _ => simp [prepareJudgeRequest, sampleRunInput, buildRequest] at h
  | ok req => exact shadowRun_omits_cut_and_human h

/-- Witness for Slice 2 shadow-rating on a clean fix: `wouldRoute = .agent`, `actualRoute = .human`,
and a valid 7-part `DecisionCard` is produced. -/
theorem witness_shadowRun_clean_fix_produces_card :
    let res := runShadowEval sampleRunInput (some lowRiskReply)
    res.accountableHuman = some "owner-a" ∧
    res.effectiveCut = 2 ∧
    res.decision.wouldRoute = .agent ∧
    res.decision.actualRoute = .human ∧
    res.cardControls.allowLineActions = true ∧
    res.card.isSome = true := by
  decide +kernel

/-- Witness for `shadowRun_same_family_fails_closed` and `shadowRun_judge_none_fails_closed`. -/
theorem witness_shadowRun_fail_closed_cases :
    let sameFam := { sampleRunInput with assessor := { sampleRunInput.assessor with assessorFamily := "family-a" } }
    let rSame := runShadowEval sameFam (some lowRiskReply)
    let rNone := runShadowEval sampleRunInput none
    rSame.assessment = .unassessed "judge_request_refused" ∧
    rSame.decision.actualRoute = .human ∧
    rNone.assessment = .unassessed "judge_unreachable" ∧
    rNone.decision.actualRoute = .human := by
  decide +kernel

/-- Witness for `shadowRun_unconfigured_owner_fails_closed`: missing owner yields `impactKey = none`
and `actualRoute = .human` even if shadow mode were disabled. -/
theorem witness_shadowRun_unconfigured_owner :
    let noOwner := { sampleRunInput with
      ownership := {}
      shadowPolicy := { sampleShadowPolicy with inShadow := fun _ => false } }
    let res := runShadowEval noOwner (some lowRiskReply)
    res.accountableHuman = none ∧
    res.impactKey = none ∧
    res.decision.actualRoute = .human := by
  decide +kernel

/-- Witness for `shadowRun_floored_always_human_and_no_line_actions`: protected path triggers
`.floorProtectedPath`, forces `.human`, and sets `allowLineActions = false`. -/
theorem witness_shadowRun_protected_path_floored :
    let prot := { sampleRunInput with facts := { sampleRunInput.facts with paths := ["scripts/tier1.sh"] } }
    let res := runShadowEval prot (some lowRiskReply)
    res.decision.floored = true ∧
    res.decision.wouldRoute = .human ∧
    res.decision.actualRoute = .human ∧
    res.cardReason = .floorProtectedPath ∧
    res.cardControls.allowLineActions = false ∧
    res.card.isSome = true := by
  decide +kernel

/-- Witness for `shadowRun_missed_must_ask_blocks_graduation`: pairing a clean shadow run with
human `.reject` creates a missed must-ask that blocks graduation. -/
theorem witness_shadowRun_missed_must_ask_blocks_graduation :
    let res := runShadowEval sampleRunInput (some lowRiskReply)
    let okRec := toShadowRecord sampleRunInput res .accept .landed
    let missRec := toShadowRecord sampleRunInput res .reject .landed
    isMissedMustAsk missRec = true ∧
    graduationReady sampleShadowPolicy (scoreBatch [okRec, okRec, missRec]) = false := by
  decide +kernel

end LungSpec.ImpactShadowRun
