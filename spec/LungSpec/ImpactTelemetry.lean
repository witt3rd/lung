import LeanJson.Compat
import LungSpec.TelemetryEvent
import LungSpec.ImpactClasses
import LungSpec.ImpactFloors
import LungSpec.ImpactKey
import LungSpec.ImpactCard
import LungSpec.ImpactShadow
import LungSpec.ImpactOutcomes
import LungSpec.ImpactLearn
/-! # LungSpec.ImpactTelemetry: projecting impact decisions, shadow ratings, and outcomes onto `TelemetryEvent` (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Implements `ImpactTelemetryPort` (`docs/studies/impact/libraries.md` §3.2 #4, `docs/studies/impact/learning.md` §8 #4,
decision 0070 V2/V9):
1. **Typed impact telemetry records (`ImpactRecord`)**:
   - `decision`: impact routing decision (`ImpactKey`, `decisionId`, `Route`, `CardReason`, `Stage`, `floored`, `effectiveCut`, `riskRank`).
   - `shadow`: shadow evaluation (`ImpactKey`, `decisionId`, `ShadowDecision` with `wouldRoute`/`actualRoute`/`floored`, `CardReason`).
   - `outcome`: independent outcome fact (`ImpactKey`, `OutcomeFact`).
2. **Projection onto `TelemetryEvent.Event` (`project`, `projectBatch`)**:
   - Maps each `ImpactRecord` onto `TelemetryEvent.Kind.gateStep` with closed kind names
     (`"impact.decision"`, `"impact.shadow"`, `"impact.outcome"`), typed exit codes (`0` = autonomous/clean,
     `1` = delegate/harmful, `2` = human), and compact JSON summary carrying `key`, `reason_code`,
     `would_route`, `commit_sha`, and `image_digest`.
   - Envelope carries `image` (`image_digest`) and `commit` (`commit_sha`) for V9 attribution.
3. **Telemetry join (`joinOutcomeToLearn`)**:
   - Joins an independent `OutcomeFact` by `(decision_id, commit_sha, image_digest)` to an autonomous (`.agent`)
     impact decision, emitting `some (LearnEvent.harmful riskRank)` on harmful outcomes (`reverted`,
     `red_main`, `incident_reopened`, `regression`, `owner_flag`), and `none` otherwise.

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
incubating: none (specific to lung's `TelemetryEvent` projection).

## What is proved (each conditional theorem has a non-vacuity witness beside it)
- `project_ok`: when `ctx.ok = true`, `project ctx rec` satisfies `TelemetryEvent.Event.ok`.
- `project_roundtrip`: when `ctx.ok = true`, `TelemetryEvent.decode (TelemetryEvent.encode (project ctx rec)) = .ok (project ctx rec)`.
- `project_preserves_attribution`: `(project ctx rec).env.image = ctx.image` and `(project ctx rec).env.commit = ctx.commit`.
- `projectBatch_seq`: `projectBatch ctx recs` numbers `seq` consecutively from `ctx.seq`.
- `projectBatch_roundtrip`: every event in `projectBatch ctx recs` round-trips when `ctx.ok = true`.
- `floored_shadow_exit_nonzero`: any floored shadow decision projects to a non-zero exit code (`2`).
- `join_harmful_matches_commit_image`: a harmful `OutcomeFact` matching `(decision_id, commit_sha, image_digest)` on an autonomous decision emits `some (.harmful riskRank)` and lowers `LearnState.cut` when `riskRank < state.cut`.
- `join_mismatch_is_none`: mismatched `commit_sha` or `image_digest` or non-autonomous route emits `none`.
-/

namespace LungSpec.ImpactTelemetry

open LeanJson.Compat
open LungSpec.TelemetryEvent
open LungSpec.ImpactClasses
open LungSpec.ImpactFloors
open LungSpec.ImpactKey
open LungSpec.ImpactCard
open LungSpec.ImpactShadow
open LungSpec.ImpactOutcomes
open LungSpec.ImpactLearn

/-- Envelope context for projecting impact records onto `TelemetryEvent.Event`. -/
structure Ctx where
  tenant     : String
  run        : String
  item       : String
  «instance» : String
  image      : String
  commit     : String
  seq        : Nat
  «at»       : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of `Ctx`: matches `TelemetryEvent.Event.ok` envelope requirements. -/
def Ctx.ok (c : Ctx) : Bool :=
  !c.tenant.isEmpty && c.seq != 0

/-- Build a `TelemetryEvent.Event` from `Ctx` and `Kind`. -/
def mkEvent (c : Ctx) (k : TelemetryEvent.Kind) : TelemetryEvent.Event :=
  { env :=
      { version := currentVersion
      , tenant := c.tenant
      , run := c.run
      , item := c.item
      , «instance» := c.«instance»
      , image := c.image
      , commit := c.commit
      , seq := c.seq
      , «at» := c.«at» }
  , kind := k }

/-- Canonical wire name for `Route`. -/
def routeName : Route → String
  | .agent    => "agent"
  | .delegate => "delegate"
  | .human    => "human"

/-- Deterministic exit code for `Route`: `0` for autonomous `.agent`, `1` for `.delegate`, `2` for `.human`. -/
def routeExitCode : Route → Int
  | .agent    => 0
  | .delegate => 1
  | .human    => 2

/-- Canonical wire name for `CardReason`. -/
def cardReasonCode : CardReason → String
  | .floorProtectedPath  => "floor-protected-path"
  | .floorCredential     => "floor-credential"
  | .floorUnrecoverable  => "floor-unrecoverable"
  | .floorOutsideProject => "floor-outside-project"
  | .floorCap            => "floor-cap"
  | .floorRuleMeaning    => "floor-rule-meaning"
  | .floorCommitment     => "floor-commitment"
  | .unassessed          => "unassessed"
  | .atOrAboveCut        => "at-or-above-cut"

/-- Typed impact telemetry records projected onto `TelemetryEvent`. -/
inductive ImpactRecord where
  | decision
      (key : ImpactKey)
      (decisionId : String)
      (route : Route)
      (reason : CardReason)
      (stage : Stage)
      (floored : Bool)
      (effectiveCut riskRank : Nat)
  | shadow
      (key : ImpactKey)
      (decisionId : String)
      (decision : ShadowDecision)
      (reason : CardReason)
  | outcome
      (key : ImpactKey)
      (fact : OutcomeFact)
  deriving DecidableEq, Repr

/-- Closed `TelemetryEvent.Kind.gateStep` name for an `ImpactRecord`. -/
def ImpactRecord.stepName : ImpactRecord → String
  | .decision .. => "impact.decision"
  | .shadow ..   => "impact.shadow"
  | .outcome ..  => "impact.outcome"

/-- Typed JSON summary carried by the projected `gateStep` event. -/
def ImpactRecord.summaryJson (c : Ctx) : ImpactRecord → Json
  | .decision key decisionId route reason stage floored effectiveCut riskRank =>
      Json.mkObj
        [ ("decision_id", Json.str decisionId)
        , ("accountable_human", Json.str key.accountableHuman)
        , ("project", Json.str key.project)
        , ("class", Json.str key.actionClass.encode)
        , ("profile_level", Json.str key.profileLevel.toName)
        , ("route", Json.str (routeName route))
        , ("reason_code", Json.str (cardReasonCode reason))
        , ("stage", Json.str stage.toName)
        , ("floored", Json.bool floored)
        , ("effective_cut", (effectiveCut : Json))
        , ("risk_rank", (riskRank : Json))
        , ("commit_sha", Json.str c.commit)
        , ("image_digest", Json.str c.image) ]
  | .shadow key decisionId dec reason =>
      Json.mkObj
        [ ("decision_id", Json.str decisionId)
        , ("accountable_human", Json.str key.accountableHuman)
        , ("project", Json.str key.project)
        , ("class", Json.str key.actionClass.encode)
        , ("profile_level", Json.str key.profileLevel.toName)
        , ("would_route", Json.str (routeName dec.wouldRoute))
        , ("actual_route", Json.str (routeName dec.actualRoute))
        , ("floored", Json.bool dec.floored)
        , ("reason_code", Json.str (cardReasonCode reason))
        , ("commit_sha", Json.str c.commit)
        , ("image_digest", Json.str c.image) ]
  | .outcome key fact =>
      Json.mkObj
        [ ("outcome_id", Json.str fact.outcomeId)
        , ("decision_id", Json.str fact.decisionId)
        , ("accountable_human", Json.str key.accountableHuman)
        , ("project", Json.str key.project)
        , ("class", Json.str key.actionClass.encode)
        , ("profile_level", Json.str key.profileLevel.toName)
        , ("outcome_kind", Json.str fact.kind.toName)
        , ("harmful", Json.bool fact.kind.isHarmful)
        , ("risk_rank", (fact.riskRank : Json))
        , ("commit_sha", Json.str (fact.commitSha.getD c.commit))
        , ("image_digest", Json.str (fact.imageDigest.getD c.image)) ]

/-- Deterministic exit code for an `ImpactRecord`: `0` for autonomous/clean, `> 0` for reserved/harmful. -/
def ImpactRecord.exitCode : ImpactRecord → Int
  | .decision _ _ route _ _ _ _ _ => routeExitCode route
  | .shadow _ _ dec _             => routeExitCode dec.wouldRoute
  | .outcome _ fact               => if fact.kind.isHarmful then 1 else 0

/-- Project one `ImpactRecord` onto `TelemetryEvent.Kind`. -/
def projectKind (c : Ctx) (r : ImpactRecord) : TelemetryEvent.Kind :=
  .gateStep r.stepName 0 r.exitCode (r.summaryJson c).compress

/-- Project one `ImpactRecord` onto `TelemetryEvent.Event`. -/
def project (c : Ctx) (r : ImpactRecord) : TelemetryEvent.Event :=
  mkEvent c (projectKind c r)

/-- Project a list of `ImpactRecord`s with consecutive 1-based `seq` numbers starting at `c.seq`. -/
def projectBatch (c : Ctx) : List ImpactRecord → List TelemetryEvent.Event
  | []      => []
  | r :: rs => project c r :: projectBatch { c with seq := c.seq + 1 } rs

/-! ## Telemetry `(commit_sha, image_digest)` Join to Learning -/

/-- Autonomous decision attribution used to join incoming telemetry outcomes. -/
structure DecisionAttribution where
  decisionId  : String
  commitSha   : String
  imageDigest : String
  route       : Route
  riskRank    : Nat
  deriving DecidableEq, Repr

/-- Story 1.3.2: join a validated `OutcomeFact` to its own recorded
`DecisionAttribution`. Emits `some (LearnEvent.harmful attr.riskRank)` iff the decision
was autonomous (`.agent`), decision IDs match, `fact.kind.isHarmful = true`, and both `commitSha` and
`imageDigest` match non-empty attribution values. -/
def joinOutcomeToLearn (attr : DecisionAttribution) (fact : OutcomeFact) : Option LearnEvent :=
  if fact.decisionId == attr.decisionId && attr.route == .agent && fact.kind.isHarmful &&
     !attr.commitSha.isEmpty && !attr.imageDigest.isEmpty &&
     fact.commitSha == some attr.commitSha && fact.imageDigest == some attr.imageDigest then
    some (.harmful attr.riskRank)
  else
    none

/-! ## Theorems -/

theorem projectKind_costOk (c : Ctx) (r : ImpactRecord) :
    (projectKind c r).costOk = true := rfl

/-- Every projected `ImpactRecord` is well-formed whenever `c.ok = true`. -/
theorem project_ok (c : Ctx) (r : ImpactRecord) (hc : c.ok = true) :
    (project c r).ok = true := by
  simp only [Ctx.ok, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
  simp [project, mkEvent, Event.ok, currentVersion, hc.1, hc.2, projectKind_costOk]

/-- **Round-trip fidelity**: every projected impact event decodes back identically from its JSON encoding. -/
theorem project_roundtrip (c : Ctx) (r : ImpactRecord) (hc : c.ok = true) :
    TelemetryEvent.decode (TelemetryEvent.encode (project c r)) = .ok (project c r) :=
  TelemetryEvent.decode_encode (project c r) (project_ok c r hc)

/-- **V9 attribution**: every projected event preserves `image` (`image_digest`) and `commit` (`commit_sha`). -/
theorem project_preserves_attribution (c : Ctx) (r : ImpactRecord) :
    (project c r).env.image = c.image ∧ (project c r).env.commit = c.commit :=
  ⟨rfl, rfl⟩

/-- `projectBatch` preserves list length. -/
theorem projectBatch_length (c : Ctx) (rs : List ImpactRecord) :
    (projectBatch c rs).length = rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons _ _ ih => simp [projectBatch, ih]

/-- **Gapless sequencing**: `projectBatch` numbers `seq` consecutively from `c.seq`. -/
theorem projectBatch_seq (c : Ctx) (rs : List ImpactRecord) :
    (projectBatch c rs).map (·.env.seq) = List.range' c.seq rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons _ _ ih => simp [projectBatch, project, mkEvent, ih, List.range'_succ]

/-- Every event in `projectBatch c rs` is well-formed when `c.ok = true`. -/
theorem projectBatch_ok (c : Ctx) (rs : List ImpactRecord) (hc : c.ok = true) :
    ∀ e ∈ projectBatch c rs, e.ok = true := by
  induction rs generalizing c with
  | nil => simp [projectBatch]
  | cons r rs ih =>
      intro e he
      simp only [projectBatch, List.mem_cons] at he
      rcases he with rfl | htail
      · exact project_ok c r hc
      · have hc' : ({ c with seq := c.seq + 1 } : Ctx).ok = true := by
          simp only [Ctx.ok, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc ⊢
          exact ⟨hc.1, Nat.succ_ne_zero c.seq⟩
        exact ih { c with seq := c.seq + 1 } hc' e htail

/-- Every event in `projectBatch c rs` round-trips through `TelemetryEvent.encode`/`decode`. -/
theorem projectBatch_roundtrip (c : Ctx) (rs : List ImpactRecord) (hc : c.ok = true) :
    ∀ e ∈ projectBatch c rs, TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e :=
  fun e he => TelemetryEvent.decode_encode e (projectBatch_ok c rs hc e he)

/-- Any floored shadow decision has `wouldRoute = .human`, `actualRoute = .human`, and non-zero exit code `2`. -/
theorem floored_shadow_exit_nonzero (key : ImpactKey) (decisionId : String)
    (fp : FloorPolicy) (sp : ShadowPolicy) (cut : Nat) (facts : ActionFacts) (assessedRank : Nat)
    (reason : CardReason) (hfl : isActionFloored fp facts = true) :
    let dec := evaluateShadow fp sp cut facts assessedRank
    (ImpactRecord.shadow key decisionId dec reason).exitCode = 2 ∧
    (ImpactRecord.shadow key decisionId dec reason).exitCode ≠ 0 := by
  have hw : (evaluateShadow fp sp cut facts assessedRank).wouldRoute = .human :=
    (floored_shadow_always_human fp sp cut facts assessedRank hfl).1
  simp [ImpactRecord.exitCode, hw, routeExitCode]

/-- **Telemetry join triggers `harmful` on autonomous decisions**: a harmful `OutcomeFact`
matching its own `.agent` decision and non-empty `(commit_sha, image_digest)` emits `some (.harmful attr.riskRank)`
and lowers `LearnState.cut` when `attr.riskRank < st.cut`. -/
theorem join_harmful_matches_commit_image (pol : LearnPolicy) (st : LearnState)
    (attr : DecisionAttribution) (fact : OutcomeFact)
    (hid : fact.decisionId = attr.decisionId)
    (hroute : attr.route = .agent)
    (hharm : fact.kind.isHarmful = true)
    (hcne : attr.commitSha ≠ "")
    (hine : attr.imageDigest ≠ "")
    (hcommit : fact.commitSha = some attr.commitSha)
    (himage : fact.imageDigest = some attr.imageDigest)
    (hlt : attr.riskRank < st.cut) :
    joinOutcomeToLearn attr fact = some (.harmful attr.riskRank) ∧
    (LearnState.step pol st (.harmful attr.riskRank)).cut = st.cut - 1 ∧
    (LearnState.step pol st (.harmful attr.riskRank)).streak = 0 := by
  have hcne' : attr.commitSha.isEmpty = false := by
    cases h : attr.commitSha.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hcne
  have hine' : attr.imageDigest.isEmpty = false := by
    cases h : attr.imageDigest.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hine
  have hjoin : joinOutcomeToLearn attr fact = some (.harmful attr.riskRank) := by
    simp [joinOutcomeToLearn, hid, hroute, hharm, hcne', hine', hcommit, himage]
  have hlow := harmful_lowers pol st attr.riskRank hlt
  exact ⟨hjoin, hlow.1, hlow.2⟩

/-- Shared artifacts do not transfer feedback between decisions. -/
theorem other_decision_no_feedback (attr : DecisionAttribution) (fact : OutcomeFact)
    (h : fact.decisionId ≠ attr.decisionId) : joinOutcomeToLearn attr fact = none := by
  simp [joinOutcomeToLearn, beq_false_of_ne h]

/-- Mismatched `commit_sha` or `image_digest` or non-autonomous route never triggers `harmful`. -/
theorem join_mismatch_is_none (attr : DecisionAttribution) (fact : OutcomeFact)
    (h : attr.route ≠ .agent ∨ fact.kind.isHarmful = false ∨
         fact.commitSha ≠ some attr.commitSha ∨ fact.imageDigest ≠ some attr.imageDigest) :
    joinOutcomeToLearn attr fact = none := by
  rcases h with hr | hh | hc | hi
  · have hbeq : (attr.route == .agent) = false := beq_false_of_ne hr
    simp [joinOutcomeToLearn, hbeq]
  · simp [joinOutcomeToLearn, hh]
  · have hbeq : (fact.commitSha == some attr.commitSha) = false := beq_false_of_ne hc
    simp [joinOutcomeToLearn, hbeq]
  · have hbeq : (fact.imageDigest == some attr.imageDigest) = false := beq_false_of_ne hi
    simp [joinOutcomeToLearn, hbeq]

/-! ## Non-vacuity Witnesses -/

private def sampleCtx : Ctx :=
  { tenant := "t0", run := "r0", item := "i0", «instance» := "h0-worker-1"
  , image := "sha256:img0", commit := "abc1234", seq := 1, «at» := 1000 }

private def sampleKey : ImpactKey :=
  { accountableHuman := "alice", project := "proj-a", actionClass := .codeLand, profileLevel := .worker }

private def sampleBatch : List ImpactRecord :=
  [ .decision sampleKey "dec-1" .agent .atOrAboveCut .executed false 2 1
  , .shadow sampleKey "dec-1" { wouldRoute := .agent, actualRoute := .human, floored := false } .atOrAboveCut
  , .outcome sampleKey ⟨"out-1", "dec-1", "agent-1", "ci-runner", .regression, 1, some "abc1234", some "sha256:img0", none, 2000⟩ ]

private def sampleDecision : ImpactRecord :=
  .decision sampleKey "dec-1" .agent .atOrAboveCut .executed false 2 1

/-- Witness for `projectBatch_seq` and `projectBatch_roundtrip`: all 3 projected events
number `1, 2, 3`, preserve `(image, commit)`, and round-trip through `TelemetryEvent.decode`. -/
theorem witness_batch_roundtrip :
    (projectBatch sampleCtx sampleBatch).map (·.env.seq) = [1, 2, 3] ∧
    (∀ e ∈ projectBatch sampleCtx sampleBatch, TelemetryEvent.decode (TelemetryEvent.encode e) = .ok e) ∧
    (project sampleCtx sampleDecision).env.image = "sha256:img0" ∧
    (project sampleCtx sampleDecision).env.commit = "abc1234" :=
  ⟨by simp [projectBatch, project, mkEvent, sampleBatch, sampleCtx],
   projectBatch_roundtrip sampleCtx sampleBatch rfl,
   rfl,
   rfl⟩

/-- Witness for `floored_shadow_exit_nonzero`: a floored shadow decision emits `exitCode = 2`. -/
theorem witness_floored_shadow_exit_nonzero :
    (ImpactRecord.shadow sampleKey "dec-floor"
      { wouldRoute := .human, actualRoute := .human, floored := true } .floorProtectedPath).exitCode = 2 := by
  decide

/-- Witness for `join_harmful_matches_commit_image` and `join_mismatch_is_none`:
matching `(commit_sha, image_digest)` on an autonomous `.agent` decision lowers `cut = 2` to `1`,
while a mismatched `commit_sha` returns `none`. -/
theorem witness_join_harmful_and_mismatch :
    let pol : LearnPolicy := { minFrontierEvidence := 3, minEvidencePos := by decide, auditReady := true, classPolicy := { delegateMayAnswer := true } }
    let st : LearnState := { cut := 2, cap := 3, streak := 2, start := 1 }
    let attr : DecisionAttribution := { decisionId := "dec-1", commitSha := "abc1234", imageDigest := "sha256:img0", route := .agent, riskRank := 1 }
    let factHit : OutcomeFact := ⟨"out-1", "dec-1", "agent-1", "telemetry-join", .regression, 1, some "abc1234", some "sha256:img0", none, 2000⟩
    let factMiss : OutcomeFact := { factHit with commitSha := some "other-sha" }
    joinOutcomeToLearn attr factHit = some (.harmful 1) ∧
    (LearnState.step pol st (.harmful 1)).cut = 1 ∧
    (LearnState.step pol st (.harmful 1)).streak = 0 ∧
    joinOutcomeToLearn attr factMiss = none ∧
    joinOutcomeToLearn { attr with decisionId := "dec-2" } factHit = none := by
  decide

end LungSpec.ImpactTelemetry
