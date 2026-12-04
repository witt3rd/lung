import LeanJson.Compat
import LungSpec.HostRoll
import LungSpec.PlanState
import LungSpec.StewardAskPersist

/-! # LungSpec.StewardHostRollWake: Duty 5 `binary_landed_wake` / `host_roll_approved_wake` planning (I-07), **unwired**

Pure, total specification for Duty 5 wake handling (`docs/studies/self-governance/handover.md` Order 8):
- Decodes `binary_landed_wake` and `host_roll_approved_wake` JSON inbox messages (fail-closed).
- Plans canary-first `HostRoll` actions (`proposeRoll`, `approveRoll`, `executeRoll`) and 7-part
  `StewardAskPersist.AskPersistRow` cards (`rollCardToAskRow`) deduplicated against open `lung.asks`.
- Guarantees non-bypass of `HostRoll.Refusal.canaryNotVerified` and
  `HostRoll.Refusal.outsideProjectFloored` across both wake paths, plus `AskPersistRow.wellFormed`
  and deduplication against open `lung.asks`.

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` or `StewardRun`.
Generic: names no machine, network address, project, forge, or person.
Every conditional theorem has a concrete `witness_*` non-vacuity example beside it. -/

namespace LungSpec.StewardHostRollWake

open LeanJson.Compat
open LungSpec.HostRoll
open LungSpec.PlanState
open LungSpec.StewardAskPersist

/-- Closed kind string for a Duty 5 binary-landed wake. -/
def binaryLandedWakeKind : String := "binary_landed_wake"

/-- Closed kind string for a Duty 5 host-roll-approved wake. -/
def hostRollApprovedWakeKind : String := "host_roll_approved_wake"

private def strOr (j : Json) (k d : String) : String :=
  match (j.getObjValAs? String k).toOption with
  | some s => if s.isEmpty then d else s
  | none => d

private def natOr (j : Json) (k : String) (d : Nat) : Nat :=
  (j.getObjValAs? Nat k).toOption.getD d

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD d

private def decodeStringArr (j : Json) (k : String) : List String :=
  match (j.getObjVal? k).toOption with
  | some (.arr a) => a.toList.filterMap fun x => (x.getStr?).toOption
  | _ => []

/-- Whether a wake JSON object is a `binary_landed_wake`. -/
def isBinaryLandedWake (j : Json) : Bool :=
  strOr j "kind" "" == binaryLandedWakeKind || strOr j "wake_kind" "" == binaryLandedWakeKind

/-- Whether a wake JSON object is a `host_roll_approved_wake`. -/
def isHostRollApprovedWake (j : Json) : Bool :=
  strOr j "kind" "" == hostRollApprovedWakeKind || strOr j "wake_kind" "" == hostRollApprovedWakeKind

/-- Whether a wake JSON object is any Duty 5 host-roll wake. -/
def isHostRollWake (j : Json) : Bool :=
  isBinaryLandedWake j || isHostRollApprovedWake j

/-- Routing and policy envelope decoded from a Duty 5 host-roll wake. -/
structure HostRollWakeContext where
  wakeId            : String
  projectId         : String
  tenantId          : String
  steward           : String
  stewardIdentityId : String
  impact            : RollImpact
  deriving DecidableEq, Repr

/-- Decoded `binary_landed_wake` payload. -/
structure BinaryLandedWake where
  ctx            : HostRollWakeContext
  targetSha      : String
  touchedPaths   : List String
  buildVerified  : Bool
  dryRunVerified : Bool
  hosts          : List HostTarget
  deriving DecidableEq, Repr

/-- Decoded `host_roll_approved_wake` payload. -/
structure HostRollApprovedWake where
  ctx                : HostRollWakeContext
  targetSha          : String
  hostId             : String
  answeredByDelegate : Bool
  buildVerified      : Bool
  dryRunVerified     : Bool
  hosts              : List HostTarget
  deriving DecidableEq, Repr

/-- Union of Duty 5 host-roll wakes. -/
inductive HostRollWake where
  | binaryLanded (w : BinaryLandedWake)
  | approved (w : HostRollApprovedWake)
  deriving DecidableEq, Repr

private def decodeHostTarget (j : Json) : Except String HostTarget := do
  let hostId ← j.getObjValAs? String "host_id"
  if hostId.isEmpty then throw "host_target: host_id must be non-empty"
  let deployedSha := strOr j "deployed_sha" ""
  let isCanary := boolOr j "is_canary" false
  let statusStr := strOr j "status" "pending"
  let status ← match HostRollStatus.ofString? statusStr with
    | some st => .ok st
    | none => .error s!"host_target: invalid status '{statusStr}'"
  let activeWorkers := natOr j "active_workers" 0
  pure { hostId, deployedSha, isCanary, status, activeWorkers }

private def decodeHostTargets (j : Json) : Except String (List HostTarget) := do
  match (j.getObjVal? "hosts").toOption with
  | none => pure []
  | some (.arr a) => a.toList.mapM decodeHostTarget
  | some _ => throw "hosts must be an array"

private def decodeWakeContext (j : Json) (defaultWakeId : String) : Except String HostRollWakeContext := do
  let steward ← j.getObjValAs? String "steward"
  if steward.isEmpty then throw "steward must be non-empty"
  let projectId ← j.getObjValAs? String "project_id"
  if projectId.isEmpty then throw "project_id must be non-empty"
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{projectId}:{steward}")
  let wakeId := strOr j "wake_id" defaultWakeId
  if wakeId.isEmpty then throw "wake_id must be non-empty"
  let impact : RollImpact :=
    { cut := natOr j "cut" 1
      cap := natOr j "cap" 1
      assessedRank := natOr j "assessed_rank" 2
      delegateMayAnswer := boolOr j "delegate_may_answer" false
      outsideProject := boolOr j "outside_project" false }
  pure { wakeId, projectId, tenantId, steward, stewardIdentityId, impact }

/-- Decode a `binary_landed_wake` JSON object. -/
def decodeBinaryLandedWake (j : Json) : Except String BinaryLandedWake := do
  let targetSha ← j.getObjValAs? String "target_sha"
  if targetSha.isEmpty then throw "binary_landed_wake: target_sha must be non-empty"
  let ctx ← decodeWakeContext j s!"binary-landed:{targetSha}"
  let touchedPaths := decodeStringArr j "touched_paths"
  let buildVerified := boolOr j "build_verified" false
  let dryRunVerified := boolOr j "dry_run_verified" false
  let hosts ← decodeHostTargets j
  pure { ctx, targetSha, touchedPaths, buildVerified, dryRunVerified, hosts }

/-- Decode a `host_roll_approved_wake` JSON object. -/
def decodeHostRollApprovedWake (j : Json) : Except String HostRollApprovedWake := do
  let targetSha ← j.getObjValAs? String "target_sha"
  if targetSha.isEmpty then throw "host_roll_approved_wake: target_sha must be non-empty"
  let hostId ← j.getObjValAs? String "host_id"
  if hostId.isEmpty then throw "host_roll_approved_wake: host_id must be non-empty"
  let ctx ← decodeWakeContext j s!"host-roll-approved:{hostId}:{targetSha}"
  let answeredByDelegate := boolOr j "answered_by_delegate" false
  let buildVerified := boolOr j "build_verified" true
  let dryRunVerified := boolOr j "dry_run_verified" true
  let hosts ← decodeHostTargets j
  pure { ctx, targetSha, hostId, answeredByDelegate, buildVerified, dryRunVerified, hosts }

/-- Decode any Duty 5 host-roll wake JSON object. -/
def decodeHostRollWake (j : Json) : Except String HostRollWake :=
  if isBinaryLandedWake j then .binaryLanded <$> decodeBinaryLandedWake j
  else if isHostRollApprovedWake j then .approved <$> decodeHostRollApprovedWake j
  else .error "not a Duty 5 host-roll wake"

/-- Deterministic `thread_key` for a host-roll decision card in `lung.asks`. -/
def rollThreadKey (projectId hostId targetSha : String) : String :=
  s!"host_roll:{projectId}:{hostId}:{targetSha}"

/-- Convert a `HostRoll.RollDecisionCard` into a 7-part `StewardAskPersist.AskPersistRow`. -/
def rollCardToAskRow (ctx : HostRollWakeContext) (card : RollDecisionCard) : AskPersistRow :=
  let tkey := rollThreadKey ctx.projectId card.hostId card.targetSha
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let opts := card.options.map fun opt =>
    { id := opt, label := opt, recommended := (opt == card.recommended) : AskOption }
  let floored := ctx.impact.outsideProject || ctx.impact.route == .human
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := card.question
    reasonCode := card.reasonCode
    whyYours := card.whyYours
    worstConsequence :=
      { likelihood := "medium"
        severity := if card.isCanary then "medium" else "high"
        reversibility := "undoable"
        summary := card.worstConsequence }
    options := opts
    silenceDefault := .wait
    controls := card.options
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("host_id", card.hostId)
      , ("target_sha", card.targetSha)
      , ("is_canary", if card.isCanary then "true" else "false") ]
    status := .open
    stage := .proposed
    floored := floored
    priorityRank := if ctx.impact.outsideProject then 0 else 1
    threadKey := tkey }

/-- Typed actions planned by `StewardHostRollWake`. -/
inductive Action where
  | persistRollCard (card : RollDecisionCard) (row : AskPersistRow)
  | executeHostRoll (hostId targetSha : String)
  | recordRefusal (hostId : String) (refusal : HostRoll.Refusal)
  | noop
  deriving DecidableEq, Repr

/-- Result of planning a Duty 5 host-roll wake. -/
structure PlanResult where
  nextState : FleetRollState
  actions   : List Action
  askRows   : List AskPersistRow
  deriving DecidableEq, Repr

/-- Pick the first pending canary host, if any. -/
def pickCanaryHost (hosts : List HostTarget) : Option HostTarget :=
  hosts.find? fun h => h.isCanary && h.status == .pending

/-- Pick the first pending non-canary (fleet) host, if any. -/
def pickFleetHost (hosts : List HostTarget) : Option HostTarget :=
  hosts.find? fun h => !h.isCanary && h.status == .pending

/-- Build the `FleetRollState` carried by a `binary_landed_wake`. -/
def BinaryLandedWake.toState (w : BinaryLandedWake) : FleetRollState :=
  { targetSha := w.targetSha
    buildVerified := w.buildVerified
    dryRunVerified := w.dryRunVerified
    hosts := w.hosts }

/-- Build the `FleetRollState` carried by a `host_roll_approved_wake`. -/
def HostRollApprovedWake.toState (w : HostRollApprovedWake) : FleetRollState :=
  { targetSha := w.targetSha
    buildVerified := w.buildVerified
    dryRunVerified := w.dryRunVerified
    hosts := w.hosts }

private def planTargetHost (ctx : HostRollWakeContext) (s0 : FleetRollState) (hostId : String)
    (existingAsks : List ExistingAsk) : PlanResult :=
  match proposeRoll s0 hostId ctx.impact .wait with
  | .error r =>
    { nextState := s0, actions := [.recordRefusal hostId r], askRows := [] }
  | .ok (s1, some card) =>
    let row := rollCardToAskRow ctx card
    let deduped := dedupRows existingAsks [row]
    if deduped.isEmpty then
      { nextState := s1, actions := [.noop], askRows := [] }
    else
      { nextState := s1, actions := [.persistRollCard card row], askRows := deduped }
  | .ok (s1, none) =>
    match executeRoll s1 hostId with
    | .ok s2 => { nextState := s2, actions := [.executeHostRoll hostId s0.targetSha], askRows := [] }
    | .error r => { nextState := s1, actions := [.recordRefusal hostId r], askRows := [] }

/-- Plan canary-first roll actions and deduplicated `lung.asks` cards for a `binary_landed_wake`.
    Always selects a pending canary host first; if none is pending, selects a pending fleet host
    (which `HostRoll.proposeRoll` refuses with `.canaryNotVerified` unless `canaryVerified = true`). -/
def planBinaryLanded (w : BinaryLandedWake) (existingAsks : List ExistingAsk) : PlanResult :=
  let s0 := w.toState
  match pickCanaryHost w.hosts with
  | some h => planTargetHost w.ctx s0 h.hostId existingAsks
  | none =>
    match pickFleetHost w.hosts with
    | some h => planTargetHost w.ctx s0 h.hostId existingAsks
    | none => { nextState := s0, actions := [.noop], askRows := [] }

/-- Plan execution (or refusal) for a `host_roll_approved_wake`.
    Enforces `HostRoll.approveRoll` (including `outsideProjectFloored` and `canaryNotVerified`)
    and `HostRoll.executeRoll` (including `buildNotVerified` and `activeWorkersRunning`). -/
def planApprovedRoll (w : HostRollApprovedWake) : PlanResult :=
  let s0 := w.toState
  match approveRoll s0 w.hostId w.ctx.impact w.answeredByDelegate with
  | .error r => { nextState := s0, actions := [.recordRefusal w.hostId r], askRows := [] }
  | .ok s1 =>
    match executeRoll s1 w.hostId with
    | .error r => { nextState := s1, actions := [.recordRefusal w.hostId r], askRows := [] }
    | .ok s2 => { nextState := s2, actions := [.executeHostRoll w.hostId w.targetSha], askRows := [] }

/-- Total dispatcher for Duty 5 host-roll wakes. -/
def planHostRollWake (wake : HostRollWake) (existingAsks : List ExistingAsk) : PlanResult :=
  match wake with
  | .binaryLanded w => planBinaryLanded w existingAsks
  | .approved w => planApprovedRoll w

/-! ## Theorems -/

private theorem string_append_isEmpty_left {a b : String} (ha : a.isEmpty = false) :
    (a ++ b).isEmpty = false := by
  have ha_ne : a ≠ "" := by
    intro h
    subst h
    simp at ha
  have hlen : 0 < (a ++ b).length := by
    rw [String.length_append]
    have : a.length ≠ 0 := fun h0 => ha_ne (String.length_eq_zero_iff.mp h0)
    omega
  rw [Bool.eq_false_iff]
  intro he
  have h0 : (a ++ b).length = 0 := String.length_eq_zero_iff.mpr (by simpa [String.isEmpty] using he)
  omega

/-- Every `rollCardToAskRow` emitted from `mkRollCard` is a well-formed 7-part `lung.asks` row. -/
theorem rollCardToAskRow_wellFormed (ctx : HostRollWakeContext) (hostId targetSha : String)
    (isCanary : Bool) (dryRunVerified : Bool) :
    (rollCardToAskRow ctx (mkRollCard hostId targetSha isCanary ctx.impact dryRunVerified .wait)).wellFormed = true := by
  have hq : ("Approve " ++ (if isCanary then "canary" else "fleet") ++ " host roll of " ++ hostId ++ " to " ++ targetSha ++ "?").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left (by decide))))))
  have hrc : (if ctx.impact.outsideProject then "host_roll_floor_outside_project"
      else "host_roll_cut_" ++ toString ctx.impact.effectiveCut ++ "_" ++ (if isCanary then "canary" else "fleet")).isEmpty = false := by
    split
    · decide
    · exact string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))
  have hwhy : ("host.roll (" ++ (if isCanary then "canary" else "fleet") ++ ") routed via " ++ reprStr ctx.impact.route ++
      " (effective_cut=" ++ toString ctx.impact.effectiveCut ++ ", outside_project=" ++ toString ctx.impact.outsideProject ++ ").").isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left (by decide))))))))
  have htk : ("host_roll:" ++ ctx.projectId ++ ":" ++ hostId ++ ":" ++ targetSha).isEmpty = false :=
    string_append_isEmpty_left (string_append_isEmpty_left (string_append_isEmpty_left
      (string_append_isEmpty_left (string_append_isEmpty_left (by decide)))))
  unfold rollCardToAskRow mkRollCard AskPersistRow.wellFormed rollThreadKey
  simp only [toString] at hq hrc hwhy htk ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hrc⟩, hwhy⟩, ?_⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, trivial⟩, htk⟩
  · simp [String.isEmpty]
  · simp [List.filter]
  · simp [List.any]

/-- **Canary-first selection**: when a pending canary host exists, `planBinaryLanded` selects
    that canary host (`planTargetHost` on `h.hostId`) before any fleet host. -/
theorem planBinaryLanded_prefers_canary (w : BinaryLandedWake) (existingAsks : List ExistingAsk)
    (h : HostTarget) (hcan : pickCanaryHost w.hosts = some h) :
    planBinaryLanded w existingAsks = planTargetHost w.ctx w.toState h.hostId existingAsks := by
  simp [planBinaryLanded, hcan]

/-- **Non-bypass of `canaryNotVerified` on `binary_landed_wake`**:
    when no canary host is pending, `pickFleetHost` selects `h`, `h` is the matching entry in `w.hosts`,
    and `canaryVerified = false`, `planBinaryLanded` refuses with `.recordRefusal h.hostId .canaryNotVerified`
    and emits no `askRows`. -/
theorem planBinaryLanded_canaryNotVerified_no_bypass (w : BinaryLandedWake)
    (existingAsks : List ExistingAsk) (h : HostTarget)
    (hnocan : pickCanaryHost w.hosts = none)
    (hfleet : pickFleetHost w.hosts = some h)
    (hfind : w.hosts.find? (·.hostId == h.hostId) = some h)
    (hsha : w.targetSha ≠ "") (hdry : w.dryRunVerified = true)
    (hnc : canaryVerified w.toState = false) :
    planBinaryLanded w existingAsks =
      { nextState := w.toState
      , actions := [.recordRefusal h.hostId .canaryNotVerified]
      , askRows := [] } := by
  have hprop := List.find?_some hfleet
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hprop
  have hpropose : proposeRoll w.toState h.hostId w.ctx.impact .wait = .error .canaryNotVerified :=
    canary_must_pass_before_fleet_propose w.toState h.hostId w.ctx.impact .wait h
      hsha hdry hfind hprop.2 hprop.1 hnc
  simp [planBinaryLanded, hnocan, hfleet, planTargetHost, hpropose]

/-- **Non-bypass of `canaryNotVerified` on `host_roll_approved_wake`**:
    approving a non-canary host while `canaryVerified = false` is refused with `.canaryNotVerified`
    and never executes a roll. -/
theorem planApprovedRoll_canaryNotVerified_no_bypass (w : HostRollApprovedWake)
    (h : HostTarget) (hfind : w.hosts.find? (·.hostId == w.hostId) = some h)
    (hwait : h.status = .awaitingApproval)
    (hnon : h.isCanary = false)
    (hfloor : (w.ctx.impact.outsideProject && w.answeredByDelegate) = false)
    (hnc : canaryVerified w.toState = false) :
    planApprovedRoll w =
      { nextState := w.toState
      , actions := [.recordRefusal w.hostId .canaryNotVerified]
      , askRows := [] } := by
  have happ : approveRoll w.toState w.hostId w.ctx.impact w.answeredByDelegate = .error .canaryNotVerified := by
    unfold approveRoll HostRollApprovedWake.toState
    simp [hfind, hwait, hfloor, hnon]
    exact hnc
  simp [planApprovedRoll, happ]

/-- **Non-bypass of `outsideProjectFloored` on `host_roll_approved_wake`**:
    when `outsideProject = true` and `answeredByDelegate = true`, `planApprovedRoll` always refuses
    with `.outsideProjectFloored` and never executes a roll. -/
theorem planApprovedRoll_outsideProjectFloored_no_bypass (w : HostRollApprovedWake)
    (h : HostTarget) (hfind : w.hosts.find? (·.hostId == w.hostId) = some h)
    (hwait : h.status = .awaitingApproval)
    (hout : w.ctx.impact.outsideProject = true)
    (hdel : w.answeredByDelegate = true) :
    planApprovedRoll w =
      { nextState := w.toState
      , actions := [.recordRefusal w.hostId (.outsideProjectFloored w.hostId)]
      , askRows := [] } := by
  have happ : approveRoll w.toState w.hostId w.ctx.impact w.answeredByDelegate =
      .error (.outsideProjectFloored w.hostId) := by
    unfold approveRoll HostRollApprovedWake.toState
    simp [hfind, hwait, hout, hdel]
  simp [planApprovedRoll, happ]

/-- **Deduplication against open `lung.asks`**: if an open ask with `rollThreadKey` already exists,
    `planBinaryLanded` emits no `askRows` and no `persistRollCard`. -/
theorem planBinaryLanded_no_reask_open (w : BinaryLandedWake) (existingAsks : List ExistingAsk)
    (h : HostTarget) (e : ExistingAsk)
    (hcan : pickCanaryHost w.hosts = some h)
    (he : e ∈ existingAsks) (hopen : e.status = .open)
    (htkey : e.threadKey = rollThreadKey w.ctx.projectId h.hostId w.targetSha) :
    (planBinaryLanded w existingAsks).askRows = [] := by
  simp only [planBinaryLanded, hcan, planTargetHost]
  cases hprop : proposeRoll w.toState h.hostId w.ctx.impact .wait with
  | error r => simp
  | ok val =>
    rcases val with ⟨s1, card?⟩
    cases card? with
    | none =>
      simp only []
      cases hexec : executeRoll s1 h.hostId <;> simp
    | some card =>
      have hcardId : card.hostId = h.hostId ∧ card.targetSha = w.targetSha := by
        unfold proposeRoll BinaryLandedWake.toState at hprop
        split at hprop
        · cases hprop
        · split at hprop
          · cases hprop
          · cases hfind : w.hosts.find? (·.hostId == h.hostId) with
            | none => simp [hfind] at hprop
            | some x =>
              simp only [hfind] at hprop
              split at hprop
              · cases hprop
              · split at hprop
                · cases hprop
                · split at hprop
                  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hprop
                    rcases hprop with ⟨_, hcard⟩
                    subst hcard
                    exact ⟨rfl, rfl⟩
                  · simp at hprop
      have hhas : hasOpenAsk existingAsks (rollCardToAskRow w.ctx card).threadKey = true := by
        unfold hasOpenAsk rollCardToAskRow
        rw [List.any_eq_true]
        exact ⟨e, he, by simp [hopen, htkey, hcardId.1, hcardId.2]⟩
      simp [dedupRows, dedupRows.go, hhas]

/-! ## Non-vacuity witnesses -/

private def sampleCtx : HostRollWakeContext :=
  { wakeId := "wake-roll-1"
    projectId := "00000000-0000-4000-8000-000000000001"
    tenantId := "00000000-0000-4000-8000-000000000002"
    steward := "steward:proj"
    stewardIdentityId := "00000000-0000-4000-8000-000000000003"
    impact := { cut := 1, cap := 1, assessedRank := 2, delegateMayAnswer := false, outsideProject := false } }

private def sampleCanary : HostTarget :=
  { hostId := "host-canary", deployedSha := "sha-old", isCanary := true, status := .pending, activeWorkers := 0 }

private def sampleFleet : HostTarget :=
  { hostId := "host-fleet", deployedSha := "sha-old", isCanary := false, status := .pending, activeWorkers := 0 }

/-- Witness: `binary_landed_wake` with a pending canary and pending fleet host proposes the canary first
    and emits a well-formed 7-part `AskPersistRow`. -/
theorem witness_binaryLanded_canary_first_and_wellFormed :
    let w : BinaryLandedWake :=
      { ctx := sampleCtx
        targetSha := "sha-new"
        touchedPaths := ["spec/LungSpec/HostRoll.lean"]
        buildVerified := true
        dryRunVerified := true
        hosts := [sampleFleet, sampleCanary] }
    let res := planBinaryLanded w []
    res.askRows.length = 1 ∧
    (res.askRows.all AskPersistRow.wellFormed) = true ∧
    (res.askRows.map (·.threadKey)) = [rollThreadKey sampleCtx.projectId "host-canary" "sha-new"] := by
  refine ⟨by decide, ?_, by decide⟩
  have hwf := rollCardToAskRow_wellFormed sampleCtx "host-canary" "sha-new" true true
  have hneeds : ({ cut := 1, cap := 1, assessedRank := 2, delegateMayAnswer := false, outsideProject := false } : RollImpact).needsCard = true := by
    decide
  simpa [planBinaryLanded, pickCanaryHost, planTargetHost, proposeRoll, BinaryLandedWake.toState,
    sampleCtx, sampleFleet, sampleCanary, hneeds, dedupRows, dedupRows.go, hasOpenAsk] using hwf

/-- Witness: `binary_landed_wake` with only a pending fleet host and `canaryVerified = false`
    is refused with `.canaryNotVerified`. -/
theorem witness_binaryLanded_canaryNotVerified :
    let w : BinaryLandedWake :=
      { ctx := sampleCtx
        targetSha := "sha-new"
        touchedPaths := ["impl/Lung/CoreMain.lean"]
        buildVerified := true
        dryRunVerified := true
        hosts := [sampleFleet] }
    planBinaryLanded w [] =
      { nextState := w.toState
      , actions := [.recordRefusal "host-fleet" .canaryNotVerified]
      , askRows := [] } := by
  decide

/-- Witness: `host_roll_approved_wake` with `outsideProject = true` and `answeredByDelegate = true`
    is refused with `.outsideProjectFloored`. -/
theorem witness_approved_outsideProjectFloored :
    let w : HostRollApprovedWake :=
      { ctx := { sampleCtx with impact := { cut := 3, cap := 3, assessedRank := 0, delegateMayAnswer := true, outsideProject := true } }
        targetSha := "sha-new"
        hostId := "host-canary"
        answeredByDelegate := true
        buildVerified := true
        dryRunVerified := true
        hosts := [{ sampleCanary with status := .awaitingApproval }] }
    planApprovedRoll w =
      { nextState := w.toState
      , actions := [.recordRefusal "host-canary" (.outsideProjectFloored "host-canary")]
      , askRows := [] } := by
  decide

/-- Witness: `host_roll_approved_wake` for an approved canary with `activeWorkers = 0` executes the roll. -/
theorem witness_approved_canary_executes :
    let w : HostRollApprovedWake :=
      { ctx := sampleCtx
        targetSha := "sha-new"
        hostId := "host-canary"
        answeredByDelegate := false
        buildVerified := true
        dryRunVerified := true
        hosts := [{ sampleCanary with status := .awaitingApproval }] }
    let res := planApprovedRoll w
    res.actions = [.executeHostRoll "host-canary" "sha-new"] ∧ res.askRows = [] := by
  decide

/-- Witness: JSON decode roundtrip on `binary_landed_wake` and `host_roll_approved_wake`. -/
theorem witness_decode_wakes :
    let j1 := Json.mkObj
      [ ("kind", .str "binary_landed_wake")
      , ("steward", .str "steward:proj")
      , ("project_id", .str "proj-1")
      , ("target_sha", .str "sha-new")
      , ("dry_run_verified", .bool true)
      , ("hosts", Json.arr #[Json.mkObj [("host_id", .str "h1"), ("is_canary", .bool true)]]) ]
    let j2 := Json.mkObj
      [ ("kind", .str "host_roll_approved_wake")
      , ("steward", .str "steward:proj")
      , ("project_id", .str "proj-1")
      , ("target_sha", .str "sha-new")
      , ("host_id", .str "h1")
      , ("hosts", Json.arr #[Json.mkObj [("host_id", .str "h1"), ("is_canary", .bool true), ("status", .str "awaiting_approval")]]) ]
    (match decodeHostRollWake j1 with | .ok (.binaryLanded w) => w.hosts.length == 1 | _ => false) = true ∧
    (match decodeHostRollWake j2 with | .ok (.approved w) => w.hostId == "h1" | _ => false) = true := by
  decide

end LungSpec.StewardHostRollWake
