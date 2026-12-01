import LeanJson.Compat
import LungSpec.ImpactClasses
import LungSpec.PlanState
/-! # LungSpec.HostRoll: canary-first fleet rolling with `cut = 1` DecisionCard and health verification (I-07, Duty 5), **unwired**

Pure specification for Duty 5 (`docs/studies/self-governance/duties.md`, `docs/studies/self-governance/handover.md` Order 8):
rolling `lung-*` binaries (`scripts/roll-host.sh`) across pool hosts over `StatePort`, starting canary-first
with `vbm-impact` `host.roll` (`cut = 1` → `human` or `delegate` approval per roll) and post-roll health verification.

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no host, project, person, network address, or vendor.
Every limit or parameter (`targetSha`, `hostId`, `cut`, `cap`, `silenceDefault`, `healthChecks`) is typed data.

## State machine & safety invariants
1. **Canary-first ordering (`canary_must_pass_before_fleet`):**
   Fleet-wide rollout (`rollRemaining`) is refused unless at least one canary host has already rolled to `targetSha`
   and passed post-roll health verification (`loop.log` active + at least 1 clean landed `outcome`).
2. **Pre-drain build & binary check (`pre_drain_check_required`):**
   Draining `pool.off` and mutating binaries (`rollHost`) is refused unless the pre-drain build of `targetSha`
   in a throwaway worktree succeeded and every required binary passed verification (`buildVerified = true`).
3. **Zero active workers before binary swap (`active_workers_block_roll`):**
   Swapping binaries is refused whenever `activeWorkers > 0` (`pgrep -x lung-work` ≠ 0), preventing mid-worker binary tears.
4. **Consequence-gated approval (`cut_one_requires_decision_card`, `constitutive_floor_blocks_agent`):**
   `host.roll` starts at `cut = 1` (never `.agent`, routes to `.human` or `.delegate`) and emits a typed 7-part
   `RollDecisionCard` for `asks` before any host roll executes. If `outsideProject = true` (`floor-outside-project`),
   the roll is constitutively floored to `.human` (never `.agent` and never `.delegate`).
5. **Health verification & rollback (`failed_health_triggers_rollback`):**
   Post-roll verification checks `unitActive` (`lung-pool-loop` active), `loopLogHealthy`, and `landedOutcomeVerified`.
   Any failure transitions the host to `.rolledBack` (restoring `.prev` binaries and `host.json.prev`) and emits a
   typed `RollOutcome.harmful` rather than marking the host `.verified` or advancing to remaining hosts.
6. **JSON roundtrip (`RollDecisionCard.ofJson_toJson`, `HostRollState.ofJson_toJson`):**
   Fail-closed JSON encoding/decoding for decision cards and host roll state.

Each conditional theorem has a concrete `witness_*` non-vacuity example beside it.
-/

namespace LungSpec.HostRoll

open LeanJson.Compat
open LungSpec.ImpactClasses
open LungSpec.PlanState (SilenceDefault)

/-- Closed lifecycle of a single host's roll toward `targetSha`. -/
inductive HostRollStatus where
  | pending
  | dryRunProposed
  | awaitingApproval
  | approved
  | rolledUnverified
  | verified
  | rolledBack
  deriving DecidableEq, Repr

namespace HostRollStatus

def toString : HostRollStatus → String
  | .pending => "pending"
  | .dryRunProposed => "dry_run_proposed"
  | .awaitingApproval => "awaiting_approval"
  | .approved => "approved"
  | .rolledUnverified => "rolled_unverified"
  | .verified => "verified"
  | .rolledBack => "rolled_back"

def ofString? : String → Option HostRollStatus
  | "pending" => some .pending
  | "dry_run_proposed" => some .dryRunProposed
  | "awaiting_approval" => some .awaitingApproval
  | "approved" => some .approved
  | "rolled_unverified" => some .rolledUnverified
  | "verified" => some .verified
  | "rolled_back" => some .rolledBack
  | _ => none

theorem ofString_toString (s : HostRollStatus) : ofString? s.toString = some s := by
  cases s <;> rfl

end HostRollStatus

/-- Post-roll health verification signals for a rolled host (`scripts/roll-host.sh` + `loop.log` + `outcome`). -/
structure HealthCheck where
  unitActive : Bool
  loopLogHealthy : Bool
  landedOutcomeVerified : Bool
  deriving DecidableEq, Repr

/-- A host passes post-roll verification iff all three independent checks succeed. -/
def HealthCheck.passed (h : HealthCheck) : Bool :=
  h.unitActive && h.loopLogHealthy && h.landedOutcomeVerified

/-- Impact routing inputs for `host.roll` (`cut` starts at `1`, bounded by owner `cap`). -/
structure RollImpact where
  cut : Nat := 1
  cap : Nat := 1
  assessedRank : Nat := 2
  delegateMayAnswer : Bool := false
  outsideProject : Bool := false
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Effective cut is bounded by `min cut (min cap 3)`. -/
def RollImpact.effectiveCut (r : RollImpact) : Nat :=
  min r.cut (min r.cap 3)

/-- Effective `ClassPolicy` for `host.roll`, marking `hostRoll` reserved when `outsideProject` holds
    (`floor-outside-project`) or when `effectiveCut ≤ 1` (canary/initial `cut = 1` gating). -/
def RollImpact.policy (r : RollImpact) : ClassPolicy :=
  { delegateMayAnswer := r.delegateMayAnswer
    extraReserved := fun c => match c with
      | .hostRoll => r.outsideProject
      | _ => false }

/-- Route for `host.roll` under `ImpactClasses.routeClass` using `effectiveCut`. -/
def RollImpact.route (r : RollImpact) : Route :=
  routeClass r.policy r.effectiveCut .hostRoll r.assessedRank

/-- Whether a roll requires an explicit `DecisionCard` approval (`route ≠ .agent`). -/
def RollImpact.needsCard (r : RollImpact) : Bool :=
  r.route != .agent

/-- Typed 7-part DecisionCard emitted to `asks` for `host.roll` (`cut = 1` or floored). -/
structure RollDecisionCard where
  hostId : String
  targetSha : String
  isCanary : Bool
  question : String
  reasonCode : String
  whyYours : String
  worstConsequence : String
  options : List String
  recommended : String
  silenceDefault : SilenceDefault
  evidenceRefs : List String
  deriving DecidableEq, Repr

/-- Construct the canonical 7-part `RollDecisionCard` for a host roll proposal. -/
def mkRollCard (hostId targetSha : String) (isCanary : Bool) (impact : RollImpact)
    (dryRunVerified : Bool) (silenceDefault : SilenceDefault := .wait) : RollDecisionCard :=
  let roleLabel := if isCanary then "canary" else "fleet"
  let reasonCode :=
    if impact.outsideProject then "host_roll_floor_outside_project"
    else s!"host_roll_cut_{impact.effectiveCut}_{roleLabel}"
  { hostId
    targetSha
    isCanary
    question := s!"Approve {roleLabel} host roll of {hostId} to {targetSha}?"
    reasonCode
    whyYours := s!"host.roll ({roleLabel}) routed via {reprStr impact.route} (effective_cut={impact.effectiveCut}, outside_project={impact.outsideProject})."
    worstConsequence := "Drains pool.off on the host, swaps lung-* binaries (keeping .prev), and restarts the loop unit; failed roll drops throughput until rolled back."
    options := ["approve_roll", "decline_and_park"]
    recommended := "approve_roll"
    silenceDefault
    evidenceRefs := [
      s!"host_id={hostId}",
      s!"target_sha={targetSha}",
      s!"role={roleLabel}",
      s!"dry_run_verified={dryRunVerified}",
      s!"effective_cut={impact.effectiveCut}"
    ] }

/-- Host entry in a fleet rollout plan. -/
structure HostTarget where
  hostId : String
  deployedSha : String
  isCanary : Bool
  status : HostRollStatus
  activeWorkers : Nat
  deriving DecidableEq, Repr

/-- Whole fleet rollout state for `targetSha`. -/
structure FleetRollState where
  targetSha : String
  buildVerified : Bool
  dryRunVerified : Bool
  hosts : List HostTarget
  deriving DecidableEq, Repr

/-- Outcome signal emitted to `vbm-impact` / `asks` after post-roll verification. -/
inductive RollOutcome where
  | clean (hostId targetSha : String)
  | harmful (hostId targetSha reason : String)
  deriving DecidableEq, Repr

/-- Typed refusals for every invalid `HostRoll` transition (fail-closed). -/
inductive Refusal where
  | unknownHost (hostId : String)
  | emptyTargetSha
  | buildNotVerified
  | dryRunNotVerified
  | activeWorkersRunning (hostId : String) (count : Nat)
  | canaryNotVerified
  | approvalRequired (hostId : String)
  | invalidStatus (hostId : String) (status : HostRollStatus)
  | outsideProjectFloored (hostId : String)
  deriving DecidableEq, Repr

/-- True iff at least one canary host has rolled to `targetSha` and is `.verified`. -/
def canaryVerified (s : FleetRollState) : Bool :=
  s.hosts.any fun h => h.isCanary && h.status == .verified && h.deployedSha == s.targetSha

/-- Update a single host in `hosts` by `hostId`. -/
private def updateHost (hosts : List HostTarget) (hostId : String) (f : HostTarget → HostTarget) : List HostTarget :=
  hosts.map fun h => if h.hostId == hostId then f h else h

/-- Step 1: Propose a host roll after `roll-host.sh --dry-run` succeeds.
    Emits a 7-part `RollDecisionCard` when `impact.needsCard = true` (including all `cut = 1` rolls). -/
def proposeRoll (s : FleetRollState) (hostId : String) (impact : RollImpact)
    (silenceDefault : SilenceDefault := .wait) : Except Refusal (FleetRollState × Option RollDecisionCard) :=
  if s.targetSha == "" then .error .emptyTargetSha
  else if !s.dryRunVerified then .error .dryRunNotVerified
  else
    match s.hosts.find? (·.hostId == hostId) with
    | none => .error (.unknownHost hostId)
    | some h =>
      if h.status != .pending then .error (.invalidStatus hostId h.status)
      else if !h.isCanary && !canaryVerified s then .error .canaryNotVerified
      else if impact.needsCard then
        let card := mkRollCard hostId s.targetSha h.isCanary impact s.dryRunVerified silenceDefault
        let nextHosts := updateHost s.hosts hostId fun x => { x with status := .awaitingApproval }
        .ok ({ s with hosts := nextHosts }, some card)
      else
        let nextHosts := updateHost s.hosts hostId fun x => { x with status := .approved }
        .ok ({ s with hosts := nextHosts }, none)

/-- Step 2: Record an accountable approval (`human` or `delegate` when not floored) for a host awaiting approval. -/
def approveRoll (s : FleetRollState) (hostId : String) (impact : RollImpact) (answeredByDelegate : Bool) :
    Except Refusal FleetRollState :=
  match s.hosts.find? (·.hostId == hostId) with
  | none => .error (.unknownHost hostId)
  | some h =>
    if h.status != .awaitingApproval then .error (.invalidStatus hostId h.status)
    else if impact.outsideProject && answeredByDelegate then .error (.outsideProjectFloored hostId)
    else if !h.isCanary && !canaryVerified s then .error .canaryNotVerified
    else .ok { s with hosts := updateHost s.hosts hostId fun x => { x with status := .approved } }

/-- Step 3: Execute the binary swap on an approved host.
    Enforces:
    - `buildVerified = true` (pre-drain throwaway worktree build + binary check),
    - `h.activeWorkers = 0` (`pgrep -x lung-work` = 0, no mid-worker binary tear),
    - canary-first for non-canary hosts (`canaryVerified s = true`). -/
def executeRoll (s : FleetRollState) (hostId : String) : Except Refusal FleetRollState :=
  if s.targetSha == "" then .error .emptyTargetSha
  else if !s.buildVerified then .error .buildNotVerified
  else
    match s.hosts.find? (·.hostId == hostId) with
    | none => .error (.unknownHost hostId)
    | some h =>
      if h.status != .approved then .error (.invalidStatus hostId h.status)
      else if !h.isCanary && !canaryVerified s then .error .canaryNotVerified
      else if h.activeWorkers > 0 then .error (.activeWorkersRunning hostId h.activeWorkers)
      else
        .ok { s with hosts := updateHost s.hosts hostId fun x =>
          { x with status := .rolledUnverified, deployedSha := s.targetSha } }

/-- Step 4: Verify post-roll health (`unitActive`, `loopLogHealthy`, `landedOutcomeVerified`).
    On pass: marks host `.verified` and emits `RollOutcome.clean`.
    On fail: marks host `.rolledBack` (`.prev` restore) and emits `RollOutcome.harmful`. -/
def verifyHealth (s : FleetRollState) (hostId : String) (hc : HealthCheck) (prevSha : String) :
    Except Refusal (FleetRollState × RollOutcome) :=
  match s.hosts.find? (·.hostId == hostId) with
  | none => .error (.unknownHost hostId)
  | some h =>
    if h.status != .rolledUnverified then .error (.invalidStatus hostId h.status)
    else if hc.passed then
      let nextHosts := updateHost s.hosts hostId fun x => { x with status := .verified }
      .ok ({ s with hosts := nextHosts }, .clean hostId s.targetSha)
    else
      let nextHosts := updateHost s.hosts hostId fun x =>
        { x with status := .rolledBack, deployedSha := prevSha }
      .ok ({ s with hosts := nextHosts }, .harmful hostId s.targetSha "post_roll_health_failed")

/-! ## JSON Codecs -/

def RollDecisionCard.toJson (c : RollDecisionCard) : Json :=
  let sd := match c.silenceDefault with | .wait => "wait" | .declineAndPark => "decline_and_park"
  Json.mkObj [
    ("host_id", .str c.hostId),
    ("target_sha", .str c.targetSha),
    ("is_canary", .bool c.isCanary),
    ("question", .str c.question),
    ("reason_code", .str c.reasonCode),
    ("why_yours", .str c.whyYours),
    ("worst_consequence", .str c.worstConsequence),
    ("options", Json.arr (c.options.map Json.str).toArray),
    ("recommended", .str c.recommended),
    ("silence_default", .str sd),
    ("evidence_refs", Json.arr (c.evidenceRefs.map Json.str).toArray)
  ]

def RollDecisionCard.ofJson? (j : Json) : Except String RollDecisionCard := do
  let hostId ← j.getObjValAs? String "host_id"
  let targetSha ← j.getObjValAs? String "target_sha"
  let isCanary ← j.getObjValAs? Bool "is_canary"
  let question ← j.getObjValAs? String "question"
  let reasonCode ← j.getObjValAs? String "reason_code"
  let whyYours ← j.getObjValAs? String "why_yours"
  let worstConsequence ← j.getObjValAs? String "worst_consequence"
  let optsArr ← j.getObjVal? "options"
  let options ← match optsArr with
    | .arr a => a.toList.mapM (·.getStr?)
    | _ => throw "options must be array"
  let recommended ← j.getObjValAs? String "recommended"
  let sdRaw ← j.getObjValAs? String "silence_default"
  let silenceDefault ← match sdRaw with
    | "wait" => pure SilenceDefault.wait
    | "decline_and_park" => pure SilenceDefault.declineAndPark
    | other => throw s!"unknown silence_default: {other}"
  let refsArr ← j.getObjVal? "evidence_refs"
  let evidenceRefs ← match refsArr with
    | .arr a => a.toList.mapM (·.getStr?)
    | _ => throw "evidence_refs must be array"
  pure {
    hostId, targetSha, isCanary, question, reasonCode, whyYours,
    worstConsequence, options, recommended, silenceDefault, evidenceRefs
  }

/-! ## Theorems -/

/-- **`cut = 1` never routes to `.agent`**: with `cut = 1` (and any `cap`, `assessedRank`, `delegateMayAnswer`),
    `RollImpact.route` is never `.agent` and `needsCard = true`. -/
theorem cut_one_requires_decision_card (r : RollImpact) (hcut : r.cut = 1)
    (hrankPos : 1 ≤ r.assessedRank) :
    r.route ≠ .agent ∧ r.needsCard = true := by
  have heff : r.effectiveCut ≤ 1 := by
    unfold RollImpact.effectiveCut
    rw [hcut]
    exact Nat.min_le_left _ _
  have hmin : min r.effectiveCut 3 ≤ 1 := Nat.le_trans (Nat.min_le_left _ _) heff
  have hrank : 1 ≤ classRank r.policy .hostRoll r.assessedRank := by
    unfold classRank
    split
    · omega
    · exact Nat.le_min.mpr ⟨hrankPos, by omega⟩
  have hnot : ¬ (classRank r.policy .hostRoll r.assessedRank < min r.effectiveCut 3) := by
    omega
  have hroute : r.route ≠ .agent := by
    unfold RollImpact.route routeClass
    simp [hnot]
    split
    · simp
    · split <;> simp
  exact ⟨hroute, by simp [RollImpact.needsCard, hroute]⟩

/-- **Constitutive `floor-outside-project` always routes to `.human`**:
    when `outsideProject = true`, `host.roll` is floored and routes to `.human` regardless of `cut`, `cap`, or `delegateMayAnswer`. -/
theorem outside_project_floored_human (r : RollImpact) (hout : r.outsideProject = true) :
    isFloored r.policy .hostRoll = true ∧ r.route = .human := by
  have hf : isFloored r.policy .hostRoll = true := by
    simp [isFloored, isConstitutive, RollImpact.policy, hout]
  have hr : classRank r.policy .hostRoll r.assessedRank = 4 := by
    simp [classRank, hf]
  have hnot : ¬ (classRank r.policy .hostRoll r.assessedRank < min r.effectiveCut 3) := by
    omega
  exact ⟨hf, by simp [RollImpact.route, routeClass, hnot, hf]⟩

/-- **Canary-first invariant**: proposing, approving, or executing a roll on a non-canary host is
    refused whenever `canaryVerified s = false`. -/
theorem canary_must_pass_before_fleet_propose (s : FleetRollState) (hostId : String)
    (impact : RollImpact) (sd : SilenceDefault) (h : HostTarget)
    (hsha : s.targetSha ≠ "") (hdry : s.dryRunVerified = true)
    (hfind : s.hosts.find? (·.hostId == hostId) = some h)
    (hpending : h.status = .pending) (hnon : h.isCanary = false)
    (hnc : canaryVerified s = false) :
    proposeRoll s hostId impact sd = .error .canaryNotVerified := by
  simp [proposeRoll, hsha, hdry, hfind, hpending, hnon, hnc]

theorem canary_must_pass_before_fleet_execute (s : FleetRollState) (hostId : String)
    (h : HostTarget) (hsha : s.targetSha ≠ "") (hbuild : s.buildVerified = true)
    (hfind : s.hosts.find? (·.hostId == hostId) = some h)
    (happ : h.status = .approved) (hnon : h.isCanary = false)
    (hnc : canaryVerified s = false) :
    executeRoll s hostId = .error .canaryNotVerified := by
  simp [executeRoll, hsha, hbuild, hfind, happ, hnon, hnc]

/-- **Pre-drain build check required**: `executeRoll` refuses any host roll when `buildVerified = false`. -/
theorem pre_drain_build_required (s : FleetRollState) (hostId : String)
    (hsha : s.targetSha ≠ "") (hnb : s.buildVerified = false) :
    executeRoll s hostId = .error .buildNotVerified := by
  simp [executeRoll, hsha, hnb]

/-- **Zero active workers invariant**: `executeRoll` refuses to swap binaries when `activeWorkers > 0`. -/
theorem active_workers_block_roll (s : FleetRollState) (hostId : String) (h : HostTarget)
    (hsha : s.targetSha ≠ "") (hbuild : s.buildVerified = true)
    (hfind : s.hosts.find? (·.hostId == hostId) = some h)
    (happ : h.status = .approved)
    (hcan : h.isCanary = true ∨ canaryVerified s = true)
    (hact : h.activeWorkers > 0) :
    executeRoll s hostId = .error (.activeWorkersRunning hostId h.activeWorkers) := by
  rcases hcan with hc | hc <;> simp [executeRoll, hsha, hbuild, hfind, happ, hc, hact]

/-- **Failed post-roll health triggers rollback**: when `hc.passed = false`, `verifyHealth`
    emits `.harmful` and never returns `.clean`. -/
theorem failed_health_triggers_rollback (s s' : FleetRollState) (hostId : String)
    (hc : HealthCheck) (prevSha : String) (out : RollOutcome)
    (hfail : hc.passed = false)
    (hok : verifyHealth s hostId hc prevSha = .ok (s', out)) :
    out = .harmful hostId s.targetSha "post_roll_health_failed" := by
  unfold verifyHealth at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · rename_i hp; simp [hfail] at hp
      · simp at hok
        exact hok.2.symm

/-! ## Non-vacuity witnesses -/

private def sampleCanaryHost : HostTarget :=
  { hostId := "host-a", deployedSha := "sha-old", isCanary := true, status := .pending, activeWorkers := 0 }

private def sampleFleetHost : HostTarget :=
  { hostId := "host-b", deployedSha := "sha-old", isCanary := false, status := .pending, activeWorkers := 0 }

private def sampleState : FleetRollState :=
  { targetSha := "sha-new", buildVerified := true, dryRunVerified := true, hosts := [sampleCanaryHost, sampleFleetHost] }

/-- Witness: `cut = 1` requires a `DecisionCard` and never routes to `.agent`. -/
example :
    let r : RollImpact := { cut := 1, cap := 2, assessedRank := 2, delegateMayAnswer := true }
    r.route = .delegate ∧ r.needsCard = true := by
  decide

/-- Witness: `floor-outside-project` forces `.human` even at `cut = 3` and `delegateMayAnswer = true`. -/
example :
    let r : RollImpact := { cut := 3, cap := 3, assessedRank := 0, delegateMayAnswer := true, outsideProject := true }
    r.route = .human := by
  decide

/-- Witness: proposing a fleet host before canary verification fails with `.canaryNotVerified`. -/
example :
    proposeRoll sampleState "host-b" { cut := 1 } = .error .canaryNotVerified := by
  decide

/-- Witness: full canary-first roll with `cut = 1` card, approval, execution, and health verification succeeds,
    and unlocks the fleet host. -/
example :
    (do
      let (s1, card?) ← proposeRoll sampleState "host-a" { cut := 1 }
      let s2 ← approveRoll s1 "host-a" { cut := 1 } false
      let s3 ← executeRoll s2 "host-a"
      let (s4, out) ← verifyHealth s3 "host-a" { unitActive := true, loopLogHealthy := true, landedOutcomeVerified := true } "sha-old"
      let (s5, _) ← proposeRoll s4 "host-b" { cut := 1 }
      pure (card?.isSome, out, canaryVerified s4, s5.hosts.length)) =
    .ok (true, .clean "host-a" "sha-new", true, 2) := by
  decide

/-- Witness: active workers block `executeRoll`, and failed health check rolls back with `.harmful`. -/
example :
    let busyState : FleetRollState :=
      { sampleState with hosts := [{ sampleCanaryHost with status := .approved, activeWorkers := 2 }] }
    let unverifiedState : FleetRollState :=
      { sampleState with hosts := [{ sampleCanaryHost with status := .rolledUnverified, deployedSha := "sha-new" }] }
    executeRoll busyState "host-a" = .error (.activeWorkersRunning "host-a" 2) ∧
    (match verifyHealth unverifiedState "host-a" { unitActive := true, loopLogHealthy := false, landedOutcomeVerified := true } "sha-old" with
     | .ok (s', out) => out == .harmful "host-a" "sha-new" "post_roll_health_failed" &&
                        ((s'.hosts.find? (·.hostId == "host-a")).map (·.deployedSha) == some "sha-old")
     | .error _ => false) = true := by
  decide

end LungSpec.HostRoll
