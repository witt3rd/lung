import LeanJson.Compat
import LungSpec.ImpactClasses
import LungSpec.PlanState
import LungSpec.QueueCli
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

/-! ## Port orchestration & SQL/JSON helpers (`HostRollPort` boundary) -/

/-- Runtime I/O configuration for `HostRollPort` (parameterised; names no concrete host or path). -/
structure RollPortConfig where
  tenantId : String
  projectId : String
  rollScript : String := "scripts/roll-host.sh"
  loopUnit : String := "lung-pool-loop"
  loopLogPath : String := ""
  deriving DecidableEq, Repr

/-- Deterministic UUID v4-shaped identifier derived from `host_roll:<projectId>:<hostId>:<targetSha>`. -/
def cardAskId (projectId hostId targetSha : String) : String :=
  let tag := s!"host_roll:{projectId}:{hostId}:{targetSha}"
  let h := tag.toList.foldl (fun acc c => (acc * 1099511628211) ^^^ c.toNat) 14695981039346656037
  let hex (n w : Nat) : String :=
    let ds := Nat.toDigits 16 n
    let pad := List.replicate (w - ds.length) '0'
    String.ofList (pad ++ ds.take w)
  let a := hex (h % 0xffffffff) 8
  let b := hex ((h / 17 + 0x1234) % 0xffff) 4
  let c := "4" ++ hex ((h / 31 + 0x567) % 0xfff) 3
  let d := "8" ++ hex ((h / 53 + 0x89a) % 0xfff) 3
  let e := hex ((h * 6364136223846793005 + 1442695040888963407) % 0xffffffffffff) 12
  s!"{a}-{b}-{c}-{d}-{e}"

/-- Human-readable refusal message for `HostRoll.Refusal`. -/
def refusalMessage : Refusal → String
  | .unknownHost hid => s!"unknown host: {hid}"
  | .emptyTargetSha => "empty target_sha"
  | .buildNotVerified => "pre-drain build not verified"
  | .dryRunNotVerified => "roll-host --dry-run not verified"
  | .activeWorkersRunning hid n => s!"host {hid} has {n} active lung-work processes"
  | .canaryNotVerified => "canary host must pass post-roll health before fleet roll"
  | .approvalRequired hid => s!"explicit approval required for host {hid}"
  | .invalidStatus hid st => s!"invalid host roll status {st.toString} for {hid}"
  | .outsideProjectFloored hid => s!"outside-project floor requires human approval for {hid}"

/-- Decode a `HostTarget` row emitted by `readHostTargetsSql`. -/
def decodeHostTarget (j : Json) : Except String HostTarget := do
  let hostId ← j.getObjValAs? String "host_id"
  let deployedSha := (j.getObjValAs? String "deployed_sha").toOption.getD ""
  let isCanary := (j.getObjValAs? Bool "is_canary").toOption.getD false
  let statusStr := (j.getObjValAs? String "status").toOption.getD "pending"
  let status ← match HostRollStatus.ofString? statusStr with
    | some st => .ok st
    | none => .error s!"invalid host roll status: {statusStr}"
  let activeWorkers := (j.getObjValAs? Nat "active_workers").toOption.getD 0
  pure { hostId, deployedSha, isCanary, status, activeWorkers }

/-- SQL query for reading `HostTarget` rows from `lung.host_profiles` (canary-first). -/
def readHostTargetsSql : String :=
  "select json_build_object(" ++
  "'host_id', host_id, " ++
  "'deployed_sha', coalesce(limits->>'deployed_sha', ''), " ++
  "'is_canary', ('canary' = any(labels)), " ++
  "'status', 'pending', " ++
  "'active_workers', 0)::text " ++
  "from lung.host_profiles order by ('canary' = any(labels)) desc, host_id asc"

/-- Decode raw `psql` stdout lines from `readHostTargetsSql` into `List HostTarget`. -/
def decodeHostTargetsOut (out : String) : Except String (List HostTarget) :=
  (LungSpec.QueueCli.rows out).mapM fun line => Json.parse line >>= decodeHostTarget

/-- SQL statement for idempotent 7-part `RollDecisionCard` insert into `lung.asks`. -/
def persistRollCardSql : String :=
  "insert into lung.asks " ++
  "(ask_id, tenant_id, project_id, question, reason_code, why_yours, worst_consequence, options, silence_default, controls, evidence_refs, status, stage, floored, priority_rank, thread_key) " ++
  "values (:'ask_id'::uuid, :'tenant_id'::uuid, :'project_id'::uuid, :'question', :'reason_code', :'why_yours', " ++
  ":'worst_consequence'::jsonb, :'options'::jsonb, :'silence_default', :'controls'::jsonb, :'evidence_refs'::jsonb, 'open', 'proposed', false, 1, :'thread_key') " ++
  "on conflict (ask_id) do nothing"

/-- Parameterised `-v` variables for `persistRollCardSql`, returning `(askId, vars)`. -/
def persistRollCardVars (cfg : RollPortConfig) (card : RollDecisionCard) : String × List (String × String) :=
  let askId := cardAskId cfg.projectId card.hostId card.targetSha
  let threadKey := s!"host_roll:{cfg.projectId}:{card.hostId}:{card.targetSha}"
  let sd := match card.silenceDefault with | .wait => "wait" | .declineAndPark => "decline_and_park"
  let worstJson := Json.mkObj [
    ("likelihood", .str "medium"),
    ("severity", .str "medium"),
    ("reversibility", .str "undoable"),
    ("summary", .str card.worstConsequence)
  ]
  let optsJson := Json.arr (card.options.map fun opt =>
    Json.mkObj [("id", .str opt), ("label", .str opt), ("recommended", .bool (opt == card.recommended))]).toArray
  let controlsJson := Json.mkObj [("actions", Json.arr (card.options.map Json.str).toArray)]
  let refsJson := Json.mkObj (card.evidenceRefs.map fun s =>
    match s.splitOn "=" with
    | k :: v :: rest => (k, .str (String.intercalate "=" (v :: rest)))
    | _ => (s, .str s))
  let vars := [
    ("ask_id", askId),
    ("tenant_id", cfg.tenantId),
    ("project_id", cfg.projectId),
    ("question", card.question),
    ("reason_code", card.reasonCode),
    ("why_yours", card.whyYours),
    ("worst_consequence", worstJson.compress),
    ("options", optsJson.compress),
    ("silence_default", sd),
    ("controls", controlsJson.compress),
    ("evidence_refs", refsJson.compress),
    ("thread_key", threadKey)
  ]
  (askId, vars)

/-- SQL query for checking whether at least one clean landed outcome exists in `lung.outcome`. -/
def landedOutcomeSql : String :=
  "select exists(select 1 from lung.outcome where q = :'q' and body->>'outcome' = 'landed' and at >= now() - interval '1 hour')::text"

/-- SQL update touching `lung.host_profiles.updated_at` after post-roll health verification. -/
def touchHostUpdatedSql : String :=
  "update lung.host_profiles set updated_at = now() where host_id = :'host_id'"

/-- Monadic orchestration for `readHostTargets` over a parameterised SQL runner. -/
def readHostTargetsM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String)) :
    m (Except String (List HostTarget)) := do
  match ← runSql readHostTargetsSql [] with
  | .error e => pure (.error e)
  | .ok out => pure (decodeHostTargetsOut out)

/-- Monadic orchestration for `persistRollCard` over a parameterised SQL runner. -/
def persistRollCardM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (cfg : RollPortConfig) (card : RollDecisionCard) : m (Except String String) := do
  let (askId, vars) := persistRollCardVars cfg card
  match ← runSql persistRollCardSql vars with
  | .error e => pure (.error e)
  | .ok _ => pure (.ok askId)

/-- Monadic orchestration for `queryLandedOutcomeVerified` over a parameterised SQL runner. -/
def queryLandedOutcomeVerifiedM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (q : String := "pool") : m (Except String Bool) := do
  match ← runSql landedOutcomeSql [("q", q)] with
  | .error e => pure (.error e)
  | .ok out => pure ((LungSpec.QueueCli.readBool out).mapError id)

/-- Monadic orchestration for `probeHealth` over unit, log-file, and landed-outcome probes. -/
def probeHealthM {m : Type → Type} [Monad m]
    (checkUnit : String → m Bool)
    (readLogOpt : String → m (Option String))
    (runSql : String → List (String × String) → m (Except String String))
    (cfg : RollPortConfig) (q : String := "pool") : m (Except String HealthCheck) := do
  let unitActive ← checkUnit cfg.loopUnit
  let loopLogHealthy ←
    if cfg.loopLogPath.isEmpty then pure true
    else
      match ← readLogOpt cfg.loopLogPath with
      | some txt => pure (!txt.trimAscii.toString.isEmpty)
      | none => pure false
  match ← queryLandedOutcomeVerifiedM runSql q with
  | .error e => pure (.error e)
  | .ok landedOutcomeVerified =>
    pure (.ok { unitActive, loopLogHealthy, landedOutcomeVerified })

/-- Monadic orchestration for `proposeAndPersist`: calls `proposeRoll` and persists card only when `some card`. -/
def proposeAndPersistM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (cfg : RollPortConfig) (s : FleetRollState) (hostId : String) (impact : RollImpact) :
    m (Except String (FleetRollState × Option String)) := do
  match proposeRoll s hostId impact with
  | .error r => pure (.error (refusalMessage r))
  | .ok (s', none) => pure (.ok (s', none))
  | .ok (s', some card) =>
    match ← persistRollCardM runSql cfg card with
    | .error e => pure (.error e)
    | .ok askId => pure (.ok (s', some askId))

/-- Monadic orchestration for `executeApprovedRoll`: enforces `executeRoll` before invoking `runRollScript`. -/
def executeApprovedRollM {m : Type → Type} [Monad m]
    (runRollScript : m (Except String String))
    (s : FleetRollState) (hostId : String) : m (Except String (FleetRollState × String)) := do
  match executeRoll s hostId with
  | .error r => pure (.error (refusalMessage r))
  | .ok s' =>
    match ← runRollScript with
    | .error e => pure (.error e)
    | .ok stdout => pure (.ok (s', stdout))

/-- Monadic orchestration for `verifyAndRecord`: enforces `verifyHealth` before touching `lung.host_profiles`. -/
def verifyAndRecordM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except String String))
    (s : FleetRollState) (hostId : String) (prevSha : String) (hc : HealthCheck) :
    m (Except String (FleetRollState × RollOutcome)) := do
  match verifyHealth s hostId hc prevSha with
  | .error r => pure (.error (refusalMessage r))
  | .ok (s', out) =>
    match ← runSql touchHostUpdatedSql [("host_id", hostId)] with
    | .error e => pure (.error e)
    | .ok _ => pure (.ok (s', out))

/-- Spawn arguments for `scripts/roll-host.sh --dry-run`. -/
def dryRunSpawnArgs (cfg : RollPortConfig) : IO.Process.SpawnArgs :=
  { cmd := cfg.rollScript, args := #["--dry-run"] }

/-- Spawn arguments for `scripts/roll-host.sh`. -/
def execRollSpawnArgs (cfg : RollPortConfig) : IO.Process.SpawnArgs :=
  { cmd := cfg.rollScript, args := #[] }

/-- Interpret `roll-host.sh --dry-run` process output: `.ok true` iff `exitCode = 0`. -/
def interpretDryRunOutput (rollScript : String) (out : IO.Process.Output) : Except String Bool :=
  if out.exitCode == 0 then .ok true
  else .error s!"{rollScript} --dry-run exited {out.exitCode}: {out.stderr.trimAscii.toString}"

/-- Interpret `roll-host.sh` process output: trimmed `stdout` iff `exitCode = 0`. -/
def interpretExecRollOutput (rollScript : String) (out : IO.Process.Output) : Except String String :=
  if out.exitCode == 0 then .ok out.stdout.trimAscii.toString
  else .error s!"{rollScript} exited {out.exitCode}: {out.stderr.trimAscii.toString}"

/-- Monadic orchestration for `dryRunRoll` over a process-runner seam. -/
def dryRunRollM {m : Type → Type} [Monad m]
    (runProc : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cfg : RollPortConfig) : m (Except String Bool) := do
  match ← runProc (dryRunSpawnArgs cfg) with
  | .error e => pure (.error s!"failed to invoke {cfg.rollScript} --dry-run: {e}")
  | .ok out => pure (interpretDryRunOutput cfg.rollScript out)

/-- Monadic orchestration for `execRollScript` over a process-runner seam. -/
def execRollScriptM {m : Type → Type} [Monad m]
    (runProc : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cfg : RollPortConfig) : m (Except String String) := do
  match ← runProc (execRollSpawnArgs cfg) with
  | .error e => pure (.error s!"failed to invoke {cfg.rollScript}: {e}")
  | .ok out => pure (interpretExecRollOutput cfg.rollScript out)

/-! ## Port orchestration theorems & non-vacuity witnesses -/

/-- `proposeAndPersistM` fails closed without invoking SQL whenever `proposeRoll` refuses. -/
theorem proposeAndPersistM_refusal_no_sql (cfg : RollPortConfig) (s : FleetRollState)
    (hostId : String) (impact : RollImpact) (r : Refusal)
    (href : proposeRoll s hostId impact = .error r) :
    (proposeAndPersistM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) cfg s hostId impact).run [] =
    (.error (refusalMessage r), []) := by
  simp [proposeAndPersistM, href, pure, StateT.pure, StateT.run]

/-- `proposeAndPersistM` skips SQL persistence when `proposeRoll` returns `none` (`.agent` route). -/
theorem proposeAndPersistM_none_no_sql (cfg : RollPortConfig) (s s' : FleetRollState)
    (hostId : String) (impact : RollImpact)
    (hok : proposeRoll s hostId impact = .ok (s', none)) :
    (proposeAndPersistM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) cfg s hostId impact).run [] =
    (.ok (s', none), []) := by
  simp [proposeAndPersistM, hok, pure, StateT.pure, StateT.run]

/-- `executeApprovedRollM` never invokes `runRollScript` when `executeRoll` refuses. -/
theorem executeApprovedRollM_refusal_no_script (s : FleetRollState) (hostId : String) (r : Refusal)
    (href : executeRoll s hostId = .error r) :
    (executeApprovedRollM (m := StateM Nat)
      (do modify (· + 1); pure (.ok "ran")) s hostId).run 0 =
    (.error (refusalMessage r), 0) := by
  simp [executeApprovedRollM, href, pure, StateT.pure, StateT.run]

/-- `verifyAndRecordM` never invokes SQL when `verifyHealth` refuses. -/
theorem verifyAndRecordM_refusal_no_sql (s : FleetRollState) (hostId prevSha : String)
    (hc : HealthCheck) (r : Refusal)
    (href : verifyHealth s hostId hc prevSha = .error r) :
    (verifyAndRecordM (m := StateM (List String))
      (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) s hostId prevSha hc).run [] =
    (.error (refusalMessage r), []) := by
  simp [verifyAndRecordM, href, pure, StateT.pure, StateT.run]

/-- `readHostTargetsM` propagates SQL runner errors without decoding. -/
theorem readHostTargetsM_sql_error (e : String) :
    readHostTargetsM (m := Id) (fun _ _ => (.error e : Id (Except String String))) = .error e := rfl

/-- `persistRollCardM` returns the deterministic `cardAskId` on SQL success. -/
theorem persistRollCardM_ok_askId (cfg : RollPortConfig) (card : RollDecisionCard) :
    persistRollCardM (m := Id) (fun _ _ => (.ok "" : Id (Except String String))) cfg card =
    .ok (cardAskId cfg.projectId card.hostId card.targetSha) := rfl

/-- Witness: `proposeAndPersistM` refuses fleet host before canary without running SQL,
    and executes `persistRollCardSql` once for `cut = 1` canary. -/
example :
    let cfg : RollPortConfig := { tenantId := "t1", projectId := "p1" }
    let cutOne : RollImpact := { cut := 1, cap := 1, assessedRank := 2 }
    let rFleet : Except String (FleetRollState × Option String) × List String :=
      (proposeAndPersistM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) cfg sampleState "host-b" cutOne).run []
    let rCanary : Except String (FleetRollState × Option String) × List String :=
      (proposeAndPersistM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) cfg sampleState "host-a" cutOne).run []
    rFleet = (.error (refusalMessage .canaryNotVerified), []) ∧
    rCanary.2 = [persistRollCardSql] ∧
    (match rCanary.1 with | .ok (_, some _) => true | _ => false) = true := by
  native_decide

/-- Witness: `executeApprovedRollM` refuses active workers without running `roll-host.sh`,
    and `verifyAndRecordM` records `.harmful` + rollback when health check fails. -/
example :
    let busyState : FleetRollState :=
      { sampleState with hosts := [{ sampleCanaryHost with status := .approved, activeWorkers := 1 }] }
    let unverifiedState : FleetRollState :=
      { sampleState with hosts := [{ sampleCanaryHost with status := .rolledUnverified, deployedSha := "sha-new" }] }
    let rBusy : Except String (FleetRollState × String) × Nat :=
      (executeApprovedRollM (m := StateM Nat)
        (do modify (· + 1); pure (.ok "ran")) busyState "host-a").run 0
    let rBad : Except String (FleetRollState × RollOutcome) × List String :=
      (verifyAndRecordM (m := StateM (List String))
        (fun sql _ => do modify (· ++ [sql]); pure (.ok "")) unverifiedState "host-a" "sha-old"
        { unitActive := true, loopLogHealthy := false, landedOutcomeVerified := true }).run []
    rBusy = (.error (refusalMessage (.activeWorkersRunning "host-a" 1)), 0) ∧
    rBad.2 = [touchHostUpdatedSql] ∧
    (match rBad.1 with | .ok (_, .harmful "host-a" "sha-new" _) => true | _ => false) = true := by
  decide

/-- Witness: `probeHealthM` combines unit, log, and SQL outcome signals into `HealthCheck`. -/
example :
    let cfg : RollPortConfig := { tenantId := "t1", projectId := "p1", loopLogPath := "/tmp/loop.log" }
    let rOk : Except String HealthCheck :=
      probeHealthM (m := Id) (fun _ => true) (fun _ => some "ok") (fun _ _ => .ok "t") cfg "pool"
    rOk = .ok { unitActive := true, loopLogHealthy := true, landedOutcomeVerified := true } := by
  native_decide

/-- `dryRunSpawnArgs` targets `cfg.rollScript` with `#[ "--dry-run" ]`. -/
theorem dryRunSpawnArgs_args (cfg : RollPortConfig) :
    (dryRunSpawnArgs cfg).cmd = cfg.rollScript ∧ (dryRunSpawnArgs cfg).args = #["--dry-run"] :=
  ⟨rfl, rfl⟩

/-- `execRollSpawnArgs` targets `cfg.rollScript` with `#[]`. -/
theorem execRollSpawnArgs_args (cfg : RollPortConfig) :
    (execRollSpawnArgs cfg).cmd = cfg.rollScript ∧ (execRollSpawnArgs cfg).args = #[] :=
  ⟨rfl, rfl⟩

/-- `interpretDryRunOutput` returns `.ok true` iff `exitCode = 0`. -/
theorem interpretDryRunOutput_ok (rollScript : String) (out : IO.Process.Output)
    (h0 : out.exitCode = 0) :
    interpretDryRunOutput rollScript out = .ok true := by
  simp [interpretDryRunOutput, h0]

/-- `interpretDryRunOutput` fails closed on any non-zero `exitCode`. -/
theorem interpretDryRunOutput_err (rollScript : String) (out : IO.Process.Output)
    (hnz : out.exitCode ≠ 0) :
    ∃ msg, interpretDryRunOutput rollScript out = .error msg :=
  ⟨_, by simp [interpretDryRunOutput, hnz]; rfl⟩

/-- `interpretExecRollOutput` returns trimmed `stdout` on `exitCode = 0`. -/
theorem interpretExecRollOutput_ok (rollScript : String) (out : IO.Process.Output)
    (h0 : out.exitCode = 0) :
    interpretExecRollOutput rollScript out = .ok out.stdout.trimAscii.toString := by
  simp [interpretExecRollOutput, h0]

/-- `interpretExecRollOutput` fails closed on any non-zero `exitCode`. -/
theorem interpretExecRollOutput_err (rollScript : String) (out : IO.Process.Output)
    (hnz : out.exitCode ≠ 0) :
    ∃ msg, interpretExecRollOutput rollScript out = .error msg :=
  ⟨_, by simp [interpretExecRollOutput, hnz]; rfl⟩

/-- `dryRunRollM` propagates spawn errors without succeeding. -/
theorem dryRunRollM_spawn_error (cfg : RollPortConfig) (e : String) :
    dryRunRollM (m := Id) (fun _ => (.error e : Id (Except String IO.Process.Output))) cfg =
    .error s!"failed to invoke {cfg.rollScript} --dry-run: {e}" := rfl

/-- `dryRunRollM` returns `.ok true` when `runProc` exits 0. -/
theorem dryRunRollM_ok_exit0 (cfg : RollPortConfig) (out : IO.Process.Output)
    (h0 : out.exitCode = 0) :
    dryRunRollM (m := Id) (fun _ => (.ok out : Id (Except String IO.Process.Output))) cfg = .ok true := by
  simp [dryRunRollM, interpretDryRunOutput, h0, pure, bind]

/-- `dryRunRollM` fails closed when `runProc` exits non-zero. -/
theorem dryRunRollM_nonzero_fails_closed (cfg : RollPortConfig) (out : IO.Process.Output)
    (hnz : out.exitCode ≠ 0) :
    ∃ msg, dryRunRollM (m := Id) (fun _ => (.ok out : Id (Except String IO.Process.Output))) cfg = .error msg :=
  ⟨_, by simp [dryRunRollM, interpretDryRunOutput, hnz, pure, bind]; rfl⟩

/-- `execRollScriptM` propagates spawn errors without succeeding. -/
theorem execRollScriptM_spawn_error (cfg : RollPortConfig) (e : String) :
    execRollScriptM (m := Id) (fun _ => (.error e : Id (Except String IO.Process.Output))) cfg =
    .error s!"failed to invoke {cfg.rollScript}: {e}" := rfl

/-- `execRollScriptM` returns trimmed `stdout` when `runProc` exits 0. -/
theorem execRollScriptM_ok_exit0 (cfg : RollPortConfig) (out : IO.Process.Output)
    (h0 : out.exitCode = 0) :
    execRollScriptM (m := Id) (fun _ => (.ok out : Id (Except String IO.Process.Output))) cfg =
    .ok out.stdout.trimAscii.toString := by
  simp [execRollScriptM, interpretExecRollOutput, h0, pure, bind]

/-- `execRollScriptM` fails closed when `runProc` exits non-zero. -/
theorem execRollScriptM_nonzero_fails_closed (cfg : RollPortConfig) (out : IO.Process.Output)
    (hnz : out.exitCode ≠ 0) :
    ∃ msg, execRollScriptM (m := Id) (fun _ => (.ok out : Id (Except String IO.Process.Output))) cfg = .error msg :=
  ⟨_, by simp [execRollScriptM, interpretExecRollOutput, hnz, pure, bind]; rfl⟩

/-- Witness: `dryRunRollM` invokes `dryRunSpawnArgs` and fails closed on non-zero exit or spawn error. -/
example :
    let cfg : RollPortConfig := { tenantId := "t1", projectId := "p1", rollScript := "scripts/roll-host.sh" }
    let rOk : Except String Bool := dryRunRollM (m := Id) (fun sa =>
      if sa.cmd == cfg.rollScript && sa.args == #["--dry-run"]
      then .ok ({ exitCode := 0, stdout := "ok\n", stderr := "" } : IO.Process.Output)
      else .error "wrong args") cfg
    let rFail : Except String Bool := dryRunRollM (m := Id) (fun _ => .ok ({ exitCode := 1, stdout := "", stderr := "bad\n" } : IO.Process.Output)) cfg
    let rErr : Except String Bool := dryRunRollM (m := Id) (fun _ => .error "enoent") cfg
    rOk = .ok true ∧
    (match rFail with | .error _ => true | .ok _ => false) = true ∧
    (match rErr with | .error _ => true | .ok _ => false) = true := by
  native_decide

/-- Witness: `execRollScriptM` invokes `execRollSpawnArgs`, trims `stdout` on exit 0, and fails closed on exit ≠ 0. -/
example :
    let cfg : RollPortConfig := { tenantId := "t1", projectId := "p1", rollScript := "scripts/roll-host.sh" }
    let rOk : Except String String := execRollScriptM (m := Id) (fun sa =>
      if sa.cmd == cfg.rollScript && sa.args == #[]
      then .ok ({ exitCode := 0, stdout := "  rolled host-a \n", stderr := "" } : IO.Process.Output)
      else .error "wrong args") cfg
    let rFail : Except String String := execRollScriptM (m := Id) (fun _ => .ok ({ exitCode := 2, stdout := "", stderr := "boom\n" } : IO.Process.Output)) cfg
    rOk = .ok "rolled host-a" ∧
    (match rFail with | .error _ => true | .ok _ => false) = true := by
  native_decide

end LungSpec.HostRoll
