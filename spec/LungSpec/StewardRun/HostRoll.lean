import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.HostRoll
import LungSpec.StewardWakes
import LungSpec.StewardShadow
import LungSpec.StewardAskPersist
import LungSpec.StewardHostRollWake
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.HostRoll: Duty 5 (`binary_landed_wake` / `host_roll_approved_wake`) execution and non-vacuity witnesses

Pure codecs, effectful handlers, theorems, and non-vacuity witnesses extracted from `LungSpec.StewardRun` (I-27):
- Minimal port slice: `HostRollPorts` (allows `HostRoll` to be wired without importing `StewardRun`)
- Codecs: `hostRollRefusalMsg`, `encodeHostRollAction`
- Execution state & runner: `HostRollStats`, `performHostRollActions`
- Wake handler: `runHostRollWake`
- Theorem & non-vacuity witnesses: `runHostRollWake_duplicate_no_side_effects`, `HostRollSeen`,
  `traceHostRollPorts`, and `#guard` witness covering `binary_landed_wake` (canary-first, dry-run,
  7-part `lung.asks` card, duplicate replay, fleet-before-canary refusal) and `host_roll_approved_wake`
  (approved canary execution, `outsideProjectFloored` refusal).

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`HostRoll`, `StewardWakes`,
`StewardShadow`, `StewardAskPersist`, `StewardHostRollWake`, `StewardRun.Sql`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.HostRoll

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardShadow
open LungSpec.StewardRun (uuidFromTag)
open LungSpec.StewardRun.PlanWave (stewardProjectSlug)

/-- Minimal port capabilities required by Duty 5 (`binary_landed_wake` and `host_roll_approved_wake`). -/
structure HostRollPorts (m : Type → Type) where
  querySeenWakes  : String → m (Except QueueCli.Err (List String))
  queryAsks       : String → m (Except QueueCli.Err (List String))
  writeProposal   : ShadowProposal → m (Except String Unit)
  writeAsk        : StewardAskPersist.AskPersistRow → m (Except QueueCli.Err Unit)
  writeReport     : StewardReportRow → m (Except String Unit)
  readHostTargets : m (Except String (List LungSpec.HostRoll.HostTarget))
  dryRunHostRoll  : String → String → m (Except String Bool)
  execHostRoll    : String → String → String → String → m (Except String String)
  nowMs           : m Nat
  out             : String → m Unit
  errLine         : String → m Unit
  decodeAskRow    : String → Option StewardAskPersist.ExistingAsk
  formatIso       : Nat → String

/-- Human-readable refusal message for `LungSpec.HostRoll.Refusal`. -/
def hostRollRefusalMsg : LungSpec.HostRoll.Refusal → String
  | .unknownHost hid => s!"unknown host: {hid}"
  | .emptyTargetSha => "empty target_sha"
  | .buildNotVerified => "pre-drain build not verified"
  | .dryRunNotVerified => "roll-host --dry-run not verified"
  | .activeWorkersRunning hid n => s!"host {hid} has {n} active lung-work processes"
  | .canaryNotVerified => "canary host must pass post-roll health before fleet roll"
  | .approvalRequired hid => s!"explicit approval required for host {hid}"
  | .invalidStatus hid st => s!"invalid host roll status {st.toString} for {hid}"
  | .outsideProjectFloored hid => s!"outside-project floor requires human approval for {hid}"

/-- Encode a `StewardHostRollWake.Action` as JSON (used for shadow proposals, reports, and stdout). -/
def encodeHostRollAction : StewardHostRollWake.Action → Json
  | .persistRollCard card row =>
    Json.mkObj [
      ("action", .str "persist_roll_card"),
      ("host_id", .str card.hostId),
      ("target_sha", .str card.targetSha),
      ("is_canary", toJson card.isCanary),
      ("ask_id", .str row.askId),
      ("thread_key", .str row.threadKey)
    ]
  | .executeHostRoll hostId targetSha =>
    Json.mkObj [
      ("action", .str "execute_host_roll"),
      ("host_id", .str hostId),
      ("target_sha", .str targetSha)
    ]
  | .recordRefusal hostId refusal =>
    Json.mkObj [
      ("action", .str "refusal"),
      ("host_id", .str hostId),
      ("reason", .str (hostRollRefusalMsg refusal))
    ]
  | .noop => Json.mkObj [("action", .str "noop")]

/-- Accumulated execution counts for Duty 5 (`StewardHostRollWake`). -/
structure HostRollStats where
  proposalsWritten : Nat := 0
  asksWritten      : Nat := 0
  rollsExecuted    : Nat := 0
  refusals         : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardHostRollWake.Action`s sequentially via `HostRollPorts m` (idempotent; shadow mode writes proposals only). -/
def performHostRollActions {m : Type → Type} [Monad m] (p : HostRollPorts m)
    (ctx : StewardHostRollWake.HostRollWakeContext) (nowIso : String) (mode : StewardWakes.Mode)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : HostRollStats) : List StewardHostRollWake.Action → m (Except (String × Nat) HostRollStats)
  | [] => pure (.ok st)
  | act :: rest => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{ctx.projectId}:{ctx.wakeId}:host-roll:{idx}"
        projectId := ctx.projectId
        stewardIdentityId := ctx.stewardIdentityId
        wakeId := ctx.wakeId
        wakeKind := .outcomeWake
        actionKind := match act with
          | .persistRollCard .. => .askOwner
          | .executeHostRoll .. | .recordRefusal .. => .alert
          | .noop => .quiet
        proposedAction := encodeHostRollAction act
        planFacts := factsJson
        queueFacts := Json.mkObj [("host_roll", .bool true)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () =>
        performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1)
          { st with proposalsWritten := st.proposalsWritten + 1 } rest
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      match act with
      | .noop =>
        performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
      | .persistRollCard _ row =>
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performHostRollActions p ctx nowIso mode existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest
      | .executeHostRoll hostId targetSha =>
        let projSlug := stewardProjectSlug ctx.steward
        match ← p.execHostRoll projSlug hostId targetSha ctx.wakeId with
        | .error msg => pure (.error (s!"lung-steward: execHostRoll {hostId}: {msg}", QueueCli.exitRefused))
        | .ok _ =>
          performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with rollsExecuted := st.rollsExecuted + 1 } rest
      | .recordRefusal _ _ =>
        performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1)
          { st with refusals := st.refusals + 1 } rest

/-- Handle a Duty 5 `binary_landed_wake` or `host_roll_approved_wake` via `StewardHostRollWake.planHostRollWake`. -/
def runHostRollWake {m : Type → Type} [Monad m] (p : HostRollPorts m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let wake ← match StewardHostRollWake.decodeHostRollWake j with
    | .ok w => pure w
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let (ctx, wakeKindStr, targetSha, hosts0, dryRunOpt) := match wake with
    | .binaryLanded w => (w.ctx, StewardHostRollWake.binaryLandedWakeKind, w.targetSha, w.hosts, w.dryRunVerified)
    | .approved w => (w.ctx, StewardHostRollWake.hostRollApprovedWakeKind, w.targetSha, w.hosts, w.dryRunVerified)
  let seenWakes ← match ← p.querySeenWakes ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains ctx.wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str wakeKindStr),
      ("wake_id", .str ctx.wakeId),
      ("target_sha", .str targetSha),
      ("duplicate", toJson true),
      ("actions", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("asks_written", toJson 0),
      ("rolls_executed", toJson 0),
      ("refusals", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let hosts ← if hosts0.isEmpty then
      match ← p.readHostTargets with
      | .ok hs => pure hs
      | .error msg => do p.errLine s!"lung-steward: readHostTargets: {msg}"; return QueueCli.exitRefused
    else pure hosts0
  let dryRunVerified ← match wake with
    | .binaryLanded _ =>
      if dryRunOpt then pure true
      else
        match ← p.dryRunHostRoll (stewardProjectSlug ctx.steward) targetSha with
        | .ok b => pure b
        | .error msg => do p.errLine s!"lung-steward: dryRunHostRoll: {msg}"; return QueueCli.exitRefused
    | .approved _ => pure dryRunOpt
  let wake' := match wake with
    | .binaryLanded w => StewardHostRollWake.HostRollWake.binaryLanded { w with hosts := hosts, dryRunVerified := dryRunVerified }
    | .approved w => StewardHostRollWake.HostRollWake.approved { w with hosts := hosts, dryRunVerified := dryRunVerified }
  let askLines ← match ← p.queryAsks ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := askLines.filterMap p.decodeAskRow
  let nowSec := (← p.nowMs) / 1000
  let nowIso := p.formatIso nowSec
  let plan := StewardHostRollWake.planHostRollWake wake' existingAsks
  let factsJson := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("target_sha", .str targetSha),
    ("dry_run_verified", toJson dryRunVerified),
    ("host_count", toJson hosts.length)
  ]
  let st ← match ← performHostRollActions p ctx nowIso mode existingAsks factsJson 0 {} plan.actions with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("wake_id", .str ctx.wakeId),
    ("project_id", .str ctx.projectId),
    ("target_sha", .str targetSha),
    ("actions", Json.arr (plan.actions.map encodeHostRollAction).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{ctx.projectId}:{ctx.wakeId}"
      projectId := ctx.projectId
      stewardIdentityId := ctx.stewardIdentityId
      recipient := stewardProjectSlug ctx.steward
      reportBody := reportBody
      summaryText := s!"host_roll {targetSha}: {plan.actions.length} action(s)"
      narrativeMd := ""
      cursorOutcomeAtUs := 0
      cursorOutcomeMsgId := 0
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str wakeKindStr),
    ("wake_id", .str ctx.wakeId),
    ("target_sha", .str targetSha),
    ("duplicate", toJson false),
    ("actions", Json.arr (plan.actions.map encodeHostRollAction).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("asks_written", toJson st.asksWritten),
    ("rolls_executed", toJson st.rollsExecuted),
    ("refusals", toJson st.refusals)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-! ## Theorems & non-vacuity witnesses -/

/-- Trace events recorded by `traceHostRollPorts` for Duty 5 theorems and non-vacuity witnesses. -/
inductive HostRollSeen where
  | querySeenWakes
  | queryAsks
  | writeProposal (kind : ActionKind)
  | writeAsk (threadKey reasonCode : String)
  | writeReport (recipient : String)
  | readHostTargets
  | dryRunHostRoll (proj sha : String)
  | execHostRoll (proj hostId sha wakeId : String)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

/-- Pure `StateM` port implementation for Duty 5 theorems and non-vacuity witnesses. -/
def traceHostRollPorts
    (seenRes : Except QueueCli.Err (List String) := .ok [])
    (asksRes : Except QueueCli.Err (List String) := .ok [])
    (hostTargetsRes : Except String (List LungSpec.HostRoll.HostTarget) := .ok [])
    (dryRunHostRollRes : Except String Bool := .ok true)
    (execHostRollRes : Except String String := .ok "rolled") :
    HostRollPorts (StateM (List HostRollSeen)) where
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  queryAsks _ := do modify (· ++ [.queryAsks]); pure asksRes
  writeProposal prop := do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ())
  writeAsk a := do modify (· ++ [.writeAsk a.threadKey a.reasonCode]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  readHostTargets := do modify (· ++ [.readHostTargets]); pure hostTargetsRes
  dryRunHostRoll proj sha := do modify (· ++ [.dryRunHostRoll proj sha]); pure dryRunHostRollRes
  execHostRoll proj hostId sha wakeId := do modify (· ++ [.execHostRoll proj hostId sha wakeId]); pure execHostRollRes
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])
  decodeAskRow _ := none
  formatIso secs := toString secs

/-- `runHostRollWake` deduplicates on `ctx.wakeId ∈ seenWakes` without reading hosts,
    dry-running, persisting asks, or executing rolls. -/
theorem runHostRollWake_duplicate_no_side_effects (j : Json) (w : StewardHostRollWake.HostRollWake)
    (hdec : StewardHostRollWake.decodeHostRollWake j = .ok w)
    (mode : StewardWakes.Mode) :
    let ctx := match w with | .binaryLanded x => x.ctx | .approved x => x.ctx
    let seen := [ctx.wakeId]
    let res := (runHostRollWake (traceHostRollPorts (seenRes := .ok seen)) j mode).run []
    res.1 = QueueCli.exitOk ∧
    HostRollSeen.readHostTargets ∉ res.2 ∧
    (∀ a b, HostRollSeen.writeAsk a b ∉ res.2) ∧
    (∀ a b c d, HostRollSeen.execHostRoll a b c d ∉ res.2) := by
  cases w with
  | binaryLanded x =>
    simp [runHostRollWake, hdec, traceHostRollPorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  | approved x =>
    simp [runHostRollWake, hdec, traceHostRollPorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/- Non-vacuity witness: `runHostRollWake` handles `binary_landed_wake` (canary-first, dry-run via port,
   persists `cut = 1` 7-part `lung.asks` card, deduplicates on replay, refuses fleet-before-canary)
   and `host_roll_approved_wake` (executes approved canary via port, refuses `outsideProjectFloored`). -/
#guard
  let landedJ := Json.mkObj [
    ("kind", .str "binary_landed_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("build_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-fleet"), ("is_canary", .bool false), ("status", .str "pending")],
      Json.mkObj [("host_id", .str "h-canary"), ("is_canary", .bool true), ("status", .str "pending")]
    ])
  ]
  let fleetOnlyJ := Json.mkObj [
    ("kind", .str "binary_landed_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("build_verified", .bool true),
    ("dry_run_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-fleet"), ("is_canary", .bool false), ("status", .str "pending")]
    ])
  ]
  let approvedJ := Json.mkObj [
    ("kind", .str "host_roll_approved_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("host_id", .str "h-canary"),
    ("build_verified", .bool true),
    ("dry_run_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-canary"), ("is_canary", .bool true), ("status", .str "awaiting_approval")]
    ])
  ]
  let flooredJ := Json.mkObj [
    ("kind", .str "host_roll_approved_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("host_id", .str "h-canary"),
    ("outside_project", .bool true),
    ("answered_by_delegate", .bool true),
    ("build_verified", .bool true),
    ("dry_run_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-canary"), ("is_canary", .bool true), ("status", .str "awaiting_approval")]
    ])
  ]
  let rLanded := (runHostRollWake traceHostRollPorts landedJ .live).run []
  let rDup := (runHostRollWake (traceHostRollPorts (seenRes := .ok ["binary-landed:sha-new"])) landedJ .live).run []
  let rFleet := (runHostRollWake traceHostRollPorts fleetOnlyJ .live).run []
  let rApproved := (runHostRollWake traceHostRollPorts approvedJ .live).run []
  let rFloored := (runHostRollWake traceHostRollPorts flooredJ .live).run []
  rLanded.1 == QueueCli.exitOk &&
  rLanded.2.contains (HostRollSeen.dryRunHostRoll "lung" "sha-new") &&
  rLanded.2.contains (HostRollSeen.writeAsk "host_roll:00000000-0000-7000-8000-000000000001:h-canary:sha-new" "host_roll_cut_1_canary") &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .writeAsk _ _ => true | .dryRunHostRoll _ _ => true | _ => false) &&
  rFleet.1 == QueueCli.exitOk &&
  !(rFleet.2.any fun s => match s with | .writeAsk _ _ => true | .execHostRoll _ _ _ _ => true | _ => false) &&
  rApproved.1 == QueueCli.exitOk &&
  rApproved.2.contains (HostRollSeen.execHostRoll "lung" "h-canary" "sha-new" "host-roll-approved:h-canary:sha-new") &&
  rFloored.1 == QueueCli.exitOk &&
  !(rFloored.2.any fun s => match s with | .execHostRoll _ _ _ _ => true | _ => false)

end LungSpec.StewardRun.HostRoll
