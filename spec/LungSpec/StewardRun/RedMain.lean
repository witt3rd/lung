import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.StewardWakes
import LungSpec.StewardShadow
import LungSpec.StewardAskPersist
import LungSpec.StewardRedMain
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes
import LungSpec.StewardRun.RedMainCodecs

/-! # LungSpec.StewardRun.RedMain: Duty 4 (`red_main_wake`) & Duty 9 (`kept_patch_wake`) execution and non-vacuity witnesses

Pure effectful handlers and non-vacuity witnesses extracted from `LungSpec.StewardRun` (I-27):
- Execution state: `RedMainStats`
- Effectful port interface: `RedMainPorts` (minimal capability slice of `StewardRun.Ports`, allowing
  `RedMain` to be wired without importing `StewardRun`)
- Sequential action runner: `performRedMainActions`
- Wake handlers: `runRedMainWake`, `runKeptPatchWake`
- Non-vacuity witnesses: `witness_redMainWake_live_unprotected`, `witness_redMainWake_protected_escalates`,
  `witness_redMainWake_duplicate_idempotent`, `witness_keptPatchWake_live_rescues`

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`StewardWakes`, `StewardShadow`,
`StewardAskPersist`, `StewardRedMain`, `StewardRun.Sql`, `StewardRun.RedMainCodecs`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.RedMain

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardShadow
open LungSpec.StewardRun (uuidFromTag)
open LungSpec.StewardRun.PlanWave (stewardProjectSlug)

/-- Minimal port capabilities required by Duty 4 (`red_main_wake`) and Duty 9 (`kept_patch_wake`). -/
structure RedMainPorts (m : Type → Type) where
  querySeenWakes      : String → m (Except QueueCli.Err (List String))
  queryAsks           : String → m (Except QueueCli.Err (List String))
  writeProposal       : ShadowProposal → m (Except String Unit)
  writeAsk            : StewardAskPersist.AskPersistRow → m (Except QueueCli.Err Unit)
  writeReport         : StewardReportRow → m (Except String Unit)
  sendPool            : String → String → String → Nat → m (Except QueueCli.Err (Option Nat))
  gitRevert           : String → String → m (Except String Unit)
  recordImpactOutcome : ImpactOutcomes.OutcomeFact → m (Except QueueCli.Err Unit)
  nowMs               : m Nat
  out                 : String → m Unit
  errLine             : String → m Unit
  decodeAskRow        : String → Option StewardAskPersist.ExistingAsk
  formatIso           : Nat → String

/-- Accumulated execution counts for Duty 4 (`triageRedMain`) & Duty 9 (`triageKeptPatch`). -/
structure RedMainStats where
  proposalsWritten  : Nat := 0
  outcomesRecorded  : Nat := 0
  reverts           : Nat := 0
  fixItemsQueued    : Nat := 0
  rescueItemsQueued : Nat := 0
  asksWritten       : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardRedMain.Action`s sequentially via `RedMainPorts m` (idempotent; shadow mode writes proposals only). -/
def performRedMainActions {m : Type → Type} [Monad m] (p : RedMainPorts m)
    (ctx : RedMainWakeContext) (nowIso : String) (mode : StewardWakes.Mode)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : RedMainStats) : List StewardRedMain.Action → m (Except (String × Nat) RedMainStats)
  | [] => pure (.ok st)
  | act :: rest => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{ctx.projectId}:{ctx.wakeId}:red-main:{idx}"
        projectId := ctx.projectId
        stewardIdentityId := ctx.stewardIdentityId
        wakeId := ctx.wakeId
        wakeKind := .outcomeWake
        actionKind := match act with
          | .submitFixItem .. | .submitRescueItem .. => .submit
          | .askOwner .. => .askOwner
          | .gitRevert .. | .emitOutcome .. => .alert
          | .noop => .quiet
        proposedAction := encodeRedMainAction act
        planFacts := factsJson
        queueFacts := Json.mkObj [("pool_queue", .str ctx.poolQueue)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () =>
        performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
          { st with proposalsWritten := st.proposalsWritten + 1 } rest
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      match act with
      | .noop =>
        performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
      | .emitOutcome fact =>
        match ← p.recordImpactOutcome fact with
        | .error e => pure (.error (e.message, e.exit))
        | .ok () =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with outcomesRecorded := st.outcomesRecorded + 1 } rest
      | .gitRevert sha =>
        let projSlug := stewardProjectSlug ctx.steward
        match ← p.gitRevert projSlug sha with
        | .error msg => pure (.error (s!"lung-steward: gitRevert {sha}: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with reverts := st.reverts + 1 } rest
      | .submitFixItem sha paths =>
        let taskId := s!"fix-{sha}"
        let body := encodeFixItemPoolBody ctx sha paths
        match ← p.sendPool ctx.poolQueue taskId body.compress 0 with
        | .error e => pure (.error (e.message, e.exit))
        | .ok _ =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with fixItemsQueued := st.fixItemsQueued + 1 } rest
      | .submitRescueItem itemId patchDir paths =>
        let taskId := s!"rescue-{itemId}"
        let body := encodeRescueItemPoolBody ctx itemId patchDir paths
        match ← p.sendPool ctx.poolQueue taskId body.compress 0 with
        | .error e => pure (.error (e.message, e.exit))
        | .ok _ =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with rescueItemsQueued := st.rescueItemsQueued + 1 } rest
      | .askOwner reason ref paths =>
        let row := redMainAskToRow ctx reason ref paths
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performRedMainActions p ctx nowIso mode existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest

/-- Handle a Duty 4 `red_main_wake` message via `StewardRedMain.triageRedMain`. -/
def runRedMainWake {m : Type → Type} [Monad m] (p : RedMainPorts m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let (ctx, ev) ← match decodeRedMainWake j with
    | .ok res => pure res
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let seenWakes ← match ← p.querySeenWakes ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains ctx.wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str redMainWakeKind),
      ("wake_id", .str ctx.wakeId),
      ("event_id", .str ev.eventId),
      ("offending_sha", .str ev.offendingSha),
      ("duplicate", toJson true),
      ("actions", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("outcomes_recorded", toJson 0),
      ("reverts", toJson 0),
      ("fix_items_queued", toJson 0),
      ("asks_written", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let askLines ← match ← p.queryAsks ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := askLines.filterMap p.decodeAskRow
  let nowSec := (← p.nowMs) / 1000
  let nowIso := p.formatIso nowSec
  let actions := StewardRedMain.triageRedMain ctx.policy ev
  let factsJson := Json.mkObj [
    ("kind", .str redMainWakeKind),
    ("event_id", .str ev.eventId),
    ("offending_sha", .str ev.offendingSha),
    ("touched_paths", Json.arr (ev.touchedPaths.map Json.str).toArray)
  ]
  let st ← match ← performRedMainActions p ctx nowIso mode existingAsks factsJson 0 {} actions with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str redMainWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("project_id", .str ctx.projectId),
    ("event_id", .str ev.eventId),
    ("offending_sha", .str ev.offendingSha),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{ctx.projectId}:{ctx.wakeId}"
      projectId := ctx.projectId
      stewardIdentityId := ctx.stewardIdentityId
      recipient := ctx.recipient
      reportBody := reportBody
      summaryText := s!"red_main {ev.offendingSha}: {actions.length} action(s)"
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
    ("kind", .str redMainWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("event_id", .str ev.eventId),
    ("offending_sha", .str ev.offendingSha),
    ("duplicate", toJson false),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("outcomes_recorded", toJson st.outcomesRecorded),
    ("reverts", toJson st.reverts),
    ("fix_items_queued", toJson st.fixItemsQueued),
    ("asks_written", toJson st.asksWritten)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-- Handle a Duty 9 `kept_patch_wake` message via `StewardRedMain.triageKeptPatch`. -/
def runKeptPatchWake {m : Type → Type} [Monad m] (p : RedMainPorts m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let (ctx, kp) ← match decodeKeptPatchWake j with
    | .ok res => pure res
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let seenWakes ← match ← p.querySeenWakes ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains ctx.wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str keptPatchWakeKind),
      ("wake_id", .str ctx.wakeId),
      ("item_id", .str kp.itemId),
      ("duplicate", toJson true),
      ("actions", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("rescue_items_queued", toJson 0),
      ("asks_written", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let askLines ← match ← p.queryAsks ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := askLines.filterMap p.decodeAskRow
  let nowSec := (← p.nowMs) / 1000
  let nowIso := p.formatIso nowSec
  let actions := StewardRedMain.triageKeptPatch ctx.policy kp
  let factsJson := Json.mkObj [
    ("kind", .str keptPatchWakeKind),
    ("item_id", .str kp.itemId),
    ("patch_dir", .str kp.patchDir),
    ("touched_paths", Json.arr (kp.touchedPaths.map Json.str).toArray)
  ]
  let st ← match ← performRedMainActions p ctx nowIso mode existingAsks factsJson 0 {} actions with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str keptPatchWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("project_id", .str ctx.projectId),
    ("item_id", .str kp.itemId),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{ctx.projectId}:{ctx.wakeId}"
      projectId := ctx.projectId
      stewardIdentityId := ctx.stewardIdentityId
      recipient := ctx.recipient
      reportBody := reportBody
      summaryText := s!"kept_patch {kp.itemId}: {actions.length} action(s)"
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
    ("kind", .str keptPatchWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("item_id", .str kp.itemId),
    ("duplicate", toJson false),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("rescue_items_queued", toJson st.rescueItemsQueued),
    ("asks_written", toJson st.asksWritten)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-! ## Non-vacuity witnesses -/

/-- Trace events recorded by `traceRedMainPorts` for Duty 4/9 non-vacuity witnesses. -/
inductive RedMainSeen where
  | querySeenWakes
  | queryAsks
  | writeProposal (kind : ActionKind)
  | writeAsk (threadKey reasonCode : String)
  | writeReport (recipient : String)
  | sendPool (q id : String)
  | gitRevert (proj sha : String)
  | recordImpactOutcome (outcomeId decisionId kind : String)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

/-- Pure `StateM` port implementation for Duty 4/9 non-vacuity witnesses. -/
def traceRedMainPorts (seenRes : Except QueueCli.Err (List String) := .ok [])
    (asksRes : Except QueueCli.Err (List String) := .ok []) : RedMainPorts (StateM (List RedMainSeen)) where
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  queryAsks _ := do modify (· ++ [.queryAsks]); pure asksRes
  writeProposal prop := do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ())
  writeAsk a := do modify (· ++ [.writeAsk a.threadKey a.reasonCode]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  sendPool q id _ _ := do modify (· ++ [.sendPool q id]); pure (.ok (some 1))
  gitRevert proj sha := do modify (· ++ [.gitRevert proj sha]); pure (.ok ())
  recordImpactOutcome f := do modify (· ++ [.recordImpactOutcome f.outcomeId f.decisionId f.kind.toName]); pure (.ok ())
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])
  decodeAskRow _ := none
  formatIso secs := toString secs

/- Non-vacuity witness: `runRedMainWake` in `.live` mode records `red_main` outcome, reverts unprotected
   commit, queues fix item, and writes report; protected paths escalate via `writeAsk` without reverting;
   replay with matching `wake_id` deduplicates cleanly; `runKeptPatchWake` queues rescue item. -/
#guard
  let redJ := Json.mkObj [
    ("kind", .str "red_main_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("event_id", .str "ev-1"),
    ("source", .str "tier1_main"),
    ("offending_sha", .str "deadbeef"),
    ("acting_agent", .str "worker-1"),
    ("recorder_id", .str "ci-runner"),
    ("decision_id", .str "00000000-0000-4000-8000-000000000011"),
    ("touched_paths", Json.arr #[.str "spec/A.lean"]),
    ("protected_paths", Json.arr #[.str ".land/", .str "scripts/tier1.sh"])
  ]
  let protJ := Json.mkObj [
    ("kind", .str "red_main_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("event_id", .str "ev-2"),
    ("source", .str "release_candidate"),
    ("offending_sha", .str "badc0de"),
    ("acting_agent", .str "worker-1"),
    ("recorder_id", .str "ci-runner"),
    ("decision_id", .str "00000000-0000-4000-8000-000000000012"),
    ("touched_paths", Json.arr #[.str ".land/land.conf"]),
    ("protected_paths", Json.arr #[.str ".land/", .str "scripts/tier1.sh"])
  ]
  let keptJ := Json.mkObj [
    ("kind", .str "kept_patch_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "it-1"),
    ("patch_dir", .str "kept/it-1/"),
    ("touched_paths", Json.arr #[.str "spec/B.lean"]),
    ("non_empty", toJson true),
    ("refusal_kind", .str "unable_to_review"),
    ("protected_paths", Json.arr #[.str ".land/"])
  ]
  let rRed := (runRedMainWake traceRedMainPorts redJ .live).run []
  let rProt := (runRedMainWake traceRedMainPorts protJ .live).run []
  let rDup := (runRedMainWake (traceRedMainPorts (seenRes := .ok ["red-main:ev-1"])) redJ .live).run []
  let rKept := (runKeptPatchWake traceRedMainPorts keptJ .live).run []
  let rShadow := (runRedMainWake traceRedMainPorts redJ .shadow).run []
  rRed.1 == QueueCli.exitOk &&
  rRed.2.contains (RedMainSeen.recordImpactOutcome "ev-1" "00000000-0000-4000-8000-000000000011" "red_main") &&
  rRed.2.contains (RedMainSeen.gitRevert "lung" "deadbeef") &&
  rRed.2.contains (RedMainSeen.sendPool "pool" "fix-deadbeef") &&
  rRed.2.contains (RedMainSeen.writeReport "owner") &&
  rProt.1 == QueueCli.exitOk &&
  !(rProt.2.any fun s => match s with | .gitRevert _ _ => true | _ => false) &&
  rProt.2.contains (RedMainSeen.writeAsk "steward:00000000-0000-7000-8000-000000000001:red_main:protected_path:badc0de" "protected_path") &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .gitRevert _ _ => true | _ => false) &&
  rKept.1 == QueueCli.exitOk &&
  rKept.2.contains (RedMainSeen.sendPool "pool" "rescue-it-1") &&
  rShadow.1 == QueueCli.exitOk &&
  !(rShadow.2.any fun s => match s with | .gitRevert _ _ => true | _ => false) &&
  rShadow.2.contains (RedMainSeen.writeProposal .alert)

end LungSpec.StewardRun.RedMain
