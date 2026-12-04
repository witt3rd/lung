import Lung.BlockedDigestPort
import Lung.PoolQueue
import Lung.ShadowGatePort
import Lung.StewardShadow
import LungSpec.StewardRun
import Std.Time
/-! # Lung.Steward: `lung-steward` shadow-mode handler (self-governance slice 0, part 7)

A BOUNDARY over `LungSpec.StewardRun.run`:
* Reads wake JSON from `--wake-file PATH` or `--wake-json JSON` or stdin.
* Reads `goals`, `items` (with `item_deps` and `initiatives.status`), `asks`, `steward_cursors`, seen `wake_id`s,
  `lung.snapshot`, and `lung.outcomes` through parameterised `psql` (`-v` variables, never spliced).
* Writes proposed actions to `lung.steward_shadow_proposals`, reports to `lung.steward_reports` and the owner's inbox,
  and posts its own delayed successor `timerWake` to the steward's inbox.
* Never calls `lung.send` on `pool`.
* Decides nothing (`deciding = 0` under G2): every branch, parser, and constructor lives in `LungSpec.StewardRun`.
-/
namespace Lung.Steward
open Lung.PoolQueue Lung.StewardShadow LungSpec.StewardRun

private def queryRows (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err (List String)) := do
  pure ((← run c sql vars).map LungSpec.QueueCli.rows)

private def gitShowAt (repo rev relPath : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "git", args := #["-C", repo, "show", s!"{rev}:{relPath}"] }
  pure (if out.exitCode == 0 then some out.stdout else none)

private def readPlanFromRepo (repo relPath : String) : List String → IO (Option String)
  | [] => pure none
  | rev :: rest => do
    match ← gitShowAt repo rev relPath with
    | some txt => pure (some txt)
    | none => readPlanFromRepo repo relPath rest

private def readPlanFromRepos (relPath : String) (revs : List String) : List String → IO (Except String (Option String))
  | [] => pure (.ok none)
  | repo :: rest => do
    let ex ← System.FilePath.pathExists repo
    if !ex then readPlanFromRepos relPath revs rest
    else
      match ← readPlanFromRepo repo relPath revs with
      | some txt => pure (.ok (some txt))
      | none =>
        discard <| IO.Process.output { cmd := "git", args := #["-C", repo, "fetch", "origin", "main"] }
        match ← readPlanFromRepo repo relPath revs with
        | some txt => pure (.ok (some txt))
        | none => readPlanFromRepos relPath revs rest

private def readCommitMetaFromRepo (repo sha : String) : IO (Option CommitMeta) := do
  let sumOut ← IO.Process.output { cmd := "git", args := #["-C", repo, "show", "-s", "--format=%s", sha] }
  let filesOut ← IO.Process.output { cmd := "git", args := #["-C", repo, "diff-tree", "--root", "--no-commit-id", "--name-only", "-r", "-m", "--first-parent", sha] }
  pure (parseCommitMeta sumOut.exitCode sumOut.stdout filesOut.exitCode filesOut.stdout)

private def readCommitMetaFromRepos (sha : String) : List String → IO (Except String (Option CommitMeta))
  | [] => pure (.ok none)
  | repo :: rest => do
    let ex ← System.FilePath.pathExists repo
    if !ex then readCommitMetaFromRepos sha rest
    else
      match ← readCommitMetaFromRepo repo sha with
      | some cm => pure (.ok (some cm))
      | none =>
        discard <| IO.Process.output { cmd := "git", args := #["-C", repo, "fetch", "origin", "main"] }
        match ← readCommitMetaFromRepo repo sha with
        | some cm => pure (.ok (some cm))
        | none => readCommitMetaFromRepos sha rest

private def gitRevertInRepo (repo sha : String) : IO (Except String Unit) := do
  let out ← IO.Process.output { cmd := "git", args := #["-C", repo, "revert", "--no-edit", sha] }
  if out.exitCode == 0 then pure (.ok ())
  else
    discard <| IO.Process.output { cmd := "git", args := #["-C", repo, "revert", "--abort"] }
    pure (.error s!"git revert {sha} failed in {repo}: {out.stderr.trimAscii.toString}")

private def gitRevertInRepos (sha : String) : List String → IO (Except String Unit)
  | [] => pure (.error s!"no repository found to revert {sha}")
  | repo :: rest => do
    let ex ← System.FilePath.pathExists repo
    if !ex then gitRevertInRepos sha rest
    else gitRevertInRepo repo sha

private def queryHead (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err (Option String)) := do
  pure ((← run c sql vars).map fun out => (LungSpec.QueueCli.rows out).head?)

private def execSql (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err Unit) := do
  pure ((← run c sql vars).map fun _ => ())

private def toGateDelivery : Lung.ShadowGatePort.DeliveryResult → GateTriggerDelivery
  | .enqueued msgId => .enqueued msgId
  | .deduplicated => .deduplicated
  | .skipped => .skipped

private def readShadowGateEnv (defaultSelfId : String) : IO (Except String (Option StewardShadowGateArgs)) := do
  let floorsEnv := LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_STEWARD_GATE_FLOORS")
  match floorsEnv with
  | none => pure (.ok none)
  | some rawFloors =>
    let policyEnv := LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_STEWARD_GATE_POLICY")
    let inboxEnv := LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_STEWARD_SHADOW_INBOX")
    pure ((parseStewardShadowGateArgs rawFloors policyEnv inboxEnv defaultSelfId).map some)

/-- `LungSpec.StewardRun.Ports IO` backed by `Lung.PoolQueue.Conn`. -/
def ports (c : Conn) (profJson : LeanJson.Compat.Json := .null) (home : String := "") : Ports IO where
  queryGoals pid := queryRows c selectGoalsSql [("project_id", pid)]
  queryInitiatives pid := queryRows c selectInitiativesSql [("project_id", pid)]
  queryItems pid := queryRows c selectItemsSql [("project_id", pid)]
  queryAsks pid := queryRows c selectAsksSql [("project_id", pid)]
  queryCursor pid sid := queryHead c selectCursorSql [("project_id", pid), ("steward_id", sid)]
  querySeenWakes pid := queryRows c selectSeenWakesSql [("project_id", pid)]
  queryProjectBudget pid := queryHead c selectProjectBudgetSql [("project_id", pid)]
  queryFreeSlots pid q := queryHead c selectFreeSlotsSql [("project_id", pid), ("q", q)]
  snapshot q := snapshot c q
  outcomes q := outcomes c q
  writeProposal p := writeShadowProposal c p
  writeAsk a := execSql c LungSpec.StewardAskPersist.insertAskSql (askPersistVars a)
  writeReport r := writeStewardReport c r
  sendInbox q id body delay := send c q id body delay
  sendPool q id body delay := send c q id body delay
  updateItemStatus pid slug status := execSql c updateItemStatusSql [("project_id", pid), ("slug", slug), ("status", status)]
  completeInitiative pid initId := execSql c completeInitiativeSql [("project_id", pid), ("initiative_id", initId)]
  createRetryItem pid newId initId slug title files priority oldId note :=
    execSql c createRetryItemSql (createRetryItemVars pid newId initId slug title files priority oldId note)
  createPlannedItem pid itemId initId slug title files priority :=
    execSql c createPlannedItemSql (createPlannedItemVars pid itemId initId slug title files priority)
  addPlannedItemDep pid itemSlug depSlug := execSql c addPlannedItemDepSql [("project_id", pid), ("item_slug", itemSlug), ("dep_slug", depSlug)]
  readPlanFile projSlug shaOpt relPath :=
    readPlanFromRepos relPath (gitRevCandidates shaOpt) (repoCandidates profJson home projSlug)
  readCommitMeta projSlug sha :=
    readCommitMetaFromRepos sha (repoCandidates profJson home projSlug)
  recordDeliverable wd := execSql c recordDeliverableSql (recordDeliverableVars wd)
  recordIncident incId patKey title q msgId itemSlug :=
    execSql c recordIncidentSql [("incident_id", incId), ("pattern_key", patKey), ("title", title), ("q", q), ("msg_id", toString msgId), ("item_id", itemSlug)]
  saveCursor pid sid atUs msgId statusKey :=
    execSql c saveCursorSql [("project_id", pid), ("steward_id", sid), ("at_us", toString atUs), ("msg_id", toString msgId), ("status_key", statusKey)]
  queryComparedProposals pid := queryRows c (LungSpec.StewardAgreement.selectComparedSql (some pid)) [("project_id", pid)]
  readShadowGateArgs defaultSelfId := readShadowGateEnv defaultSelfId
  sendShadowTrigger q msg := do
    pure ((← Lung.ShadowGatePort.sendTrigger c q msg 0).map toGateDelivery)
  gitRevert projSlug sha :=
    gitRevertInRepos sha (repoCandidates profJson home projSlug)
  recordImpactOutcome fact :=
    execSql c insertImpactOutcomeSql (impactOutcomeVars fact)
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

private def readFileE (path : String) : IO (Except String String) := do
  try pure (.ok (← IO.FS.readFile path))
  catch e => pure (.error s!"cannot read wake file {path}: {e}")

private def runBlockedDigestCmd (c : Conn) (cfg : BlockedDigestArgs) : IO UInt32 := do
  let portCfg : Lung.BlockedDigestPort.Config := {
    projectId := cfg.projectId
    stewardIdentityId := cfg.stewardIdentityId
    recipient := cfg.recipient
    targetInbox := cfg.targetInbox
    poolQueue := cfg.poolQueue
    requeue := cfg.requeue
  }
  match ← Lung.BlockedDigestPort.runWake c portCfg with
  | .error e =>
    IO.eprintln e.message
    pure e.exit.toUInt32
  | .ok (.quiet (atUs, msgId)) =>
    IO.println (LeanJson.Compat.Json.mkObj [
      ("status", .str "quiet"),
      ("at_us", LeanJson.Compat.toJson atUs),
      ("msg_id", LeanJson.Compat.toJson msgId)
    ]).compress
    pure 0
  | .ok (.woken wake (atUs, msgId) sentId) =>
    IO.println (LeanJson.Compat.Json.mkObj [
      ("status", .str "woken"),
      ("idempotency_key", .str wake.idempotencyKey),
      ("next_at_us", LeanJson.Compat.toJson atUs),
      ("next_msg_id", LeanJson.Compat.toJson msgId),
      ("sent_msg_id", LeanJson.Compat.toJson sentId),
      ("blocked_count", LeanJson.Compat.toJson wake.notice.blocked.length),
      ("exhausted_count", LeanJson.Compat.toJson wake.notice.exhausted.length)
    ]).compress
    pure 0

def main (args : List String) : IO UInt32 := do
  let home := LungSpec.ServeRun.homeOf (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_HOME")) (← IO.getEnv "HOME")
  let profPath := LungSpec.QueueConn.profilePathOf (← IO.getEnv "LUNG_HOST_PROFILE") home
  let profText ← (try IO.FS.readFile profPath catch _ => pure "")
  let profJson := LungSpec.QueueConn.profileJson profText
  let conn ← match ← connFromHost with
    | .ok c => pure c
    | .error why => do IO.eprintln s!"lung-steward: {why}"; return 2
  runMainM args readFileE (do (← IO.getStdin).readToEnd)
    (runBlockedDigestCmd conn)
    (fun wakeRaw mode => do pure (← run (ports conn profJson home) wakeRaw mode).toUInt32)
    IO.eprintln

end Lung.Steward
