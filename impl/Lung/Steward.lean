import Lung.AllowanceWireDb
import Lung.BlockedDigestPort
import Lung.HostRollPort
import Lung.HygienePort
import Lung.OnboardPort
import Lung.PoolQueue
import Lung.ShadowGatePort
import Lung.StewardShadow
import LungSpec.StewardRun
import Std.Time
/-! # Lung.Steward: `lung-steward` shadow-mode handler (self-governance slice 0, part 7)

Thin I/O boundary over `LungSpec.StewardRun.run` and `LungSpec.StewardRun.runMainWithConnM`:
* Reads wake JSON from `--wake-file PATH` or `--wake-json JSON` or stdin.
* Reads `goals`, `items` (with `item_deps` and `initiatives.status`), `asks`, `steward_cursors`, seen `wake_id`s,
  `lung.snapshot`, and `lung.outcomes` through parameterised `psql` (`-v` variables, never spliced).
* Writes proposed actions to `lung.steward_shadow_proposals`, reports to `lung.steward_reports` and the owner's inbox,
  and posts its own delayed successor `timerWake` to the steward's inbox.
* Decides nothing (`deciding = 0` under G2): every branch, parser, repo/blocked-digest/profile orchestration, and
  constructor lives in `LungSpec.StewardRun`.
-/
namespace Lung.Steward
open Lung.PoolQueue Lung.StewardShadow LungSpec.StewardRun
open LungSpec.StewardRun.PlanWave (CommitMeta parseCommitMeta)

private def queryRows (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err (List String)) := do
  pure ((← run c sql vars).map LungSpec.QueueCli.rows)

private def gitShowAt (repo rev relPath : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "git", args := #["-C", repo, "show", s!"{rev}:{relPath}"] }
  pure (if out.exitCode == 0 then some out.stdout else none)

private def gitFetch (repo : String) : IO Unit :=
  discard <| IO.Process.output { cmd := "git", args := #["-C", repo, "fetch", "origin", "main"] }

private def readCommitMetaFromRepo (repo sha : String) : IO (Option CommitMeta) := do
  let sumOut ← IO.Process.output { cmd := "git", args := #["-C", repo, "show", "-s", "--format=%s", sha] }
  let filesOut ← IO.Process.output { cmd := "git", args := #["-C", repo, "diff-tree", "--root", "--no-commit-id", "--name-only", "-r", "-m", "--first-parent", sha] }
  pure (parseCommitMeta sumOut.exitCode sumOut.stdout filesOut.exitCode filesOut.stdout)

private def gitRevertInRepo (repo sha : String) : IO (Except String Unit) :=
  gitRevertRepoM
    (fun r s => do
      let out ← IO.Process.output { cmd := "git", args := #["-C", r, "revert", "--no-edit", s] }
      pure (out.exitCode, out.stderr))
    (fun r => discard <| IO.Process.output { cmd := "git", args := #["-C", r, "revert", "--abort"] })
    repo sha

private def queryHead (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err (Option String)) := do
  pure ((← run c sql vars).map fun out => (LungSpec.QueueCli.rows out).head?)

private def queryHeadIfProc (c : Conn) (sig sql : String) (vars : List (String × String)) : IO (Except Err (Option String)) := do
  match ← queryHead c "select coalesce(to_regprocedure(:'sig')::text, '')" [("sig", sig)] with
  | .error e => pure (.error e)
  | .ok none => pure (.ok none)
  | .ok (some s) =>
    if s.trimAscii.toString.isEmpty then pure (.ok none)
    else queryHead c sql vars

private def execSql (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err Unit) := do
  pure ((← run c sql vars).map fun _ => ())

private def toGateDelivery : Lung.ShadowGatePort.DeliveryResult → GateTriggerDelivery
  | .enqueued msgId => .enqueued msgId
  | .deduplicated => .deduplicated
  | .skipped => .skipped

private def rollScriptPath (profJson : LeanJson.Compat.Json) : IO String := do
  let envScript ← IO.getEnv "LUNG_ROLL_SCRIPT"
  pure (rollScriptOf envScript profJson)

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
  parkInitiativeNextStep pid initId note := execSql c parkInitiativeNextStepSql [("project_id", pid), ("initiative_id", initId), ("note", note)]
  createRetryItem pid newId initId slug title files priority oldId note :=
    execSql c createRetryItemSql (createRetryItemVars pid newId initId slug title files priority oldId note)
  createPlannedItem pid itemId initId slug title files priority :=
    execSql c createPlannedItemSql (createPlannedItemVars pid itemId initId slug title files priority)
  addPlannedItemDep pid itemSlug depSlug := execSql c addPlannedItemDepSql [("project_id", pid), ("item_slug", itemSlug), ("dep_slug", depSlug)]
  submitPlan call :=
    decodePlanSubmitHead <$> queryHeadIfProc c submitPlanProcSig LungSpec.StewardPlanSubmit.submitPlanSql (LungSpec.StewardPlanSubmit.submitPlanVars call)
  readPlanFile projSlug shaOpt relPath :=
    readPlanFromReposM (fun p => System.FilePath.pathExists p) gitShowAt gitFetch relPath (gitRevCandidates shaOpt) (repoCandidates profJson home projSlug)
  readCommitMeta projSlug sha :=
    readCommitMetaFromReposM (fun p => System.FilePath.pathExists p) readCommitMetaFromRepo gitFetch sha (repoCandidates profJson home projSlug)
  recordDeliverable wd := execSql c recordDeliverableSql (recordDeliverableVars wd)
  recordDeliverableMark call :=
    decodeRecordMarkHead <$> queryHeadIfProc c recordDeliverableMarkProcSig LungSpec.DeliverableMarksSql.recordDeliverableMarkSql (LungSpec.DeliverableMarksSql.recordDeliverableMarkVars call)
  recordIncident incId patKey title q msgId itemSlug :=
    execSql c recordIncidentSql [("incident_id", incId), ("pattern_key", patKey), ("title", title), ("q", q), ("msg_id", toString msgId), ("item_id", itemSlug)]
  drainHost hostId _ := execSql c drainHostSql [("host_id", hostId)]
  saveCursor pid sid atUs msgId statusKey :=
    execSql c saveCursorSql [("project_id", pid), ("steward_id", sid), ("at_us", toString atUs), ("msg_id", toString msgId), ("status_key", statusKey)]
  queryComparedProposals pid := queryRows c (LungSpec.StewardAgreement.selectComparedSql (some pid)) [("project_id", pid)]
  readShadowGateArgs defaultSelfId := readShadowGateEnvM (fun k => IO.getEnv k) defaultSelfId
  sendShadowTrigger q msg := do
    pure ((← Lung.ShadowGatePort.sendTrigger c q msg 0).map toGateDelivery)
  gitRevert projSlug sha :=
    gitRevertInReposM (fun p => System.FilePath.pathExists p) gitRevertInRepo sha (repoCandidates profJson home projSlug)
  recordImpactOutcome fact :=
    execSql c insertImpactOutcomeSql (impactOutcomeVars fact)
  readHostTargets := Lung.HostRollPort.readHostTargets c
  dryRunHostRoll _ _ := do
    let rs ← rollScriptPath profJson
    Lung.HostRollPort.dryRunRoll { tenantId := "", projectId := "", rollScript := rs }
  execHostRoll _ _ _ _ := do
    let rs ← rollScriptPath profJson
    Lung.HostRollPort.execRollScript { tenantId := "", projectId := "", rollScript := rs }
  readAllowanceLedger := Lung.AllowanceWireDb.readLedger c
  appendAllowanceEntryCas := Lung.AllowanceWireDb.appendEntryCas c
  writeAllowanceShadowLog := Lung.AllowanceWireDb.writeShadowLog c
  recordAllowanceDrift := Lung.AllowanceWireDb.recordDiscrepancy c
  loadOnboardInputs mode askCtx existingAsks servicePath migrationsDir? requiresProvisioning isProd :=
    Lung.OnboardPort.loadOnboardInputs c mode askCtx existingAsks servicePath (migrationsDir?.map System.FilePath.mk) requiresProvisioning isProd
  execOnboardEffect := Lung.OnboardPort.execEffect (Lung.OnboardPort.defaultPorts c (logDryRun := fun _ => pure ()))
  listHygieneScopes := some <$> Lung.HygienePort.listScopes
  listHygieneScratch root activePids := Lung.HygienePort.listScratchCandidates root activePids
  execHygieneEffect := Lung.HygienePort.execEffect (Lung.HygienePort.defaultPorts c (sayLine := fun _ => pure ()) (logDryRun := fun _ => pure ()))
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

private def readFileE (path : String) : IO (Except String String) := do
  try pure (.ok (← IO.FS.readFile path))
  catch e => pure (.error s!"cannot read wake file {path}: {e}")

private def runBlockedDigestCmd (c : Conn) (cfg : BlockedDigestArgs) : IO UInt32 :=
  runBlockedDigestCmdM
    (do
      let portCfg : Lung.BlockedDigestPort.Config := {
        projectId := cfg.projectId
        stewardIdentityId := cfg.stewardIdentityId
        recipient := cfg.recipient
        targetInbox := cfg.targetInbox
        poolQueue := cfg.poolQueue
        requeue := cfg.requeue
      }
      match ← Lung.BlockedDigestPort.runWake c portCfg with
      | .error e => pure (.err e.message e.exit)
      | .ok (.quiet (atUs, msgId)) => pure (.quiet atUs msgId)
      | .ok (.woken wake (atUs, msgId) sentId) => pure (.woken wake atUs msgId sentId))
    IO.println IO.eprintln

def main (args : List String) : IO UInt32 :=
  runMainWithConnM args (fun k => IO.getEnv k)
    (fun path => try IO.FS.readFile path catch _ => pure "")
    connFromHost
    readFileE
    (do (← IO.getStdin).readToEnd)
    runBlockedDigestCmd
    (fun conn profJson home wakeRaw mode => do pure (← run (ports conn profJson home) wakeRaw mode).toUInt32)
    IO.eprintln

end Lung.Steward
