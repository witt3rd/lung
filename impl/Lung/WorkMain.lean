import LeanJson.Compat
import Std.Time
import LungSpec.WorkItem
import LungSpec.WorkProfile
import LungSpec.WorkBranch
import LungSpec.WorkSetup
import LungSpec.WorkPlan
import LungSpec.WorkLaunch
import LungSpec.LaunchRoute
import LungSpec.WorkOutcome
import LungSpec.PoolSession
import LungSpec.MemoryExperience
import Lung.Memory
import Lung.Jnl
import LungSpec.WorkEnd
import LungSpec.WorkRun
import LungSpec.WorkSteps
import LungSpec.WorkCalls
import LungSpec.RepoUrl
import LungSpec.PoolEvent
import LungSpec.TelemetryLifecycle
import LungSpec.Spend
import LungSpec.WorkerFunding
import LungSpec.WorkerReservation
import LungSpec.WorkerPolicy
import LungSpec.WorkerCouncil
import LungSpec.DirectionAdmission
import LungSpec.RegisterView
import LungSpec.ProviderConfig
import Lung.OrchestrateWorkspace
import Lung.TelemetrySpool
import LungSpec.ProviderReaders
import Lung.ProviderConfig
import Lung.HostProfileDb
import Lung.ScopePreflight
import LungSpec.PlanWaveSubmit
import LungSpec.InlineAcceptance
import LungSpec.Salvage

/-! # `lung-work`: the pool's supervised worker, as a program (decision 0043, slices 4 and 5)

The worker half of `pool/claim` (worker mode, `LUNG_CLAIM_WORKER`) prepares one claimed item and runs it: it resolves the project and its clone, picks the branch, makes the worktree, runs the repository's own hook, the host's prep and
prebuild, asks the router, assembles the agent's environment, prompt and the orchestrator's spec, runs `lung-orchestrate`, writes the typed report where the supervisor named it, keeps the evidence and destroys
what it made. Every DECISION in that sequence is a landed, proved function of `LungSpec` (`WorkItem`, `WorkProfile`, `WorkBranch`, `WorkSetup`, `WorkPlan`, `WorkEnv`, `WorkPrompt`, `WorkSpec`, `WorkLaunch`,
`WorkOutcome`); this module is the I/O that runs them: it reads files, runs processes and writes files, and decides nothing the spec decides (the branch, the steps and their order, the plan, the report's shape).

`lung-work run`: the worker (the environment is the supervisor's: `LUNG_CLAIM_FROM` the claim, `LUNG_REPORT_FILE` the report; the host profile is `LUNG_HOST_PROFILE` or `$LUNG_HOME/host.json`).
`lung-work reap ID`: what a worker that was killed left (its worktree, scratch, run record): the same keep-and-destroy as the end of a run, so one path serves both. -/
namespace Lung.WorkMain
open LeanJson.Compat LungSpec

abbrev Env := Array (String × Option String)

/-- A process, never an exception for a non-zero exit: its exit code, stdout and stderr. -/
def sh (cmd : String) (args : Array String) (cwd : Option String := none) (env : Env := #[]) : IO (UInt32 × String × String) :=
  Lung.OrchestrateWorkspace.exec cmd args cwd env

/-- Run a `LungSpec.WorkCalls.Call`: the spec names the process, this starts it. -/
def perform (c : WorkCalls.Call) : IO (UInt32 × String × String) := sh c.cmd c.args.toArray c.cwd c.env.toArray

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

def exists? (p : String) : IO Bool := System.FilePath.pathExists p

def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

/-- A file's text without its newline, or empty. -/
def readLine (p : String) : IO String := do pure (WorkSteps.trim ((← readOpt p).getD ""))

/-- Is the path an executable file? (`test -x`) -/
def executable? (p : String) : IO Bool := do pure ((← sh "test" #["-x", p]).1 == 0)

structure Ctx where
  prof : Json
  profPath : String
  home : String
  me : String
  id : String
  item : Json
  project : String
  claimFile : String
  claim : Json := Json.null
  reportFile : String
  /-- The run's telemetry spool: `none` unless the host profile's `telemetry` key turns it on (then every emit is a no-op). -/
  spool : Option Lung.TelemetrySpool.Spool := none

def say (c : Ctx) (msg : String) : IO Unit := do
  let (_, ts, _) ← sh "date" #["-u", "+%FT%TZ"]
  IO.eprintln s!"{WorkSteps.trim ts} {c.me}: {msg}"

def keepRoot (c : Ctx) : IO String := do pure (WorkRun.keepRootOf (← IO.getEnv "LUNG_KEEP_RUN") c.home)

/-! ## Reporting: the one typed report of this delivery -/

/-- A recovery field must never expose a partially written path. -/
private def writeLineAtomic (path value : String) : IO Unit := do
  let tmp := path ++ ".tmp"
  IO.FS.writeFile tmp (value ++ "\n")
  IO.FS.rename tmp path

/-- Write a report where the supervisor named it, atomically (a missing file is the supervisor's `workerGone`). -/
def writeReport (c : Ctx) (j : Json) : IO Unit := writeLineAtomic c.reportFile j.compress

/-- An end of the pool's own: its word and its report with the typed cause (`WorkEnd`, proved). -/
abbrev PoolEnd := WorkEnd.PoolEnd

/-! ## What a run leaves, and its end: keep the evidence, destroy what was made -/

structure Made where
  project : String := ""
  repo : String := ""
  work : String := ""
  branch : String := ""
  scratch : String := ""
  base : String := ""
  landed : Bool := false

def recordMade (c : Ctx) (m : Made) : IO Unit := do
  let d := WorkSteps.runDir c.home c.id
  IO.FS.createDirAll d
  for (f, v) in WorkSteps.madeFiles m.project m.repo m.work m.branch m.scratch m.base do
    writeLineAtomic s!"{d}/{f}" v

def loadMade (home id : String) : IO Made := do
  let d := WorkSteps.runDir home id
  pure { project := ← readLine s!"{d}/project", repo := ← readLine s!"{d}/repo", work := ← readLine s!"{d}/work",
         branch := ← readLine s!"{d}/branch", scratch := ← readLine s!"{d}/scratch", base := ← readLine s!"{d}/base",
         landed := ← exists? (WorkSteps.landedFlagPath home id) }

def runWorkProc (p : WorkSteps.Proc) : IO WorkSteps.ProcResult := do
  let (code, out, err) ← sh p.1 p.2.1.toArray p.2.2
  pure { code, out, err }

/-- Copy each of the run's evidence files that exists into `keep/<id>/` (each on its own: a missing file never stops the others),
and fail closed if copying an existing scratch `journals` directory fails. -/
def keepEvidence (keep id scratch : String) : IO (Except String Unit) := do
  let dest := WorkSteps.keepDest keep id
  IO.FS.createDirAll dest
  for (src, dst) in WorkSteps.evidenceCopies keep id scratch do
    if ← exists? src then discard <| sh "cp" #["-a", src, dst]
  let jsrc := WorkSteps.scratchPath scratch "journals"
  if ← exists? jsrc then
    WorkSteps.keepJournal runWorkProc keep id scratch
  else
    pure (.ok ())

/-- Remove the runs `WorkRun.toPrune` names from the evidence directory (the directories' modification times are what this reads). -/
def pruneKept (keep runId : String) : IO Unit := do
  let entries ← (try (← System.FilePath.readDir keep).toList.mapM (fun e => do
      let md ← e.path.metadata; pure (some ((md.modified.sec : Int), e.path.toString))) catch _ => pure [])
  for p in WorkRun.toPrune (entries.filterMap id) (WorkSteps.keepDest keep runId) do discard <| sh "rm" #["-rf", "--", p]

/-- Keep the evidence and destroy what the run made: the acts and their order are `WorkSteps.finishStepActs`, interpreted by `WorkSteps.runEndStepActs`. Idempotent. -/
def finish (c : Ctx) (m : Made) (ask : Option String := none) : IO Unit := do
  let work ← match ← WorkSteps.retirePending perform m.project m.repo m.work m.branch m.base with
    | .error why => throw (IO.userError why)
    | .ok path => pure path
  let m := { m with work }
  let keep ← keepRoot c
  let ws : Lung.OrchestrateWorkspace.Workspace := { repo := m.repo, path := m.work, branch := m.branch, scratch := m.scratch, base := m.base }
  let workExists ← if m.work.isEmpty then pure false else exists? m.work
  let runFile : Nat → IO (Except String Unit)
    | 0 => do
      Lung.OrchestrateWorkspace.keepPatch ws
      if let some aid := ask then
        let staged ← try
          let some d := InlineAcceptance.delivery c.claim m.project c.id | pure false
          let some patch ← readOpt (OrchestrateWorkspacePlan.patchPath m.scratch) | pure false
          let .ok conn ← (if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath) | pure false
          let result ← Lung.PoolQueue.run conn (Salvage.stageSql patch) [("ask", aid), ("delivery", d), ("base", m.base)]
          pure (result.toOption == some "t")
        catch _ => pure false
        unless staged do say c s!"{aid}: shared patch unconfirmed; retaining local evidence"
      pure (.ok ())
    | 1 => keepEvidence keep c.id m.scratch
    | 2 => do pruneKept keep c.id; pure (.ok ())
    | 3 => WorkSteps.confirmRetirement System.FilePath.symlinkMetadata runWorkProc m.repo m.work m.branch
    | _ => pure (.error "unknown retirement action")
  let runProc := runWorkProc
  let stepActs := WorkSteps.finishStepActs m.project m.repo m.work m.branch m.scratch m.base m.landed keep c.home c.id workExists
  match ← WorkSteps.runEndStepActs runFile runProc stepActs with
  | .ok () => pure ()
  | .error why => throw (IO.userError why)

/-! ## The route at launch (mesh wiring step 2: flag `identities`, `LungSpec.LaunchRoute`) -/

/-- The mesh file: `LUNG_MESH`, else `$HOME/.lung/mesh.json`. -/
def meshPath : IO String := do pure (WorkRun.meshPathOf (← IO.getEnv "LUNG_MESH") (← IO.getEnv "HOME"))

/-- The route of an item: `LungSpec.LaunchRoute.decide` over the host profile's `identities` switch, the mesh file (read only for an item with a `to`; a file that is missing or not JSON is `null`, a registry with no identity) and the item. `dec` and `rt` are the
decoder and the router (the suite swaps in wrong ones); the real ones are `Addressing.decode` and `Addressing.route`. -/
def launchRoute (prof item : Json) (mesh : String) (dec : LaunchRoute.Decoder := Addressing.decode) (rt : LaunchRoute.Router := Addressing.route) : IO LaunchRoute.Verdict := do
  let on := LaunchRoute.switchOn prof
  let text ← if on then readOpt mesh else pure none
  pure (WorkSteps.launchRouteFromText dec rt prof item text)

/-- Stop the item without a report when the route refused it (`LaunchRoute.stopLine`): say why, clean up what exists, leave the lease to lapse; nothing when the run goes on. -/
def refuseAt (c : Ctx) (made : Made) (line : Option String) : IO (Option UInt32) := do
  match line with
  | some l => do say c l; finish c made; pure (some LaunchRoute.refusedExit.toUInt32)
  | none => pure none

/-! ## The steps -/

/-- Stop the item with a word of the pool's own and clean up what exists. -/
def endWith (c : Ctx) (m : Made) (e : PoolEnd) : IO UInt32 := do
  (e.log c.id).forM (say c)
  Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mPoolEnd e.kind)
  writeReport c e.report
  finish c m
  pure 0

/-- The router's line, or nothing: a non-zero exit is a refusal and the host's configured route stands (decision 0030).
Uses broker-minted per-run key (`LUNG_CREDENTIAL_FILE`, zero Doppler) when the project has a `.broker` binding,
else the host profile's `default_launcher` when present, else runs `lungBin` directly. -/
def askRouter (c : Ctx) (scratch : String) : IO (Option Json) := do
  let file := WorkSteps.routerItemFile scratch
  IO.FS.writeFile file (WorkSteps.routerFile c.item).compress
  let (cmd, argsList) := WorkSteps.routerLaunchOf c.prof c.project (WorkSteps.lungBinOf c.prof) file
  match WorkSteps.hostBrokerBinding c.prof c.project with
  | some (endpoint, _) =>
    let bearer := (← IO.getEnv "LUNG_BROKER_TOKEN").getD ""
    let req := WorkSteps.routerMintReq c.project c.id ((← nowMs) / 1000)
    match ← Lung.ScopePreflight.mintKey endpoint bearer req (some 120) with
    | .ok (mk, secret) =>
      let keyFile := WorkSteps.routerCredFile scratch
      Lung.ScopePreflight.writeKeyFile keyFile secret
      let (code, out, err) ← sh cmd argsList.toArray none (WorkSteps.routerCredEnv c.profPath keyFile).toArray
      try IO.FS.removeFile keyFile catch _ => pure ()
      if let some rev := WorkSteps.routerRevokeOf mk then
        discard <| Lung.ScopePreflight.revokeKey endpoint bearer rev
      if code != 0 then
        say c (WorkSteps.routerRefusedLine c.id err)
        return none
      pure (WorkSteps.routerAnswer out)
    | .error detail =>
      say c (WorkSteps.routerMintFailedLine c.id detail)
      return none
  | none =>
    if cmd.isEmpty then
      say c (WorkSteps.routerRefusedLine c.id "no router command configured")
      return none
    let (code, out, err) ← sh cmd argsList.toArray none (WorkSteps.routerDefaultEnv c.profPath).toArray
    if code != 0 then
      say c (WorkSteps.routerRefusedLine c.id err)
      return none
    pure (WorkSteps.routerAnswer out)

/-- Stop the item at a step whose gate named a kind (`WorkSteps.gate`); nothing when the run goes on. -/
def stopAt (c : Ctx) (made : Made) (st : WorkSetup.Step) (code : Nat) (line : Option String := none) : IO (Option UInt32) := (WorkEnd.gateEndFor c.item st code line).mapM (endWith c made)

/-- Run the worker: the interpreter of the plan `WorkSetup` states (`Step -> effect -> exit code -> WorkSetup.next`). Each step is an effect; its exit code goes through its gate in `LungSpec.WorkSteps`,
and a gate that names a kind ends the item with it. Which steps run, what each failure ends with and the paths and environments come from the spec. -/
def run (c : Ctx) : IO UInt32 := do
  let tStart ← nowMs
  let project := c.project
  let sp := WorkSteps.setupPrepOf c.prof project
  let root ← IO.getEnv "LUNG_TOOL_ROOT"
  let sp := if c.profPath.isEmpty then WorkSteps.installedSetup sp (root.getD "") else sp
  let checkTool := sp.checkTool
  let askCache := sp.askCache
  let own := sp.own
  let foreign := sp.foreign
  let mut prebuildMs := 0
  let mut made : Made := { project }
  let mut x := sp.setup
  -- A report-only item delivered directly must not fall through to either
  -- publication route, even if the project permits ordinary code work.
  let reportOnly ← match WorkItem.delivery c.item with
    | .code => pure false
    | .report => pure true
    | .unsupported => return ← endWith c made (WorkEnd.endNoAccess c.item)
  -- the project, the tool, the clone
  if let some r ← stopAt c made WorkEnd.stepProject (WorkSteps.okCode (WorkItem.validProject project)) then return r
  -- the route at launch (flag `identities`, absent = off = today's launch): a refused address or identity starts nothing, writes no report and leaves the lease to lapse
  let route ← launchRoute c.prof c.item (← meshPath)
  if let some r ← refuseAt c made (LaunchRoute.stopLine c.id route) then return r
  -- Read-only report tasks never publish, so they do not require publication
  -- acceptance policy. Code-publishing tasks consult the control plane first.
  let acceptance ← if reportOnly then pure none else do
    let request := InlineAcceptance.delivery c.claim project c.id
    let policy ← match ← (if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath) with
      | .error _ => pure none
      | .ok db => do
        try
          if c.profPath.isEmpty then
            match request with
            | none => pure none
            | some d =>
              let r ← Lung.PoolQueue.run db WorkerPolicy.sql [("delivery", d)]
              pure (r.toOption.bind (WorkerPolicy.policy d c.item))
          else
            pure (← Lung.PoolQueue.run db AcceptanceDispatch.workerQuery [("project", project), ("item", c.id)]).toOption
        catch _ => pure none
    let gate := InlineAcceptance.gateOf request (← IO.getEnv "LUNG_ACCEPTANCE_ASSESSOR") (← IO.getEnv "LUNG_ACCEPTANCE_LANDER")
    let ready ← match gate with
      | none => pure false
      | some g => pure (!(PlanWaveSubmit.isPlanWaveTaskKind (WorkSteps.strKey c.item "task_kind")) &&
          (← executable? g.assessor) && (← executable? g.lander))
    match AcceptanceDispatch.workerRoute policy ready with
    | .hold =>
      say c "acceptance: dispatch not authorized"
      return ← endWith c made (WorkEnd.endNoAccess c.item)
    | .independent => pure request
    | .ordinary => pure none
  -- Recovery is observation only, before checkout, routing or funding. An
  -- old grant with no publication evidence cannot authorize another attempt.
  let deliveryId := InlineAcceptance.delivery c.claim project c.id
  let council ← if reportOnly || PlanWaveSubmit.isPlanWaveTaskKind (WorkSteps.strKey c.item "task_kind") then
      pure none
    else if c.profPath.isEmpty then IO.getEnv "LUNG_REVIEW_COUNCIL"
    else do
      let row ← match ← Lung.PoolQueue.connFromProfile c.profPath with
        | .error _ => pure none
        | .ok db => pure (← Lung.PoolQueue.run db WorkerCouncil.query [("project",project),("item",c.id)]).toOption
      match WorkerCouncil.enrollment c.item deliveryId row (← IO.getEnv "LUNG_COUNCIL_SELECTOR")
          (← IO.getEnv "LUNG_COUNCIL_REVIEWER") (← IO.getEnv "LUNG_ACCEPTANCE_LANDER") with
      | .absent => IO.getEnv "LUNG_REVIEW_COUNCIL"
      | .required policy => pure (some policy)
      | .refused =>
        say c "council: no matching project policy, delivery or review grant"
        return ← endWith c made (WorkEnd.endNoAccess c.item)
  let mut pending := none
  if c.profPath.isEmpty && !reportOnly && (c.claim.getObjValAs? Nat "gen").toOption != some 1 then
    let prior ← match deliveryId, ← Lung.PoolQueue.connFromEnvOnly with
      | some d, .ok db => do
        let row ← Lung.PoolQueue.run db WorkerReservation.priorSql [("delivery", d)]
        pure (WorkerReservation.prior (row.toOption.getD ""))
      | _, _ => pure WorkerReservation.Prior.uncertain
    match prior with
    | .prepare held => pending := held.map fun r => (r.provider, r.allowance, r.pico)
    | .uncertain => return ← endWith c made (WorkEnd.unconfirmed c.item)
    | .observe url target oid =>
      let (rc, output, _) ← sh "git" #["ls-remote", "--refs", "--", url, target]
      unless WorkerReservation.observed target oid rc output do
        return ← endWith c made (WorkEnd.unconfirmed c.item)
      writeReport c (WorkerReservation.recovered oid)
      return 0
  if c.profPath.isEmpty && !(System.FilePath.mk sp.tool).isAbsolute then
    say c "worker installation requires an absolute LUNG_TOOL_ROOT"
    return ← endWith c made (WorkEnd.endNoPlan c.item)
  if checkTool then
    if let some r ← stopAt c made WorkEnd.stepTool (← perform (WorkCalls.toolCall x)).1.toNat then return r
  let mut repo := sp.supplied
  if askCache then
    -- the clone URL is the host profile's data (`LungSpec.RepoUrl`): a refusal ends the item like a clone that failed, saying which key is wrong
    match RepoUrl.ofProfile c.prof project with
    | .error r =>
      say c s!"repo-cache {project}: {RepoUrl.message r}"
      return ← endWith c made (WorkEnd.endUrlRefused c.item)
    | .ok url =>
      x := x.withUrl url
      let (code, out, err) ← perform (WorkCalls.cacheCall x)
      if let some r ← stopAt c made WorkEnd.stepCache code.toNat (some s!"repo-cache {project}: {WorkSteps.trim err}") then return r
      repo := WorkSteps.trim out
  if let some r ← stopAt c made WorkEnd.stepRepo (WorkSteps.foundCode repo) then return r
  made := { made with repo }
  x := x.withRepo repo
  recordMade c made
  discard <| perform (WorkCalls.fetchCall repo)
  -- the branch: the first free name (WorkBranch)
  let (_, refs, _) ← perform (WorkCalls.refsCall repo)
  let taken := WorkSteps.takenOf refs
  let branch := WorkPlan.branchOf taken c.id
  let tid := WorkRun.taskIdOf branch
  made := { made with branch }
  x := x.withBranch branch c.id
  -- the scratch: everything the run creates lives here or in the worktree
  let tmp := WorkRun.tmpDirOf (← IO.getEnv "TMPDIR")
  let (_, sOut, _) ← perform (WorkCalls.scratchCall tmp)
  let scratch := WorkSteps.trim sOut
  made := { made with scratch }
  recordMade c made
  -- the worktree
  let mut work := ""
  if own then
    let (code, out, err) ← perform (WorkCalls.worktreeCall x)
    if let some r ← stopAt c made WorkEnd.stepWorktree code.toNat (some s!"worktree failed: {WorkSteps.trim out} {WorkSteps.trim err}") then return r
    work := WorkSteps.worktreePath out
    discard <| perform (WorkCalls.claimVarCall x)
  else
    work := WorkRun.foreignWork repo tid
    x := x.withWork work
    let (code, _, err) ← perform (WorkCalls.worktreeCall x)
    if let some r ← stopAt c made WorkEnd.stepWorktree code.toNat (some s!"worktree failed: {WorkSteps.trim err}") then return r
    -- Only a successful add establishes ownership. Publish its path before
    -- the next subprocess, while the base is still unknown.
    made := { made with work }
    writeLineAtomic s!"{WorkSteps.runDir c.home c.id}/work" work
  let toolDir := WorkRun.toolDir project work sp.tool
  let (headCode, headText, headErr) ← perform (WorkCalls.headCall work)
  if let some r ← stopAt c made WorkEnd.stepWorktree headCode.toNat (some headErr) then return r
  let base := WorkSteps.trim headText
  made := { made with work, base }
  x := x.withWork work
  recordMade c made
  say c s!"worktree {work} (project {project}, branch {branch}, base {WorkSteps.short base})"
  for d in ["home", "journals", "tmp"] do IO.FS.createDirAll s!"{scratch}/{d}"
  if DirectionAdmission.marked c.item then
    let row ← try
      let some delivery := deliveryId | pure none
      let .ok db ← Lung.PoolQueue.connFromProfile c.profPath | pure none
      pure (← Lung.PoolQueue.run db DirectionAdmission.launchSql [("delivery",delivery)]).toOption
    catch _ => pure none
    unless DirectionAdmission.live c.item base row do
      return ← endWith c made (WorkEnd.endNoAccess c.item)
  -- the project's toolchain on PATH (host profile tools.<project>)
  let tc := WorkSteps.toolchainPrepOf c.prof project ((← IO.getEnv "PATH").getD "")
  let (planItem, readOnly) ← if (c.item.getObjVal? "salvage").isOk then do
    let evidence ← try
      let some d := deliveryId | pure none
      let .ok conn ← (if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath) | pure none
      let reply ← Lung.PoolQueue.run conn Salvage.readSql [("delivery", d), ("base", base)]
      pure (reply.toOption.bind (Salvage.decode c.item base))
    catch _ => pure none
    let some (prior, patch) := evidence | do
      say c "salvage: no current authorization and matching evidence at this base"
      return ← endWith c made (WorkEnd.endNoAccess c.item)
    let path := WorkSteps.scratchPath scratch "prior.patch"
    IO.FS.writeFile path patch
    pure (Salvage.orient c.item tc.xro path prior)
  else pure (c.item, tc.xro)
  let penv : Env := tc.penv.toArray
  x := x.withEnv tc.penv tc.prepS tc.buildS
  -- THE REPOSITORY'S OWN HOOK (`.land/land.d/prepare`), for ANY project that has it: outside the jail, harness time, before the profile's prep; its exit is no verdict (`WorkSetup.next_hook`, `WorkSteps.gate_hook`)
  if let some call := WorkCalls.hookCallIf x (!reportOnly && (← executable? s!"{work}/.land/land.d/prepare")) then
    discard <| perform call
  -- PREP: the project's own setup, outside the jail, harness time
  if let some call := (if reportOnly then none else WorkCalls.prepCall x) then
    let tp ← nowMs
    let (code, out, err) ← perform call
    IO.FS.writeFile (WorkSteps.scratchPath scratch "prep.log") (out ++ err)
    say c s!"prep: exit {code}"
    Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mGate "prep" ((← nowMs) - tp) code.toNat)
    if let some r ← stopAt c made WorkEnd.stepPrep code.toNat then return r
  -- PREBUILD: bring the worktree's build up to date with the targets the finish gate names, outside the jail
  if own && !reportOnly then
    let (_, targets, _) ← perform (WorkCalls.targetsCall work)
    let ts := WorkRun.words (WorkSteps.trim targets)
    x := x.withTargets ts
    if let some call := WorkCalls.buildCall x then
      let t0 ← nowMs
      let (code, out, err) ← perform call
      IO.FS.writeFile (WorkSteps.scratchPath scratch "build.log") (out ++ err)
      prebuildMs := (← nowMs) - t0
      say c s!"prebuild: {" ".intercalate ts}: exit {code} in {prebuildMs / 1000}s"
      Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mGate "prebuild" prebuildMs code.toNat)
      if let some r ← stopAt c made WorkEnd.stepBuild code.toNat then return r
  Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mPrepared ((← nowMs) - tStart))
  let scopeNames ← match ProviderReaders.hostFactsOf c.prof with
    | .ok host => Lung.ScopePreflight.scopeNamesMapOf host
    | .error _ => pure (fun _ => none)
  let resolution ← if c.profPath.isEmpty then do
    match ← Lung.PoolQueue.connFromEnvOnly with
    | .error e => pure (.error e)
    | .ok conn =>
      match ← Lung.PoolQueue.run conn WorkerFunding.sql [] with
      | .error e => pure (.error e.message)
      | .ok raw => pure (WorkerFunding.resolve c.me project c.prof c.item (QueueCli.rows raw) scopeNames pending)
  else do
    let dbProfile ← match ← Lung.PoolQueue.connFromProfile c.profPath with
      | .error e => pure (.error e)
      | .ok conn => Lung.ProviderConfig.readProjectProfile conn project
    let answer ← if WorkProfile.hasTaskBudget c.item then pure (some (WorkerFunding.answer c.item))
      else if dbProfile.isOk then askRouter c scratch else pure none
    pure (WorkSteps.resolveForWork project c.prof answer dbProfile WorkRun.defaultObs scopeNames)
  let rr ← match resolution with
    | .error err =>
      say c s!"provider config failed for {c.id}: {err}"
      return ← endWith c made (WorkEnd.endNoPlan c.item)
    | .ok rr => pure rr
  -- Only a committed receipt for this delivery permits a DB worker to mint or launch.
  if c.profPath.isEmpty then
    let some req := WorkerReservation.request c.claim c.prof c.id c.me project rr
      | return ← endWith c made (WorkEnd.endNoPlan c.item)
    let some d := deliveryId | return ← endWith c made (WorkEnd.endNoPlan c.item)
    let .ok conn ← Lung.PoolQueue.connFromEnvOnly | return ← endWith c made (WorkEnd.endNoAccess c.item)
    let reply ← Lung.PoolQueue.run conn WorkerReservation.sql req.vars
    let receipt := reply.toOption.bind WorkerReservation.decode
    let consumed ← if WorkerReservation.authorized req receipt then do
        let started ← Lung.PoolQueue.run conn WorkerReservation.startSql [("delivery", d)]
        pure (started.toOption == some "t")
      else pure false
    unless WorkerReservation.mayLaunch req receipt consumed do
      say c "worker funding reservation refused or unconfirmed"
      return ← endWith c made (WorkEnd.endNoAccess c.item)
  let rte := rr.route
  let cls := some rr.cls
  say c (WorkSteps.routeLogLine c.id rr)
  let landCmd := WorkRun.landCmd (WorkSteps.landerOf c.prof project) (← executable? s!"{work}/.land/land-direct")
  let owall := WorkSteps.owallOf c.prof
  let deadlineMs := WorkRun.deadlineMs (← nowMs) owall
  let journal := WorkRun.journalPath scratch tid
  let mesh ← meshPath
  let lungBin ← if c.profPath.isEmpty then do
    pure (WorkSteps.installedAgent (← IO.appDir).toString)
  else pure (WorkSteps.lungBinOf c.prof)
  let wall := WorkSteps.wallStrOf c.prof
  let facts := WorkSteps.factsOf tid mesh scratch work journal lungBin landCmd toolDir wall taken rte deadlineMs
  -- the agent's own LUNG_ and MOCK_ variables are stripped from its environment (`WorkLaunch.strip`), the harness seams set (`WorkLaunch.seams`)
  let (_, envOut, _) ← sh "env" #["-0"]
  let ambient := WorkRun.ambientNames envOut
  let delivery := WorkSteps.deliveryOf rr.resolved.binding
  let mut mintedBroker : Option (String × String × BrokerMint.MintedKey) := none
  if let some endpoint := WorkSteps.brokerEndpointOf rr.resolved.binding then
    let bearer := (← IO.getEnv "LUNG_BROKER_TOKEN").getD ""
    let some req := WorkSteps.brokerMintReq project tid rr.resolved.allowanceId (WorkSteps.brokerLimitPico c.item c.prof cls) (deadlineMs / 1000)
      | return ← endWith c made (WorkEnd.endNoAccess c.item)
    match ← Lung.ScopePreflight.mintKey endpoint bearer req (some owall) with
    | .ok (mk, secret) =>
      let credFile := WorkSteps.brokerCredFile scratch
      Lung.ScopePreflight.writeKeyFile credFile secret
      mintedBroker := some (endpoint, bearer, mk)
    | .error detail =>
      say c s!"broker mint failed for {c.id}: {detail}"
      return ← endWith c made (WorkEnd.endNoAccess c.item)
  let launchEnv := fun members =>
    let resolvedMembers := match mintedBroker with
      | some _ => WorkSteps.withCredFile (WorkSteps.brokerCredFile scratch) members
      | none => members
    WorkSteps.launchEnv delivery ambient scratch lungBin foreign repo readOnly tc.xpath wall (WorkSteps.launchMembers route resolvedMembers rr.resolved.kind)
  -- Preserve the provider launch's existing memory scope: no memory run ID supplied.
  match WorkPlan.planWith launchEnv planItem c.prof cls facts "" (ProviderEnv.agentEnvWith (some rr.resolved)) with
  | .error r =>
    say c s!"no plan for {c.id}: {repr r}"
    endWith c made (WorkEnd.endNoPlan c.item)
  | .ok plan =>
    IO.FS.writeFile (WorkSteps.scratchPath scratch "orch-spec.json") (plan.spec.compress ++ "\n")
    let lenv : Env := (WorkSteps.reviewEnv scratch c.home foreign).toArray
    let t1 ← nowMs
    let setupMs := t1 - tStart
    Lung.TelemetrySpool.emit c.spool TelemetryLifecycle.mStarted
    -- Both commands stay in this worker's session for the supervisor's group kill.
    let mut directAgentMs : Option Nat := none
    let (code,out,err) ← if reportOnly then do
      let input := WorkSteps.scratchPath scratch "message"
      IO.FS.writeFile input (WorkSteps.strKey c.item "intent" |>.getD "")
      let started ← nowMs
      let (rc,_,err) ← sh "timeout" #[toString owall, "bash", sp.tool ++ "/scripts/task", "--report", work, journal, input]
        none (penv ++ (launchEnv plan.env).toArray)
      directAgentMs := some ((← nowMs) - started)
      let entries ← try pure (← AgentEnd.ioOpenReadOnly journal (some (scratch ++ "/home"))).2 catch _ => pure #[]
      pure (rc, (WorkSteps.textReport rc base entries.toList).compress, err)
    else
      sh "timeout" (WorkSteps.orchestrateArgs scratch owall).toArray none (penv ++ lenv ++
        #[("LUNG_ACCEPTANCE_REQUEST", acceptance), ("LUNG_GIT_DELIVERY", if c.profPath.isEmpty then deliveryId else none),
          ("LUNG_REVIEW_COUNCIL", council), ("LUNG_COUNCIL_DELIVERY", if council.isSome then deliveryId else none)])
    IO.FS.writeFile (WorkSteps.scratchPath scratch "orch-report.json") out
    IO.FS.writeFile (WorkSteps.scratchPath scratch "orch.err") err
    let mut report := WorkRun.reportOf out
    let mut landed := WorkRun.landedOf report
    let action := if reportOnly then "REPORT" else "ORCH"
    say c s!"{action} {c.id}: exit {code} in {((← nowMs) - t1) / 1000}s, landed {landed}"
    if PlanWaveSubmit.isPlanWaveTaskKind (WorkSteps.strKey c.item "task_kind") then
      if let some rep := report then
        let relPath := PlanWaveSubmit.resolvePlanFilePath c.id (WorkSteps.strKey c.item "files")
        let planPath := s!"{work}/{relPath}"
        let submitRes : Except PlanWaveSubmit.PlanWaveRefusal (Json × StewardPlanSubmit.PlanSubmitResult) ←
          if !landed then
            pure (.error (.invalidJson "not landed"))
          else
            match ← readOpt planPath with
            | none => pure (.error (.invalidJson s!"missing plan file {planPath}"))
            | some raw =>
              let dInitId := (WorkSteps.strKey c.item "item_id").getD ""
              let dInitSlug := (WorkSteps.strKey c.item "initiative").getD ""
              let dProjId := (WorkSteps.strKey c.item "project_id").getD ""
              match PlanWaveSubmit.parseAndBuildSubmitCall dInitId dInitSlug dProjId project raw with
              | .error r => pure (.error r)
              | .ok (planJson, call) =>
                let connRes ← if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath
                match connRes with
                | .error e => pure (.error (.dbSubmitFailed e))
                | .ok conn =>
                  match ← Lung.PoolQueue.run conn StewardPlanSubmit.submitPlanSql (StewardPlanSubmit.submitPlanVars call) with
                  | .error e => pure (.error (.dbSubmitFailed e.message))
                  | .ok rawRes =>
                    match StewardPlanSubmit.decodePlanSubmitResult rawRes with
                    | .error r => pure (.error (.dbSubmitFailed r.message))
                    | .ok res => pure (.ok (planJson, res))
        let disp := PlanWaveSubmit.decidePlanWaveEnd landed rep submitRes
        report := some disp.report
        landed := WorkRun.landedOf report
        match disp with
        | .notLanded _ => pure ()
        | .submitted _ res =>
          say c s!"plan_wave {c.id}: submitted {res.itemsSubmitted} item(s) ({res.itemsInserted} inserted, {res.depsInserted} deps) to public.lung_steward_submit_plan"
        | .failedClosed _ refusal =>
          say c s!"plan_wave {c.id}: direct-DB submit failed closed: {refusal.message}"
    if let some (ep, tok, mk) := mintedBroker then
      if let some rev := BrokerMint.endRevokes mk (WorkSteps.brokerRevokeReason landed code.toNat) then
        match ← Lung.ScopePreflight.revokeKey ep tok rev with
        | .ok () => pure ()
        | .error e => say c s!"broker revoke failed for {c.id}: {e}"
    -- The orchestrator is finished and the last round cannot be resumed. Read and
    -- append under one fence, before keepEvidence copies the journal and retires
    -- the signing home. Never turn an evidence failure into a retry of a push.
    if ← exists? journal then
      try
        let raw ← Lung.Jnl.fileLogFenced journal
        let (jr, entries) ← Lung.Jnl.Journal.open raw (some journal) (keyHome := some (scratch ++ "/home"))
        try
          if let some terminal := PoolSession.terminalRecord entries.toList report then
            Lung.Jnl.Journal.append jr terminal
        finally Lung.Jnl.Journal.release jr
      catch e => say c s!"{c.id}: session closure unconfirmed: {e}"
    -- the telemetry of the orchestration (`LungSpec.TelemetryLifecycle`): the journal's projection, then the end's own events
    Lung.TelemetrySpool.emitJournal c.spool rte.model t1 journal
    Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mEnd report code.toNat)
    if landed then IO.FS.writeFile (WorkSteps.landedFlagPath c.home c.id) "\n"
    made := { made with landed }
    let fusePico := WorkRun.fusePicoOf plan.spec
    let escOpt := WorkRun.escalationOf c.id project fusePico report
    if let some esc := escOpt then
      IO.FS.writeFile (WorkSteps.scratchPath scratch "escalation.json") (esc.toJson.compress ++ "\n")
      let vars := WorkRun.escalationAskVars c.id project ((TelemetryLifecycle.Cfg.ofProfile c.prof).map (·.tenant)) esc
      let askId := esc.askId.getD (WorkRun.hardcapAskId project c.id)
      match ← (if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath) with
      | .error e => say c s!"escalation ask skipped for {c.id} (DB unreachable): {e}"
      | .ok conn =>
        match ← Lung.PoolQueue.run conn Spend.insertEscalationAskSql vars with
        | .error e => say c s!"escalation ask failed for {c.id}: {e.message}"
        | .ok _ => say c s!"escalation ask opened for {c.id}: {askId}"
    -- the stages (`PoolEvent.stagedReport`) and route (`PoolEvent.RouteInfo.into`): the trace is read before the scratch is destroyed, the report is written after the cleanup it times
    let trace ← if reportOnly then pure none else readOpt (WorkRun.tracePath scratch)
    let tEnd ← nowMs
    finish c made (escOpt.bind (·.askId))
    let routeInfo := PoolEvent.RouteInfo.ofJson (WorkRun.routeInfoJson (some rr.cls) rte.reasoning (some rte.model))
    if let some r := WorkRun.preparedReport report escOpt then
      let cleanupMs := (← nowMs) - tEnd
      let staged := match directAgentMs with
        | some ms => PoolEvent.directReport r setupMs ms cleanupMs
        | none => PoolEvent.stagedReport r setupMs prebuildMs cleanupMs trace
      writeReport c (PoolEvent.RouteInfo.into staged routeInfo)
    pure 0

/-- Load the host profile: when `LUNG_HOST_PROFILE` is set and non-empty, read that file;
otherwise load the host row from Postgres `lung.host_profiles` (fail closed if unreachable/missing). -/
def loadHostProfile : IO (Except String (Json × String)) := do
  match WorkSteps.envNonEmpty (← IO.getEnv "LUNG_HOST_PROFILE") with
  | some profPath =>
    let raw ← try IO.FS.readFile profPath catch _ => pure ""
    pure (WorkSteps.decodeHostProfile profPath raw)
  | none =>
    match ← Lung.HostProfileDb.loadRuntimeProfileFromDb with
    | .ok prof => pure (.ok (prof, ""))
    | .error err => pure (.error err)

/-- Read the claim and the host profile, then run. -/
def runFromEnv : IO UInt32 := do
  let home := WorkRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  let some claimFile ← IO.getEnv "LUNG_CLAIM_FROM" | do IO.eprintln "lung-work: LUNG_CLAIM_FROM is not set"; pure 2
  let some reportFile ← IO.getEnv "LUNG_REPORT_FILE" | do IO.eprintln "lung-work: LUNG_REPORT_FILE is not set"; pure 2
  let (prof, profPath) ← match ← loadHostProfile with
    | .ok p => pure p
    | .error err => do IO.eprintln s!"lung-work: {err}"; return 2
  let some claim := WorkSteps.parseJson (← IO.FS.readFile claimFile) | do IO.eprintln s!"lung-work: {claimFile} is not JSON"; pure 2
  let (id, item) := WorkSteps.claimOf claim
  let c : Ctx := { prof, profPath, home, me := WorkSteps.meOf prof, id, item,
                   project := WorkSteps.projectOf item, claimFile, claim, reportFile,
                   spool := ← Lung.TelemetrySpool.open? prof id "worker" }
  run c

/-- `lung-work reap ID`: keep and destroy what a killed worker left. -/
def reap (id : String) : IO UInt32 := do
  let home := WorkRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  let (prof, profPath) ← match ← loadHostProfile with
    | .ok p => pure p
    | .error err => do IO.eprintln s!"lung-work: {err}"; return 2
  let c : Ctx := { prof, profPath, home, me := WorkSteps.meOf prof, id, item := Json.null, project := "", claimFile := "", reportFile := "" }
  try
    finish c (← loadMade home id)
    pure 0
  catch e => IO.eprintln s!"lung-work reap {id}: {e}"; pure 2

def main (args : List String) : IO UInt32 :=
  match WorkSteps.parseArgs args with
  | some .run => runFromEnv
  | some (.reap id) => reap id
  | some .learn => do
    let (code, text) ← MemoryExperience.run (Lung.Memory.connect Lung.Memory.http)
      (← (← IO.getStdin).readToEnd) (← IO.getEnv MemoryWiring.profileVar)
    IO.println text
    return code
  | none => do IO.eprintln "usage: lung-work run | lung-work reap ID | lung-work learn"; pure 2

end Lung.WorkMain