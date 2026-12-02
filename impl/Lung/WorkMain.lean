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
import LungSpec.WorkEnd
import LungSpec.WorkRun
import LungSpec.WorkSteps
import LungSpec.WorkCalls
import LungSpec.RepoUrl
import LungSpec.PoolEvent
import LungSpec.TelemetryLifecycle
import LungSpec.Spend
import LungSpec.RegisterView
import LungSpec.ProviderConfig
import Lung.OrchestrateWorkspace
import Lung.TelemetrySpool
import LungSpec.ProviderReaders
import Lung.ProviderConfig
import Lung.HostProfileDb
import Lung.ScopePreflight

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

def trimmed (s : String) : String := s.trimAscii.toString

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

def exists? (p : String) : IO Bool := System.FilePath.pathExists p

def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

/-- A file's text without its newline, or empty. -/
def readLine (p : String) : IO String := do pure (trimmed ((← readOpt p).getD ""))

/-- Is the path an executable file? (`test -x`) -/
def executable? (p : String) : IO Bool := do pure ((← sh "test" #["-x", p]).1 == 0)

/-! ## The host profile and the claim: read by `LungSpec.WorkSteps` (`strKey`, `natKey`, `listOf`, ...) -/

/-- A seconds setting of the host profile that guards the machine from a hung process (docs/limits.md): the profile's own value, else the one the shell has always used. -/
def secondsOr (j : Json) (k : String) (dflt : Nat) : Nat := WorkRun.secondsOr (WorkSteps.natKey j k) dflt

structure Ctx where
  prof : Json
  profPath : String
  home : String
  me : String
  id : String
  item : Json
  project : String
  claimFile : String
  reportFile : String
  /-- The run's telemetry spool: `none` unless the host profile's `telemetry` key turns it on (then every emit is a no-op). -/
  spool : Option Lung.TelemetrySpool.Spool := none

def say (c : Ctx) (msg : String) : IO Unit := do
  let (_, ts, _) ← sh "date" #["-u", "+%FT%TZ"]
  IO.eprintln s!"{trimmed ts} {c.me}: {msg}"

/-- The run record the claim made for this item: `runs/<id>/`. -/
def runDir (c : Ctx) : String := s!"{c.home}/runs/{c.id}"

def keepRoot (c : Ctx) : IO String := do pure (WorkRun.keepRootOf (← IO.getEnv "LUNG_KEEP_RUN") c.home)

/-! ## Reporting: the one typed report of this delivery -/

/-- Write a report where the supervisor named it, atomically (a missing file is the supervisor's `workerGone`). -/
def writeReport (c : Ctx) (j : Json) : IO Unit := do
  let tmp := c.reportFile ++ ".tmp"
  IO.FS.writeFile tmp (j.compress ++ "\n")
  IO.FS.rename tmp c.reportFile

/-- An end of the pool's own: its word and its report with the typed cause (`WorkEnd`, proved). -/
abbrev PoolEnd := WorkEnd.PoolEnd

/-! ## What a run leaves, and its end: keep the evidence, destroy what was made -/

/-- Everything cleanup needs, kept in the run record so a killed worker's leftovers can be reaped by the next tick. -/
structure Made where
  project : String := ""
  repo : String := ""
  work : String := ""
  branch : String := ""
  scratch : String := ""
  base : String := ""
  landed : Bool := false

def recordMade (c : Ctx) (m : Made) : IO Unit := do
  let d := runDir c
  IO.FS.createDirAll d
  for (f, v) in [("project", m.project), ("repo", m.repo), ("work", m.work), ("branch", m.branch), ("scratch", m.scratch), ("base", m.base)] do
    unless v.isEmpty do IO.FS.writeFile s!"{d}/{f}" (v ++ "\n")

def loadMade (home id : String) : IO Made := do
  let d := s!"{home}/runs/{id}"
  pure { project := ← readLine s!"{d}/project", repo := ← readLine s!"{d}/repo", work := ← readLine s!"{d}/work", branch := ← readLine s!"{d}/branch",
         scratch := ← readLine s!"{d}/scratch", base := ← readLine s!"{d}/base", landed := ← exists? s!"{d}/landed" }

/-- Copy each of the run's evidence files that exists into `keep/<id>/` (each on its own: a missing file never stops the others). -/
def keepEvidence (keep id scratch : String) : IO Unit := do
  let dest := s!"{keep}/{id}"
  IO.FS.createDirAll dest
  for f in WorkRun.evidenceFiles do
    if ← exists? s!"{scratch}/{f}" then discard <| sh "cp" #["-a", s!"{scratch}/{f}", dest]
  if ← exists? s!"{scratch}/journals" then
    discard <| sh "rm" #["-rf", "--", s!"{dest}/journals"]
    discard <| sh "cp" #["-a", s!"{scratch}/journals", dest]

/-- Remove the runs `WorkRun.toPrune` names from the evidence directory (the directories' modification times are what this reads). -/
def pruneKept (keep runId : String) : IO Unit := do
  let entries ← (try (← System.FilePath.readDir keep).toList.mapM (fun e => do
      let md ← e.path.metadata; pure (some ((md.modified.sec : Int), e.path.toString))) catch _ => pure [])
  for p in WorkRun.toPrune (entries.filterMap id) s!"{keep}/{runId}" do discard <| sh "rm" #["-rf", "--", p]

/-- Keep the evidence and destroy what the run made: the acts and their order are `WorkSteps.endActs`, each run here. Idempotent. -/
def finish (c : Ctx) (m : Made) : IO Unit := do
  let keep ← keepRoot c
  let ws : Lung.OrchestrateWorkspace.Workspace := { repo := m.repo, path := m.work, branch := m.branch, scratch := m.scratch, base := m.base }
  let workExists ← if m.work.isEmpty then pure false else exists? m.work
  let e := WorkSteps.endIn m.project m.repo m.work m.base m.scratch keep c.home workExists m.landed
  for a in WorkSteps.endActs e m.repo m.work m.branch m.scratch (runDir c) do
    match a with
    | .inl 0 => Lung.OrchestrateWorkspace.keepPatch ws
    | .inl 1 => keepEvidence keep c.id m.scratch
    | .inl _ => pruneKept keep c.id
    | .inr (cmd, args, cwd) => discard <| sh cmd args.toArray cwd

/-! ## The route at launch (mesh wiring step 2: flag `identities`, `LungSpec.LaunchRoute`) -/

/-- The mesh file: `LUNG_MESH`, else `$HOME/.lung/mesh.json`. -/
def meshPath : IO String := do pure (WorkRun.meshPathOf (← IO.getEnv "LUNG_MESH") (← IO.getEnv "HOME"))

/-- The route of an item: `LungSpec.LaunchRoute.decide` over the host profile's `identities` switch, the mesh file (read only for an item with a `to`; a file that is missing or not JSON is `null`, a registry with no identity) and the item. `dec` and `rt` are the
decoder and the router (the suite swaps in wrong ones); the real ones are `Addressing.decode` and `Addressing.route`. -/
def launchRoute (prof item : Json) (mesh : String) (dec : LaunchRoute.Decoder := Addressing.decode) (rt : LaunchRoute.Router := Addressing.route) : IO LaunchRoute.Verdict := do
  let on := LaunchRoute.switchOn prof
  let text ← if on then readOpt mesh else pure none
  let registry := (WorkSteps.parseJson (text.getD "")).getD Json.null
  pure (LaunchRoute.decideWith dec rt on registry item)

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
  let file := s!"{scratch}/route.item.json"
  IO.FS.writeFile file (WorkSteps.routerFile c.item).compress
  let lungBin := (WorkSteps.strKey c.prof "lung_bin").getD ""
  let (cmd, argsList) := WorkSteps.routerLaunchOf c.prof c.project lungBin file
  match WorkSteps.hostBrokerBinding c.prof c.project with
  | some (endpoint, _) =>
    let bearer := (← IO.getEnv "LUNG_BROKER_TOKEN").getD ""
    let nowS := (← nowMs) / 1000
    let req := WorkSteps.routerMintReq c.project c.id nowS
    match ← Lung.ScopePreflight.mintKey endpoint bearer req (some 120) with
    | .ok (mk, secret) =>
      let keyFile := WorkSteps.routerCredFile scratch
      Lung.ScopePreflight.writeKeyFile keyFile secret
      let (code, out, err) ← sh cmd argsList.toArray none (WorkSteps.routerCredEnv c.profPath keyFile).toArray
      try IO.FS.removeFile keyFile catch _ => pure ()
      if let some rev := WorkSteps.routerRevokeOf mk then
        discard <| Lung.ScopePreflight.revokeKey endpoint bearer rev
      if code != 0 then
        say c s!"route {c.id}: the router refused ({WorkSteps.firstLine err}): the host's configured route is used, recorded as default"
        return none
      pure (WorkSteps.routerAnswer out)
    | .error detail =>
      say c s!"route {c.id}: broker mint failed ({detail}): the host's configured route is used, recorded as default"
      return none
  | none =>
    let (code, out, err) ← sh cmd argsList.toArray none
      #[("LUNG_MODEL", none), ("LUNG_REASONING", none), ("LUNG_HOST_PROFILE", if c.profPath.isEmpty then none else some c.profPath)]
    if code != 0 then
      say c s!"route {c.id}: the router refused ({WorkSteps.firstLine err}): the host's configured route is used, recorded as default"
      return none
    pure (WorkSteps.routerAnswer out)

/-- Stop the item at a step whose gate named a kind (`WorkSteps.gate`); nothing when the run goes on. -/
def stopAt (c : Ctx) (made : Made) (st : WorkSetup.Step) (code : Nat) (line : Option String := none) : IO (Option UInt32) := (WorkEnd.gateEndFor c.item st code line).mapM (endWith c made)

/-- Run the worker: the interpreter of the plan `WorkSetup` states (`Step -> effect -> exit code -> WorkSetup.next`). Each step is an effect; its exit code goes through its gate in `LungSpec.WorkSteps`,
and a gate that names a kind ends the item with it. Which steps run, what each failure ends with and the paths and environments come from the spec. -/
def run (c : Ctx) : IO UInt32 := do
  let tStart ← nowMs
  let project := c.project
  let tool := WorkSteps.repoPath c.prof "lung"
  let foreign := WorkRun.isForeign project
  let own := WorkSteps.runsPrebuild foreign
  let checkTool := WorkSteps.runsTool foreign
  let supplied := WorkSteps.repoPath c.prof project
  let askCache := WorkSteps.runsCache foreign supplied
  let prep := WorkSteps.prepOf c.prof project
  let mut prebuildMs := 0
  let mut made : Made := { project }
  let mut x := WorkCalls.Setup.start foreign project tool prep
  -- the project, the tool, the clone
  if let some r ← stopAt c made WorkEnd.stepProject (WorkSteps.okCode (WorkItem.validProject project)) then return r
  -- the route at launch (flag `identities`, absent = off = today's launch): a refused address or identity starts nothing, writes no report and leaves the lease to lapse
  let route ← launchRoute c.prof c.item (← meshPath)
  if let some r ← refuseAt c made (LaunchRoute.stopLine c.id route) then return r
  if checkTool then
    if let some r ← stopAt c made WorkEnd.stepTool (← perform (WorkCalls.toolCall x)).1.toNat then return r
  let mut repo := supplied
  if askCache then
    -- the clone URL is the host profile's data (`LungSpec.RepoUrl`): a refusal ends the item like a clone that failed, saying which key is wrong
    match RepoUrl.ofProfile c.prof project with
    | .error r =>
      say c s!"repo-cache {project}: {RepoUrl.message r}"
      return ← endWith c made (WorkEnd.endUrlRefused c.item)
    | .ok url =>
      x := x.withUrl url
      let (code, out, err) ← perform (WorkCalls.cacheCall x)
      if let some r ← stopAt c made WorkEnd.stepCache code.toNat (some s!"repo-cache {project}: {trimmed err}") then return r
      repo := trimmed out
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
  let scratch := trimmed sOut
  made := { made with scratch }
  recordMade c made
  -- the worktree
  let mut work := ""
  if own then
    let (code, out, err) ← perform (WorkCalls.worktreeCall x)
    if let some r ← stopAt c made WorkEnd.stepWorktree code.toNat (some s!"worktree failed: {trimmed out} {trimmed err}") then return r
    work := WorkSteps.worktreePath out
    discard <| perform (WorkCalls.claimVarCall x)
  else
    work := WorkRun.foreignWork repo tid
    x := x.withWork work
    let (code, _, err) ← perform (WorkCalls.worktreeCall x)
    if let some r ← stopAt c made WorkEnd.stepWorktree code.toNat (some s!"worktree failed: {trimmed err}") then return r
  let toolDir := WorkRun.toolDir project work tool
  let base := trimmed (← perform (WorkCalls.headCall work)).2.1
  made := { made with work, base }
  x := x.withWork work
  recordMade c made
  say c s!"worktree {work} (project {project}, branch {branch}, base {WorkSteps.short base})"
  for d in ["home", "journals", "tmp"] do IO.FS.createDirAll s!"{scratch}/{d}"
  -- the project's toolchain on PATH (host profile tools.<project>)
  let xtools := WorkSteps.listOf c.prof "tools" project
  let xpath := WorkRun.toolPath xtools
  let xro := WorkRun.roPath xtools (WorkSteps.listOf c.prof "ro" project)
  let oldPath := (← IO.getEnv "PATH").getD ""
  let penv : Env := (WorkSteps.pathEnv xpath oldPath).toArray
  x := x.withEnv penv.toList (secondsOr c.prof "prep_s" 900) (secondsOr c.prof "build_s" 900)
  -- THE REPOSITORY'S OWN HOOK (`.land/land.d/prepare`), for ANY project that has it: outside the jail, harness time, before the profile's prep; its exit is no verdict (`WorkSetup.next_hook`, `WorkSteps.gate_hook`)
  if let some call := WorkCalls.hookCallIf x (← executable? s!"{work}/.land/land.d/prepare") then
    discard <| perform call
  -- PREP: the project's own setup, outside the jail, harness time
  if let some call := WorkCalls.prepCall x then
    let tp ← nowMs
    let (code, out, err) ← perform call
    IO.FS.writeFile s!"{scratch}/prep.log" (out ++ err)
    say c s!"prep: exit {code}"
    Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mGate "prep" ((← nowMs) - tp) code.toNat)
    if let some r ← stopAt c made WorkEnd.stepPrep code.toNat then return r
  -- PREBUILD: bring the worktree's build up to date with the targets the finish gate names, outside the jail
  if own then
    let (_, targets, _) ← perform (WorkCalls.targetsCall work)
    let ts := WorkRun.words (trimmed targets)
    x := x.withTargets ts
    if let some call := WorkCalls.buildCall x then
      let t0 ← nowMs
      let (code, out, err) ← perform call
      IO.FS.writeFile s!"{scratch}/build.log" (out ++ err)
      prebuildMs := (← nowMs) - t0
      say c s!"prebuild: {" ".intercalate ts}: exit {code} in {prebuildMs / 1000}s"
      Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mGate "prebuild" prebuildMs code.toNat)
      if let some r ← stopAt c made WorkEnd.stepBuild code.toNat then return r
  Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mPrepared ((← nowMs) - tStart))
  -- THE ROUTER, then the plan (Postgres ProviderProfile only; host-file model/classes path deleted)
  let answer ← askRouter c scratch
  let dbProfile ← match ← (if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath) with
    | .error e => pure (.error e)
    | .ok conn => Lung.ProviderConfig.readProjectProfile conn project
  let scopeNames ← match ProviderReaders.hostFactsOf c.prof with
    | .ok host => Lung.ScopePreflight.scopeNamesMapOf host
    | .error _ => pure (fun _ => none)
  let rr ← match WorkSteps.resolveForWork project c.prof answer dbProfile WorkRun.defaultObs scopeNames with
    | .error err =>
      say c s!"provider config failed for {c.id}: {err}"
      return ← endWith c made (WorkEnd.endNoPlan c.item)
    | .ok rr => pure rr
  let rte := rr.route
  let cls := some rr.cls
  say c s!"route {c.id}: class {rr.cls}, model {rte.model}{rte.reasoning.map (", reasoning " ++ ·) |>.getD ""}"
  let landCmd := WorkRun.landCmd (WorkSteps.landerOf c.prof project) (← executable? s!"{work}/.land/land-direct")
  let owall := secondsOr c.prof "orchestrate_wall_s" 21600
  let deadlineMs := WorkRun.deadlineMs (← nowMs) owall
  let journal := WorkRun.journalPath scratch tid
  let mesh ← meshPath
  let lungBin := (WorkSteps.strKey c.prof "lung_bin").getD ""
  let wall := toString (secondsOr c.prof "wall_s" 900)
  let facts := WorkSteps.factsOf tid mesh scratch work journal lungBin landCmd toolDir wall taken rte deadlineMs
  -- the agent's own LUNG_ and MOCK_ variables are stripped from its environment (`WorkLaunch.strip`), the harness seams set (`WorkLaunch.seams`)
  let (_, envOut, _) ← sh "env" #["-0"]
  let ambient := WorkRun.ambientNames envOut
  let delivery := WorkSteps.deliveryOf rr.resolved.binding
  let mut resolvedMembers := WorkSteps.agentEnvFor (some rr.resolved) c.prof cls project tid mesh scratch (some rte)
  let mut mintedBroker : Option (String × String × BrokerMint.MintedKey) := none
  if let some endpoint := WorkSteps.brokerEndpointOf rr.resolved.binding then
    let bearer := (← IO.getEnv "LUNG_BROKER_TOKEN").getD ""
    let req := WorkSteps.brokerMintReq project tid rr.resolved.allowanceId (WorkSteps.brokerLimitUsd c.prof cls) (deadlineMs / 1000)
    match ← Lung.ScopePreflight.mintKey endpoint bearer req (some owall) with
    | .ok (mk, secret) =>
      let credFile := WorkSteps.brokerCredFile scratch
      Lung.ScopePreflight.writeKeyFile credFile secret
      mintedBroker := some (endpoint, bearer, mk)
      resolvedMembers := WorkSteps.withCredFile credFile resolvedMembers
    | .error detail =>
      say c s!"broker mint failed for {c.id}: {detail}"
      return ← endWith c made (WorkEnd.endNoAccess c.item)
  let launchEnv := fun _ => WorkSteps.launchEnv delivery ambient scratch lungBin foreign repo xro xpath wall (LaunchRoute.withMembers route resolvedMembers ++ [("LUNG_PROVIDER", rr.resolved.kind)])
  match WorkPlan.planWith launchEnv c.item c.prof cls facts with
  | .error r =>
    say c s!"no plan for {c.id}: {repr r}"
    endWith c made (WorkEnd.endNoPlan c.item)
  | .ok plan =>
    IO.FS.writeFile s!"{scratch}/orch-spec.json" (plan.spec.compress ++ "\n")
    let lenv : Env := (WorkSteps.reviewEnv scratch c.home foreign).toArray
    let t1 ← nowMs
    let setupMs := t1 - tStart
    Lung.TelemetrySpool.emit c.spool TelemetryLifecycle.mStarted
    -- the orchestrator stays in this worker's session: the supervisor's group kill reaches it
    let child ← IO.Process.spawn { cmd := "timeout", args := #["--kill-after=60", toString owall, "lung-orchestrate", s!"{scratch}/orch-spec.json"], env := penv ++ lenv,
                                    stdin := .null, stdout := .piped, stderr := .piped }
    let errTask ← IO.asTask child.stderr.readToEnd
    let out ← child.stdout.readToEnd
    let code ← child.wait
    let err ← IO.ofExcept errTask.get
    IO.FS.writeFile s!"{scratch}/orch-report.json" out
    IO.FS.writeFile s!"{scratch}/orch.err" err
    let report := WorkRun.reportOf out
    let landed := WorkRun.landedOf report
    say c s!"ORCH {c.id}: exit {code} in {((← nowMs) - t1) / 1000}s, landed {landed}"
    if let some (ep, tok, mk) := mintedBroker then
      if let some rev := BrokerMint.endRevokes mk (WorkSteps.brokerRevokeReason landed code.toNat) then
        match ← Lung.ScopePreflight.revokeKey ep tok rev with
        | .ok () => pure ()
        | .error e => say c s!"broker revoke failed for {c.id}: {e}"
    -- the telemetry of the orchestration (`LungSpec.TelemetryLifecycle`): the journal's projection, then the end's own events
    Lung.TelemetrySpool.emitJournal c.spool rte.model t1 journal
    Lung.TelemetrySpool.emit c.spool (TelemetryLifecycle.mEnd report code.toNat)
    if landed then IO.FS.writeFile s!"{runDir c}/landed" "\n"
    made := { made with landed }
    let fusePico := WorkRun.fusePicoOf plan.spec
    let escOpt := WorkRun.escalationOf c.id project fusePico report
    if let some esc := escOpt then
      IO.FS.writeFile s!"{scratch}/escalation.json" (esc.toJson.compress ++ "\n")
      let vars := WorkRun.escalationAskVars c.id project ((TelemetryLifecycle.Cfg.ofProfile c.prof).map (·.tenant)) esc
      let askId := esc.askId.getD (WorkRun.hardcapAskId project c.id)
      match ← (if c.profPath.isEmpty then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile c.profPath) with
      | .error e => say c s!"escalation ask skipped for {c.id} (DB unreachable): {e}"
      | .ok conn =>
        match ← Lung.PoolQueue.run conn Spend.insertEscalationAskSql vars with
        | .error e => say c s!"escalation ask failed for {c.id}: {e.message}"
        | .ok _ => say c s!"escalation ask opened for {c.id}: {askId}"
    -- the stages (`PoolEvent.stagedReport`) and route (`PoolEvent.RouteInfo.into`): the trace is read before the scratch is destroyed, the report is written after the cleanup it times
    let trace ← readOpt (WorkRun.tracePath scratch)
    let tEnd ← nowMs
    finish c made
    let routeInfo := PoolEvent.RouteInfo.ofJson (WorkRun.routeInfoJson (some rr.cls) rte.reasoning (some rte.model))
    if let some r := WorkRun.preparedReport report escOpt then
      writeReport c (PoolEvent.RouteInfo.into (PoolEvent.stagedReport r setupMs prebuildMs ((← nowMs) - tEnd) trace) routeInfo)
    pure 0

/-- Load the host profile: when `LUNG_HOST_PROFILE` is set and non-empty, read that file;
otherwise load the host row from Postgres `lung.host_profiles` (fail closed if unreachable/missing). -/
def loadHostProfile : IO (Except String (Json × String)) := do
  match (← IO.getEnv "LUNG_HOST_PROFILE").filter (fun s => !s.isEmpty) with
  | some profPath =>
    let raw ← try IO.FS.readFile profPath catch _ => pure ""
    match WorkSteps.parseJson raw with
    | some prof => pure (.ok (prof, profPath))
    | none => pure (.error s!"{profPath} is not JSON")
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
                   project := WorkSteps.projectOf item, claimFile, reportFile,
                   spool := ← Lung.TelemetrySpool.open? prof id "worker" }
  run c

/-- `lung-work reap ID`: keep and destroy what a killed worker left. -/
def reap (id : String) : IO UInt32 := do
  let home := WorkRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  let (prof, profPath) ← match ← loadHostProfile with
    | .ok p => pure p
    | .error err => do IO.eprintln s!"lung-work: {err}"; return 2
  let c : Ctx := { prof, profPath, home, me := WorkSteps.meOf prof, id, item := Json.null, project := "", claimFile := "", reportFile := "" }
  finish c (← loadMade home id)
  pure 0

def main (args : List String) : IO UInt32 :=
  match WorkSteps.parseArgs args with
  | some none => runFromEnv
  | some (some id) => reap id
  | none => do IO.eprintln "usage: lung-work run | lung-work reap ID"; pure 2

end Lung.WorkMain