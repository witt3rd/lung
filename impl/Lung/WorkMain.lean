import Lean.Data.Json
import Std.Time
import LungSpec.WorkItem
import LungSpec.WorkProfile
import LungSpec.WorkBranch
import LungSpec.WorkSetup
import LungSpec.WorkPlan
import LungSpec.WorkLaunch
import LungSpec.WorkOutcome
import Lung.OrchestrateWorkspace

/-! # `lung-work`: the pool's supervised worker, as a program (decision 0043, slices 4 and 5)

The worker half of `pool/claim` (worker mode, `LUNG_CLAIM_WORKER`) prepares one claimed item and runs it: it resolves the project and its clone, picks the branch, makes the worktree, runs the host's prep and
prebuild, asks the router, assembles the agent's environment, prompt and the orchestrator's spec, runs `lung-orchestrate`, writes the typed report where the supervisor named it, keeps the evidence and destroys
what it made. Every DECISION in that sequence is a landed, proved function of `LungSpec` (`WorkItem`, `WorkProfile`, `WorkBranch`, `WorkSetup`, `WorkPlan`, `WorkEnv`, `WorkPrompt`, `WorkSpec`, `WorkLaunch`,
`WorkOutcome`); this module is the I/O that runs them: it reads files, runs processes and writes files, and decides nothing the spec decides (the branch, the steps and their order, the plan, the report's shape).

`lung-work run`: the worker (the environment is the supervisor's: `LUNG_CLAIM_FROM` the claim, `LUNG_REPORT_FILE` the report; the host profile is `LUNG_HOST_PROFILE` or `$LUNG_HOME/host.json`).
`lung-work reap ID`: what a worker that was killed left (its worktree, scratch, run record): the same keep-and-destroy as the end of a run, so one path serves both. -/
namespace Lung.WorkMain
open Lean LungSpec

abbrev Env := Array (String × Option String)

/-- A process, never an exception for a non-zero exit: its exit code, stdout and stderr. -/
def sh (cmd : String) (args : Array String) (cwd : Option String := none) (env : Env := #[]) : IO (UInt32 × String × String) :=
  Lung.OrchestrateWorkspace.exec cmd args cwd env

def trimmed (s : String) : String := s.trimAscii.toString

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

def exists? (p : String) : IO Bool := System.FilePath.pathExists p

def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

/-- A file's text without its newline, or empty. -/
def readLine (p : String) : IO String := do pure (trimmed ((← readOpt p).getD ""))

/-- Is the path an executable file? (`test -x`) -/
def executable? (p : String) : IO Bool := do pure ((← sh "test" #["-x", p]).1 == 0)

/-! ## The host profile and the claim, as JSON values -/

def key (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

def strKey (j : Json) (k : String) : Option String := (key j k).bind (·.getStr?.toOption)

def natKey (j : Json) (k : String) : Option Nat := (key j k).bind (·.getNat?.toOption)

/-- A seconds setting of the host profile that guards the machine from a hung process (docs/limits.md): the profile's own value, else the one the shell has always used. -/
def secondsOr (j : Json) (k : String) (dflt : Nat) : Nat := (natKey j k).getD dflt

/-- `.<obj>.<project>` of the profile: a list of strings. -/
def listOf (prof : Json) (obj project : String) : List String :=
  match (key prof obj).bind (fun o => key o project) with
  | some (Json.arr a) => a.toList.filterMap (·.getStr?.toOption)
  | _ => []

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

def say (c : Ctx) (msg : String) : IO Unit := do
  let (_, ts, _) ← sh "date" #["-u", "+%FT%TZ"]
  IO.eprintln s!"{trimmed ts} {c.me}: {msg}"

/-- The run record the claim made for this item: `runs/<id>/`. -/
def runDir (c : Ctx) : String := s!"{c.home}/runs/{c.id}"

def keepRoot (c : Ctx) : IO String := do pure ((← IO.getEnv "LUNG_KEEP_RUN").getD s!"{c.home}/kept")

/-! ## Reporting: the one typed report of this delivery -/

/-- Write a report where the supervisor named it, atomically (a missing file is the supervisor's `workerGone`). -/
def writeReport (c : Ctx) (j : Json) : IO Unit := do
  let tmp := c.reportFile ++ ".tmp"
  IO.FS.writeFile tmp (j.compress ++ "\n")
  IO.FS.rename tmp c.reportFile

/-- A word of the pool's own as the report (`WorkOutcome.poolEnd`, proved). -/
def poolEnd (kind : String) : Json := WorkOutcome.poolEnd kind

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
  for f in ["change.patch", "agent.out", "summary.json", "land.log", "review.json", "orch-spec.json", "orch-report.json", "orch.err", "trace.jsonl"] do
    if ← exists? s!"{scratch}/{f}" then discard <| sh "cp" #["-a", s!"{scratch}/{f}", dest]
  if ← exists? s!"{scratch}/journals" then
    discard <| sh "rm" #["-rf", "--", s!"{dest}/journals"]
    discard <| sh "cp" #["-a", s!"{scratch}/journals", dest]

/-- The default evidence directory keeps its newest 60 runs (disk, docs/limits.md); a chosen one is never pruned. -/
def pruneKept (keep runId : String) : IO Unit := do
  let entries ← (try (← System.FilePath.readDir keep).toList.mapM (fun e => do
      let md ← e.path.metadata; pure (some (md.modified.sec, e.path.toString))) catch _ => pure [])
  let dirs := (entries.filterMap id).toArray.qsort (fun a b => a.1 > b.1)
  for (_, p) in dirs.toList.drop 60 do
    unless p == s!"{keep}/{runId}" do discard <| sh "rm" #["-rf", "--", p]

/-- Keep the evidence and destroy what the run made: the worktree (and `change.patch`, made from it first), the scratch and the run record. Idempotent. -/
def finish (c : Ctx) (m : Made) : IO Unit := do
  let keep ← keepRoot c
  let ws : Lung.OrchestrateWorkspace.Workspace := { repo := m.repo, path := m.work, branch := m.branch, scratch := m.scratch, base := m.base }
  if !m.work.isEmpty && !m.base.isEmpty && (← exists? m.work) then Lung.OrchestrateWorkspace.keepPatch ws
  unless keep == "off" || m.scratch.isEmpty do
    keepEvidence keep c.id m.scratch
    if keep == s!"{c.home}/kept" then pruneKept keep c.id
  unless m.repo.isEmpty do
    if m.project == "lung" then
      discard <| sh "scripts/wt" #["config", "state", "vars", "clear", "claim", "--branch", m.branch] (some m.repo)
      discard <| sh "scripts/wt" #["remove", m.branch, "--force", "--foreground"] (some m.repo)
    unless m.work.isEmpty do discard <| sh "git" #["-C", m.repo, "worktree", "remove", "--force", m.work]
    discard <| sh "git" #["-C", m.repo, "worktree", "prune"]
    if m.landed && m.project != "lung" then discard <| sh "git" #["-C", m.repo, "branch", "-D", m.branch]
    discard <| sh "rmdir" #[m.repo ++ ".wt"]
  unless m.scratch.isEmpty do discard <| sh "rm" #["-rf", "--", m.scratch]
  discard <| sh "rm" #["-rf", "--", runDir c]

/-! ## The steps -/

/-- Stop the item with a word of the pool's own and clean up what exists. -/
def endWith (c : Ctx) (m : Made) (kind : String) : IO UInt32 := do
  say c s!"{c.id}: ended by the pool: {kind}"
  writeReport c (poolEnd kind)
  finish c m
  pure 0

/-- The router's line, or nothing: a non-zero exit is a refusal and the host's configured route stands (decision 0030). -/
def askRouter (c : Ctx) (scratch : String) : IO (Option Json) := do
  let file := s!"{scratch}/route.item.json"
  let intent := (strKey c.item "intent").getD ""
  let opt (k : String) : Json := (key c.item k).getD Json.null
  IO.FS.writeFile file (Json.mkObj [("intent", intent), ("route_class", opt "route_class"), ("route_reasoning", opt "route_reasoning")]).compress
  let lungBin := (strKey c.prof "lung_bin").getD ""
  let (code, out, err) ← sh "doppler" #["run", "-p", "fleet", "-c", "dev_work", "--", lungBin, "route", file] none
    #[("LUNG_MODEL", none), ("LUNG_REASONING", none), ("LUNG_HOST_PROFILE", some c.profPath)]
  if code != 0 then
    say c s!"route {c.id}: the router refused ({trimmed (err.splitOn "\n").head!}): the host's configured route is used, recorded as default"
    return none
  match Json.parse (trimmed out) with
  | .ok j@(Json.obj _) => pure (some j)
  | _ => pure none

/-- The router's answer as the agent's route (`WorkEnv.Route`), and the class it chose: the profile's own model with no class when the router did not answer. -/
def routeOf (c : Ctx) (answer : Option Json) : WorkEnv.Route × Option String :=
  let model := (answer.bind (strKey · "model")).getD ""
  if model.isEmpty then
    ({ model := (strKey c.prof "model").getD "", reasoning := (key c.prof "agent_env").bind (strKey · "LUNG_REASONING") |>.filter (!·.isEmpty), cache := none }, none)
  else
    let cls := (answer.bind (strKey · "class")).filter (!·.isEmpty)
    let cache := cls.bind (fun k => (key c.prof "classes").bind (fun cs => key cs k) |>.bind (strKey · "cache"))
    ({ model, reasoning := (answer.bind (strKey · "reasoning")).filter (!·.isEmpty), cache }, cls)

/-- Run the worker. -/
def run (c : Ctx) : IO UInt32 := do
  let project := c.project
  let tool := (key c.prof "repos").bind (strKey · "lung") |>.getD ""
  let foreign := project != "lung"
  let given := ((key c.prof "repos").bind (strKey · project)).getD ""
  let prep := (key c.prof "prep").bind (strKey · project)
  let mut made : Made := { project }
  let step := fun (s : WorkSetup.Step) (code : Nat) => WorkSetup.next s code
  -- the project, the tool, the clone
  if let .blocked k := step .project (if WorkItem.validProject project then 0 else 1) then return ← endWith c made k
  if foreign then
    if let .blocked k := step .tool (← do pure (if (← executable? s!"{tool}/scripts/task") then 0 else 1)) then return ← endWith c made k
  let mut repo := given
  if foreign && repo.isEmpty then
    let (code, out, err) ← sh s!"{tool}/pool/repo-cache" #[project]
    if let .blocked k := step .cache code.toNat then say c s!"repo-cache {project}: {trimmed err}"; return ← endWith c made k
    repo := trimmed out
  if let .blocked k := step .repo (if repo.isEmpty then 1 else 0) then return ← endWith c made k
  made := { made with repo }
  recordMade c made
  discard <| sh "timeout" #["60", "git", "-C", repo, "fetch", "-q", "origin", "main"]
  -- the branch: the first free name (WorkBranch)
  let (_, refs, _) ← sh "git" #["-C", repo, "for-each-ref", "--format=%(refname:short)", "refs/heads/"]
  let taken := (refs.splitOn "\n").filter (!·.isEmpty)
  let branch := WorkPlan.branchOf taken c.id
  let tid := (branch.drop "agent/".length).toString
  made := { made with branch }
  -- the scratch: everything the run creates lives here or in the worktree
  let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"
  let (_, sOut, _) ← sh "mktemp" #["-d", s!"{tmp}/lung-run.XXXXXX"]
  let scratch := trimmed sOut
  made := { made with scratch }
  recordMade c made
  -- the worktree
  let mut work := ""
  let mut toolDir := ""
  if !foreign then
    let (code, out, err) ← sh "scripts/wt" #["switch", "-c", branch, "--base", "origin/main", "--no-cd", "--yes", "--format", "json"] (some repo)
    if let .blocked k := step .worktree code.toNat then say c s!"worktree failed: {trimmed out} {trimmed err}"; return ← endWith c made k
    work := ((Json.parse out).toOption.bind (strKey · "path")).getD ""
    toolDir := work
    discard <| sh "scripts/wt" #["config", "state", "vars", "set", s!"claim={c.id}", "--branch", branch] (some repo)
  else
    work := s!"{repo}.wt/agent-{tid}"
    let (code, _, err) ← sh "git" #["-C", repo, "worktree", "add", "-q", work, "-b", branch, "origin/main"]
    if let .blocked k := step .worktree code.toNat then say c s!"worktree failed: {trimmed err}"; return ← endWith c made k
    toolDir := tool
  let base := trimmed (← sh "git" #["-C", work, "rev-parse", "HEAD"]).2.1
  made := { made with work, base }
  recordMade c made
  say c s!"worktree {work} (project {project}, branch {branch}, base {base.take 9})"
  for d in ["home", "journals", "tmp"] do IO.FS.createDirAll s!"{scratch}/{d}"
  -- the project's toolchain on PATH (host profile tools.<project>)
  let xtools := listOf c.prof "tools" project
  let xpath := ":".intercalate (xtools.map (· ++ "/bin"))
  let xro := ":".intercalate (xtools ++ listOf c.prof "ro" project)
  let oldPath := (← IO.getEnv "PATH").getD ""
  let penv : Env := if xpath.isEmpty then #[] else #[("PATH", some s!"{xpath}:{oldPath}")]
  -- PREP: the project's own setup, outside the jail, harness time
  if let some pcmd := prep then
    let (code, out, err) ← sh "timeout" #["--foreground", toString (secondsOr c.prof "prep_s" 900), "bash", "-c", pcmd] (some work) penv
    IO.FS.writeFile s!"{scratch}/prep.log" (out ++ err)
    say c s!"prep: exit {code}"
    if let .blocked k := step .prep code.toNat then return ← endWith c made k
  -- PREBUILD: bring the worktree's build up to date with the targets the finish gate names, outside the jail
  if !foreign then
    if ← executable? s!"{work}/.land/land.d/prepare" then discard <| sh "./.land/land.d/prepare" #[] (some work) penv
    let (_, targets, _) ← sh "python3" #["-c", "import importlib.util as u, sys\ns = u.spec_from_file_location('g', sys.argv[1] + '/scripts/gate-finish.py'); m = u.module_from_spec(s); s.loader.exec_module(m); print(*m.BUILD)", work]
    let ts := (trimmed targets).splitOn " " |>.filter (!·.isEmpty)
    unless ts.isEmpty do
      let t0 ← nowMs
      let (code, out, err) ← sh "timeout" (#["--foreground", toString (secondsOr c.prof "build_s" 900), "mise", "exec", "--"] ++ ts.toArray) (some work) penv
      IO.FS.writeFile s!"{scratch}/build.log" (out ++ err)
      say c s!"prebuild: {" ".intercalate ts}: exit {code} in {(← nowMs) - t0 |>.div 1000}s"
      if let .blocked k := step .build code.toNat then return ← endWith c made k
  -- THE ROUTER, then the plan
  let answer ← askRouter c scratch
  let (route, cls) := routeOf c answer
  say c s!"route {c.id}: class {cls.getD "-"}, model {route.model}{route.reasoning.map (", reasoning " ++ ·) |>.getD ""}"
  let landCmd ← do
    match (key c.prof "landers").bind (strKey · project) with
    | some l => pure l
    | none => pure (if (← executable? s!"{work}/.land/land-direct") then ".land/land-direct" else "scripts/land-direct")
  let owall := secondsOr c.prof "orchestrate_wall_s" 21600
  let deadlineMs := (← nowMs) + owall * 1000
  let journal := s!"{scratch}/journals/task-{tid}.journal"
  let mesh := (← IO.getEnv "LUNG_MESH").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung/mesh.json"
  let lungBin := (strKey c.prof "lung_bin").getD ""
  let wall := toString (secondsOr c.prof "wall_s" 900)
  let facts : WorkPlan.Facts :=
    { taskId := tid, host := mesh, scratch, workdir := work, journal, lungBin, landCmd, agentCommand := WorkLaunch.agentCommand toolDir wall, agentCwd := toolDir, taken,
      session := true, route := some route, deadlineMs }
  -- the agent's own LUNG_ and MOCK_ variables are stripped from its environment (`WorkLaunch.strip`), the harness seams set (`WorkLaunch.seams`)
  let (_, envOut, _) ← sh "env" #["-0"]
  let ambient := (envOut.splitOn "\x00").filterMap (fun kv => (kv.splitOn "=").head?.filter (!·.isEmpty))
  let launchEnv := fun (members : List (String × String)) =>
    WorkLaunch.envList ambient true
      { scratch, lungBin, members, repo := if foreign then some repo else none, ro := if xro.isEmpty then none else some xro, path := if xpath.isEmpty then none else some xpath, wall }
  match WorkPlan.planWith launchEnv c.item c.prof cls facts with
  | .error r =>
    say c s!"no plan for {c.id}: {repr r}"
    return ← endWith c made "badItem"
  | .ok plan =>
    let spec := plan.spec
    IO.FS.writeFile s!"{scratch}/orch-spec.json" (spec.compress ++ "\n")
    let rvout := s!"{scratch}/review.json"
    let lenv : Env := #[("LUNG_REVIEW_ENFORCE", none), ("LAND_DEADLINE", some "3600"), ("LAND_ATTEMPTS", some "30"), ("LUNG_REVIEW_OUT", some rvout)]
      ++ (if foreign then #[("MISE_TRUSTED_CONFIG_PATHS", some s!"{c.home}/repos")] else #[])
    let t1 ← nowMs
    -- the orchestrator stays in this worker's session: the supervisor's group kill reaches it
    let child ← IO.Process.spawn { cmd := "timeout", args := #["--kill-after=60", toString owall, "lung-orchestrate", s!"{scratch}/orch-spec.json"], env := penv ++ lenv,
                                    stdin := .null, stdout := .piped, stderr := .piped }
    let errTask ← IO.asTask child.stderr.readToEnd
    let out ← child.stdout.readToEnd
    let code ← child.wait
    let err ← IO.ofExcept errTask.get
    IO.FS.writeFile s!"{scratch}/orch-report.json" out
    IO.FS.writeFile s!"{scratch}/orch.err" err
    let rep := (out.splitOn "\n").filter (!·.isEmpty) |>.getLast?
    let report := rep.bind (fun l => (Json.parse l).toOption)
    let landed := (report.bind (key · "landed")).isSome
    say c s!"ORCH {c.id}: exit {code} in {((← nowMs) - t1) / 1000}s, landed {landed}"
    if landed then IO.FS.writeFile s!"{runDir c}/landed" "\n"
    made := { made with landed }
    if let some r := report then if let .obj _ := r then writeReport c r
    finish c made
    pure 0

/-- Read the claim and the host profile, then run. -/
def runFromEnv : IO UInt32 := do
  let home := (← IO.getEnv "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let profPath := (← IO.getEnv "LUNG_HOST_PROFILE").getD s!"{home}/host.json"
  let some claimFile ← IO.getEnv "LUNG_CLAIM_FROM" | do IO.eprintln "lung-work: LUNG_CLAIM_FROM is not set"; pure 2
  let some reportFile ← IO.getEnv "LUNG_REPORT_FILE" | do IO.eprintln "lung-work: LUNG_REPORT_FILE is not set"; pure 2
  let .ok prof := Json.parse (← IO.FS.readFile profPath) | do IO.eprintln s!"lung-work: {profPath} is not JSON"; pure 2
  let .ok claim := Json.parse (← IO.FS.readFile claimFile) | do IO.eprintln s!"lung-work: {claimFile} is not JSON"; pure 2
  let id := (strKey claim "claimed").getD ""
  let item := (key claim "body").getD Json.null
  let c : Ctx := { prof, profPath, home, me := (strKey prof "id").getD "?", id, item, project := (strKey item "project").getD "bad", claimFile, reportFile }
  run c

/-- `lung-work reap ID`: keep and destroy what a killed worker left. -/
def reap (id : String) : IO UInt32 := do
  let home := (← IO.getEnv "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let profPath := (← IO.getEnv "LUNG_HOST_PROFILE").getD s!"{home}/host.json"
  let .ok prof := Json.parse (← IO.FS.readFile profPath) | do IO.eprintln s!"lung-work: {profPath} is not JSON"; pure 2
  let c : Ctx := { prof, profPath, home, me := (strKey prof "id").getD "?", id, item := Json.null, project := "", claimFile := "", reportFile := "" }
  finish c (← loadMade home id)
  pure 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["run"] => runFromEnv
  | ["reap", id] => reap id
  | _ => do IO.eprintln "usage: lung-work run | lung-work reap ID"; pure 2

end Lung.WorkMain
