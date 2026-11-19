import Lean.Data.Json
import LungSpec.WorkSetup
import LungSpec.WorkRun
import LungSpec.WorkPlan
import LungSpec.WorkLaunch
import LungSpec.WorkItem
/-! # WorkSteps: what `lung-work` asks of the spec between its effects (decision 0043, slice 5; decision 0047, second pass)

`Lung.WorkMain.run` is an interpreter of a plan: each setup step is an effect (a process, a file), its exit code goes through the spec, and the spec says what comes next. This module is the part of
that plan that is not an effect, as total functions with theorems and a witness beside each:

1. **The gates** (`gate`, `gProject` .. `gBuild`, `gHook`, `okCode`, `foundCode`): the step's exit code to the typed end of the item, `WorkSetup.next` read as "blocked with this kind, or go on".
   Theorems: `gate_zero`, `gate_nonzero`, `gate_hook`, `gate_iff`, `gate_kinds`, `gate_ok`, `okCode_zero_iff`, `foundCode_zero_iff`.
2. **Which steps run** (`runsTool`, `runsCache`, `runsHook`, `runsPrebuild`, `cfgOf`): the conditions of `WorkSetup.steps`, as the questions the interpreter asks. Theorems: `runsTool_iff`, `runsCache_iff`,
   `runsHook_iff` (the repository's own prepare hook runs for ANY project that has it), `runsHook_foreign`, `runsPrebuild_iff`.
3. **What the host profile and the claim say** (`strKey`, `natKey`, `listOf`, `repoPath`, `prepOf`, `landerOf`, `hostOf`, `answerOf`, `routeFor`): each a reading of a JSON value. Theorems: `strKey_missing`, `listOf_arr`, `routeFor_unanswered`.
4. **What the commands printed** (`takenOf`, `worktreePath`, `short`, `firstLine`, `routerAnswer`, `routerFile`): the branch names a repository has, the worktree a switch made, a short sha, the router's
   answer. Theorems: `mem_takenOf`, `short_length`, `routerAnswer_obj`.
5. **The orchestrator's launch** (`launchEnv`, `reviewEnv`, `factsOf`): the agent's environment, the orchestrator's own, and the plan's facts. Theorems: `launchEnv_foreign`, `launchEnv_own`,
   `reviewEnv_foreign`, `reviewEnv_own`, `factsOf_agentCommand`.
6. **The command line** (`parseArgs`): `run`, `reap ID` or the usage line. Theorems: `parseArgs_run`, `parseArgs_reap`, `parseArgs_other`.
8. **The end of a run as acts** (`Proc`, `endAct`, `endActs`, `endIn`, `projectGate`). Theorems: `endAct_patch`, `endAct_evidence`, `endAct_prune`, `endActs_last`, `endAct_branchDelete`, `endAct_wtRemove`, `endIn_hasWork`, `projectGate_valid`, `projectGate_invalid`.
7. **Reading the files, and the child's `PATH`** (`parseJson`, `projectOf`, `meOf`, `claimOf`, `pathEnv`). Theorems: `pathEnv_none`, `pathEnv_some`.

Not proved: that the real commands exit with the codes and print what these functions read (that is `scripts/test_work.sh`, which runs the real tools). -/
namespace LungSpec.WorkSteps
open Lean

/-! ## 1. The gates -/

/-- **A step's gate**: the kind the item ends with when the step failed, nothing when the run goes on (`WorkSetup.next`, read as blocked or not). -/
def gate (s : WorkSetup.Step) (code : Nat) : Option String :=
  match WorkSetup.next s code with
  | .blocked k => some k
  | _ => none

/-- **A success goes on.** -/
theorem gate_zero (s : WorkSetup.Step) : gate s 0 = none := by
  cases s <;> simp [gate, WorkSetup.next, WorkSetup.succ]

/-- **A failure ends the item with the step's own kind.** -/
theorem gate_nonzero (s : WorkSetup.Step) (c : Nat) (h : c ≠ 0) (hs : s ≠ .hook) : gate s c = some (WorkSetup.failKind s) := by
  simp [gate, WorkSetup.next_nonzero s c h hs]

/-- **The repository's own hook never ends the item**: at any exit code the gate goes on (the gate that follows says what could not run). -/
theorem gate_hook (c : Nat) : gate .hook c = none := by
  simp [gate, WorkSetup.next_hook]

/-- **The gate is `next` blocked**: it names a kind exactly when `WorkSetup.next` is blocked with it. -/
theorem gate_iff (s : WorkSetup.Step) (c : Nat) (k : String) : gate s c = some k ↔ WorkSetup.next s c = .blocked k := by
  unfold gate
  cases h : WorkSetup.next s c <;> simp

/-- The eight steps' gates. -/
def gProject (code : Nat) : Option String := gate .project code
def gTool (code : Nat) : Option String := gate .tool code
def gCache (code : Nat) : Option String := gate .cache code
def gRepo (code : Nat) : Option String := gate .repo code
def gWorktree (code : Nat) : Option String := gate .worktree code
def gHook (code : Nat) : Option String := gate .hook code
def gPrep (code : Nat) : Option String := gate .prep code
def gBuild (code : Nat) : Option String := gate .build code

/-- **The kinds each step ends the item with**, as the claim's table says (`tool` and `repo` share one). -/
theorem gate_kinds : gProject 1 = some "badProject" ∧ gTool 1 = some "noRepoForProject" ∧ gCache 1 = some "repoUnreadable" ∧
    gRepo 1 = some "noRepoForProject" ∧ gWorktree 1 = some "worktreeFailed" ∧ gHook 1 = none ∧ gPrep 1 = some "prepFailed" ∧ gBuild 1 = some "buildFailed" := by decide

/-- **An exit of 0 goes on at every step.** -/
theorem gate_ok : gProject 0 = none ∧ gTool 0 = none ∧ gCache 0 = none ∧ gRepo 0 = none ∧ gWorktree 0 = none ∧ gHook 0 = none ∧ gPrep 0 = none ∧ gBuild 0 = none := by decide

/-- The exit code of a check that holds (0) or does not (1): `test -x`, a valid project name. -/
def okCode (ok : Bool) : Nat := if ok then 0 else 1

/-- The exit code of a value that must not be empty (`[ -z "$repo" ]` is a refusal). -/
def foundCode (s : String) : Nat := okCode (!s.isEmpty)

theorem okCode_zero_iff (b : Bool) : okCode b = 0 ↔ b = true := by
  cases b <;> simp [okCode]

theorem foundCode_zero_iff (s : String) : foundCode s = 0 ↔ s.isEmpty = false := by
  unfold foundCode
  rw [okCode_zero_iff]
  simp

/-- Non-vacuity: a bad project name stops at `project`; an empty repository stops at `repo`; a found one goes on. -/
example : gProject (okCode false) = some "badProject" ∧ gRepo (foundCode "") = some "noRepoForProject" ∧ gRepo (foundCode "/r") = none := by decide

/-! ## 2. Which steps run -/

/-- Is the tool checkout checked (`scripts/task` executable)? Only for a foreign project. -/
def runsTool (foreign : Bool) : Bool := foreign

/-- Is `repo-cache` asked? Only for a foreign project with no clone in the profile. -/
def runsCache (foreign : Bool) (supplied : String) : Bool := foreign && supplied.isEmpty

/-- Is the prebuild run? Only for the tool's own project (a foreign project's targets are empty). -/
def runsPrebuild (foreign : Bool) : Bool := !foreign

/-- Is the repository's own prepare hook run? When the worktree has it (an executable `.land/land.d/prepare`, the interpreter's `executable?`), whatever the project. -/
def runsHook (hasHook : Bool) : Bool := hasHook

/-- The claim's conditions for a foreign flag, the profile's clone path, a prep command, the worker being real, prebuild targets and the worktree's own hook. -/
def cfgOf (foreign : Bool) (supplied : String) (hasPrep workerReal hasTargets hasHook : Bool) : WorkSetup.Cfg :=
  ⟨foreign, !supplied.isEmpty, hasPrep, workerReal, hasTargets, hasHook⟩

/-- **The tool is checked exactly when `WorkSetup.steps` has the `tool` step.** -/
theorem runsTool_iff (cfg : WorkSetup.Cfg) : WorkSetup.Step.tool ∈ WorkSetup.steps cfg ↔ runsTool cfg.foreign = true := by
  obtain ⟨a, b, c, d, e, f⟩ := cfg
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- **`repo-cache` is asked exactly when `WorkSetup.steps` has the `cache` step.** -/
theorem runsCache_iff (foreign : Bool) (supplied : String) (p w t k : Bool) :
    WorkSetup.Step.cache ∈ WorkSetup.steps (cfgOf foreign supplied p w t k) ↔ runsCache foreign supplied = true := by
  cases foreign <;> cases h : supplied.isEmpty <;> cases p <;> cases w <;> cases t <;> cases k <;> simp [WorkSetup.steps, cfgOf, runsCache, h]

/-- **A prebuild runs only where `WorkSetup.steps` has the `build` step, and then for a project of this tree.** -/
theorem runsPrebuild_iff (cfg : WorkSetup.Cfg) : WorkSetup.Step.build ∈ WorkSetup.steps cfg ↔ (cfg.workerReal && cfg.hasTargets && runsPrebuild cfg.foreign) = true := by
  obtain ⟨a, b, c, d, e, f⟩ := cfg
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- **The repository's own hook runs exactly when `WorkSetup.steps` has the `hook` step**, for any project. -/
theorem runsHook_iff (cfg : WorkSetup.Cfg) : WorkSetup.Step.hook ∈ WorkSetup.steps cfg ↔ runsHook cfg.hasHook = true := by
  obtain ⟨a, b, c, d, e, f⟩ := cfg
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- **A foreign project with a hook runs it, and one without runs nothing more than before.** -/
theorem runsHook_foreign (supplied : String) (p w t : Bool) :
    WorkSetup.Step.hook ∈ WorkSetup.steps (cfgOf true supplied p w t true) ∧ WorkSetup.Step.hook ∉ WorkSetup.steps (cfgOf true supplied p w t false) := by
  cases h : supplied.isEmpty <;> cases p <;> cases w <;> cases t <;> simp [WorkSetup.steps, cfgOf, h]

/-- Non-vacuity: a foreign project with no clone asks the cache; the tool's own project runs the prebuild. -/
example : runsCache true "" = true ∧ runsCache true "/r" = false ∧ runsCache false "" = false ∧ runsTool true = true ∧ runsPrebuild false = true ∧ runsHook true = true ∧ runsHook false = false := by decide

/-! ## 3. What the host profile and the claim say -/

/-- A string member of a JSON object (a missing, `null` or non-string member is none). -/
def strKey (j : Json) (k : String) : Option String := (WorkRun.member j k).bind (·.getStr?.toOption)

/-- A natural-number member of a JSON object. -/
def natKey (j : Json) (k : String) : Option Nat := (WorkRun.member j k).bind (·.getNat?.toOption)

/-- Non-vacuity of `strKey`: a string member is read. -/
example : strKey (Json.mkObj [("k", Json.str "v")]) "k" = some "v" := by decide

theorem strKey_missing (j : Json) (k : String) (h : WorkRun.member j k = none) : strKey j k = none := by
  simp [strKey, h]

/-- `.<obj>.<project>` of the profile: a list of strings (anything else is the empty list). -/
def listOf (prof : Json) (obj project : String) : List String :=
  match (WorkRun.member prof obj).bind (fun o => WorkRun.member o project) with
  | some (Json.arr a) => a.toList.filterMap (·.getStr?.toOption)
  | _ => []

theorem listOf_arr (a : Array Json) (prof : Json) (obj project : String) (h : (WorkRun.member prof obj).bind (fun o => WorkRun.member o project) = some (Json.arr a)) :
    listOf prof obj project = a.toList.filterMap (·.getStr?.toOption) := by
  simp [listOf, h]

/-- The clone the profile maps a project to (empty when it names none). -/
def repoPath (prof : Json) (project : String) : String := ((WorkRun.member prof "repos").bind (strKey · project)).getD ""

/-- The project's prep command, when the profile has one. -/
def prepOf (prof : Json) (project : String) : Option String := (WorkRun.member prof "prep").bind (strKey · project)

/-- The project's lander command, when the profile names one. -/
def landerOf (prof : Json) (project : String) : Option String := (WorkRun.member prof "landers").bind (strKey · project)

/-- The cache word of a class of the profile. -/
def classCache (prof : Json) (k : String) : Option String :=
  (WorkRun.member prof "classes").bind (fun cs => WorkRun.member cs k) |>.bind (strKey · "cache")

/-- What the profile says of the route: its model and its `agent_env.LUNG_REASONING`. -/
def hostOf (prof : Json) : WorkRun.Host :=
  { model := (strKey prof "model").getD "", reasoning := (WorkRun.member prof "agent_env").bind (strKey · "LUNG_REASONING") }

/-- The router's answer, field by field. -/
def answerOf (a : Option Json) : WorkRun.Answer :=
  { model := a.bind (strKey · "model"), cls := a.bind (strKey · "class"), reasoning := a.bind (strKey · "reasoning") }

/-- **The agent's route and the class the router chose** (`WorkRun.routeOf`, read from the profile and the answer). -/
def routeFor (prof : Json) (a : Option Json) : WorkEnv.Route × Option String :=
  WorkRun.routeOf (hostOf prof) (classCache prof) (answerOf a)

/-- **No answer is the host's route and no class.** -/
theorem routeFor_unanswered (prof : Json) : (routeFor prof none).2 = none := by
  simp [routeFor, answerOf, WorkRun.routeOf, WorkRun.keepNonEmpty]

/-- Non-vacuity: a profile with a clone for `proj`, and a router that did not answer. -/
example : repoPath (Json.mkObj [("repos", Json.mkObj [("proj", Json.str "/c")])]) "proj" = "/c" ∧ repoPath (Json.mkObj []) "proj" = "" := by decide

example : listOf (Json.mkObj [("tools", Json.mkObj [("p", Json.arr #[Json.str "/a", Json.str "/b"])])]) "tools" "p" = ["/a", "/b"] := by decide

example : (routeFor (Json.mkObj [("model", Json.str "m")]) none).1.model = "m" := by decide

/-! ## 4. What the commands printed -/

/-- Trim ASCII whitespace at both ends. -/
def trim (s : String) : String := s.trimAscii.toString

/-- **The branch names a repository has**: the non-empty lines of `git for-each-ref`. -/
def takenOf (refs : String) : List String := (WorkRun.splitOnC '\n' refs).filter (fun x => !x.isEmpty)

theorem mem_takenOf (refs x : String) (h : x ∈ takenOf refs) : x.isEmpty = false := by
  unfold takenOf at h
  simpa using (List.mem_filter.1 h).2

example : takenOf "main\nagent/a\n" = ["main", "agent/a"] := by decide

/-- **The worktree a `scripts/wt switch --format json` made**: the `path` of what it printed (empty when it printed none). -/
def worktreePath (out : String) : String := ((Json.parse out).toOption.bind (strKey · "path")).getD ""

/-- The first characters of a sha, for the log line. -/
def short (sha : String) : String := String.ofList (sha.toList.take 9)

theorem short_length (sha : String) : (short sha).length ≤ 9 := by
  unfold short
  simp [String.length]
  omega

example : short "0123456789abcdef" = "012345678" := by decide

/-- The first line of a text, trimmed. -/
def firstLine (s : String) : String := trim ((WorkRun.splitOnC '\n' s).head?.getD "")

/-- **The router's answer**: what it printed, when that is a JSON object. -/
def routerAnswer (out : String) : Option Json := ((Json.parse (trim out)).toOption).filter WorkRun.isObj

theorem routerAnswer_obj (out : String) (j : Json) (h : routerAnswer out = some j) : WorkRun.isObj j = true := by
  unfold routerAnswer at h
  cases hp : (Json.parse (trim out)).toOption with
  | none => rw [hp] at h; simp at h
  | some x =>
    rw [hp] at h
    simp only [Option.filter] at h
    split at h <;> simp_all

/-- **What the router is asked**: the item's intent and its route class and reasoning (null when absent). -/
def routerFile (item : Json) : Json :=
  Json.mkObj [("intent", Json.str ((strKey item "intent").getD "")), ("route_class", (WorkRun.member item "route_class").getD Json.null),
              ("route_reasoning", (WorkRun.member item "route_reasoning").getD Json.null)]

/-! ## 5. The orchestrator's launch -/

/-- **The agent's environment** (`WorkLaunch.envList`) for this run: the foreign project's clone is a seam, the toolchain's read-only list and `PATH` only when non-empty. -/
def launchEnv (ambient : List String) (scratch lungBin : String) (foreign : Bool) (repo xro xpath wall : String) (members : List (String × String)) :
    List (String × Option String) :=
  WorkLaunch.envList ambient true
    { scratch, lungBin, members, repo := if foreign then some repo else none, ro := WorkRun.nonEmpty xro, path := WorkRun.nonEmpty xpath, wall }

/-- **A foreign project's clone is a seam of the agent's environment.** -/
theorem launchEnv_foreign (ambient : List String) (scratch lungBin repo xro xpath wall : String) (members : List (String × String)) :
    launchEnv ambient scratch lungBin true repo xro xpath wall members =
      WorkLaunch.envList ambient true { scratch, lungBin, members, repo := some repo, ro := WorkRun.nonEmpty xro, path := WorkRun.nonEmpty xpath, wall } := rfl

/-- **The tool's own project names no clone.** -/
theorem launchEnv_own (ambient : List String) (scratch lungBin repo xro xpath wall : String) (members : List (String × String)) :
    launchEnv ambient scratch lungBin false repo xro xpath wall members =
      WorkLaunch.envList ambient true { scratch, lungBin, members, repo := none, ro := WorkRun.nonEmpty xro, path := WorkRun.nonEmpty xpath, wall } := rfl

/-- **The orchestrator's own environment**: the review switch unset, the lander's deadline and attempts, the review output; a foreign project also trusts the pool's `repos` for `mise`. -/
def reviewEnv (scratch home : String) (foreign : Bool) : List (String × Option String) :=
  [("LUNG_REVIEW_ENFORCE", none), ("LAND_DEADLINE", some "3600"), ("LAND_ATTEMPTS", some "30"), ("LUNG_REVIEW_OUT", some (scratch ++ "/review.json"))]
    ++ (if foreign then [("MISE_TRUSTED_CONFIG_PATHS", some (home ++ "/repos"))] else [])

theorem reviewEnv_own (scratch home : String) : (reviewEnv scratch home false).length = 4 := by
  simp [reviewEnv]

theorem reviewEnv_foreign (scratch home : String) : (reviewEnv scratch home true).getLast? = some ("MISE_TRUSTED_CONFIG_PATHS", some (home ++ "/repos")) := by
  simp [reviewEnv]

/-- **The plan's facts** for this run: the agent runs in the tool directory under its wall, with a session, on the route the router gave. -/
def factsOf (tid mesh scratch work journal lungBin landCmd toolDir wall : String) (taken : List String) (route : WorkEnv.Route) (deadlineMs : Nat) : WorkPlan.Facts :=
  { taskId := tid, host := mesh, scratch, workdir := work, journal, lungBin, landCmd, agentCommand := WorkLaunch.agentCommand toolDir wall, agentCwd := toolDir, taken,
    session := true, route := some route, deadlineMs }

/-- **The agent's command is the launch wrapper in the tool directory.** -/
theorem factsOf_agentCommand (tid mesh scratch work journal lungBin landCmd toolDir wall : String) (taken : List String) (route : WorkEnv.Route) (d : Nat) :
    (factsOf tid mesh scratch work journal lungBin landCmd toolDir wall taken route d).agentCommand = WorkLaunch.agentCommand toolDir wall ∧
    (factsOf tid mesh scratch work journal lungBin landCmd toolDir wall taken route d).agentCwd = toolDir := ⟨rfl, rfl⟩

/-- The kind of the end for an item that has no plan. -/
def badItem : String := "badItem"

/-! ## 6. The command line -/

/-- **The command line**: `run` is `some none`, `reap ID` is `some (some ID)`, anything else is the usage line (`none`). -/
def parseArgs : List String → Option (Option String)
  | ["run"] => some none
  | ["reap", id] => some (some id)
  | _ => none

theorem parseArgs_run : parseArgs ["run"] = some none := rfl

theorem parseArgs_reap (id : String) : parseArgs ["reap", id] = some (some id) := rfl

theorem parseArgs_other : parseArgs [] = none ∧ parseArgs ["run", "x"] = none := by decide

/-! ## 7. Reading the files, and the child's `PATH` -/

/-- **A file's JSON**: its text as a value, when it parses. -/
def parseJson (text : String) : Option Json := (Json.parse text).toOption

/-- The item's project; `bad` when the claim names none (`WorkItem.validProject` refuses it). -/
def projectOf (item : Json) : String := (strKey item "project").getD "bad"

/-- The worker's name in its log lines: the profile's `id`, else `?`. -/
def meOf (prof : Json) : String := (strKey prof "id").getD "?"

/-- The claim's id and its body (null when it has none). -/
def claimOf (claim : Json) : String × Json := ((strKey claim "claimed").getD "", (WorkRun.member claim "body").getD Json.null)

/-- **The environment of a child under the project's toolchain**: its `PATH` before the worker's own, or nothing to set. -/
def pathEnv (xpath oldPath : String) : List (String × Option String) :=
  match WorkRun.pathPrefix xpath oldPath with
  | some p => [("PATH", some p)]
  | none => []

theorem pathEnv_none (old : String) : pathEnv "" old = [] := rfl

theorem pathEnv_some (x old : String) (h : x.isEmpty = false) : pathEnv x old = [("PATH", some (x ++ ":" ++ old))] := by
  simp [pathEnv, WorkRun.pathPrefix, h]

example : (claimOf (Json.mkObj [("claimed", Json.str "i1")])).1 = "i1" := by decide

example : meOf (Json.mkObj []) = "?" ∧ projectOf (Json.mkObj []) = "bad" := by decide

example : pathEnv "/a/bin" "/usr/bin" = [("PATH", some "/a/bin:/usr/bin")] := by decide

/-! ## 8. The end of a run, as acts the interpreter performs -/

/-- A process to run: the command, its arguments and the directory it runs in. -/
abbrev Proc := String × List String × Option String

/-- **What one end step asks of the interpreter** (`WorkRun.Step`): `inl 0` the patch, `inl 1` the evidence, `inl 2` the pruning (the three file steps), or `inr` the exact process of a destroy step. Plain
types, so the interpreter runs the answer without branching on a spec type. -/
def endAct (repo work branch scratch runDir : String) : WorkRun.Step → Sum Nat Proc
  | .keepPatch => .inl 0
  | .keepEvidence => .inl 1
  | .pruneKept => .inl 2
  | .wtClear => .inr ("scripts/wt", ["config", "state", "vars", "clear", "claim", "--branch", branch], some repo)
  | .wtRemove => .inr ("scripts/wt", ["remove", branch, "--force", "--foreground"], some repo)
  | .gitWorktreeRemove => .inr ("git", ["-C", repo, "worktree", "remove", "--force", work], none)
  | .gitWorktreePrune => .inr ("git", ["-C", repo, "worktree", "prune"], none)
  | .branchDelete => .inr ("git", ["-C", repo, "branch", "-D", branch], none)
  | .rmdirWt => .inr ("rmdir", [repo ++ ".wt"], none)
  | .rmScratch => .inr ("rm", ["-rf", "--", scratch], none)
  | .rmRunDir => .inr ("rm", ["-rf", "--", runDir], none)

/-- **The end of a run as acts, in order**: `WorkRun.steps` of what the run knows, each as its act. -/
def endActs (e : WorkRun.EndIn) (repo work branch scratch runDir : String) : List (Sum Nat Proc) :=
  (WorkRun.steps e).map (endAct repo work branch scratch runDir)

theorem endAct_patch (r w b s d : String) : endAct r w b s d .keepPatch = .inl 0 := rfl

theorem endAct_evidence (r w b s d : String) : endAct r w b s d .keepEvidence = .inl 1 := rfl

theorem endAct_prune (r w b s d : String) : endAct r w b s d .pruneKept = .inl 2 := rfl

/-- **The run record's removal is the last act**, and it removes the run record: `rm -rf -- <runDir>`. -/
theorem endActs_last (e : WorkRun.EndIn) (r w b s d : String) :
    (endActs e r w b s d).getLast? = some (.inr ("rm", ["-rf", "--", d], none)) := by
  unfold endActs
  rw [List.getLast?_map, WorkRun.steps_last]
  rfl

/-- **The branch is deleted by `git branch -D` of the run's branch and nothing else.** -/
theorem endAct_branchDelete (r w b s d : String) : endAct r w b s d .branchDelete = .inr ("git", ["-C", r, "branch", "-D", b], none) := rfl

/-- **The tool's own worktree is removed through `scripts/wt`, in the clone.** -/
theorem endAct_wtRemove (r w b s d : String) : endAct r w b s d .wtRemove = .inr ("scripts/wt", ["remove", b, "--force", "--foreground"], some r) := rfl

/-- **What the end of a run knows** (`WorkRun.EndIn`): which paths are known and whether the worktree exists. -/
def endIn (project repo work base scratch keep home : String) (workExists landed : Bool) : WorkRun.EndIn :=
  { project, hasRepo := !repo.isEmpty, hasWork := !work.isEmpty, hasBase := !base.isEmpty, workExists, hasScratch := !scratch.isEmpty, keep, home, landed }

theorem endIn_hasWork (project repo work base scratch keep home : String) (w l : Bool) :
    (endIn project repo work base scratch keep home w l).hasWork = !work.isEmpty := rfl

/-- Non-vacuity: a run that made nothing ends with the run record's removal only; the acts of a landed foreign run name the git commands. -/
example : endActs (endIn "p" "" "" "" "" "off" "/h" false false) "" "" "" "" "/d" = [.inr ("rm", ["-rf", "--", "/d"], none)] := by decide

example : endActs (endIn "p" "/r" "/w" "b" "/s" "/h/kept" "/h" true true) "/r" "/w" "b" "/s" "/d" =
    [.inl 0, .inl 1, .inl 2, .inr ("git", ["-C", "/r", "worktree", "remove", "--force", "/w"], none), .inr ("git", ["-C", "/r", "worktree", "prune"], none),
     .inr ("git", ["-C", "/r", "branch", "-D", "b"], none), .inr ("rmdir", ["/r.wt"], none), .inr ("rm", ["-rf", "--", "/s"], none), .inr ("rm", ["-rf", "--", "/d"], none)] := by decide

/-- **The project's gate** (`WorkItem.validProject`): the first setup step. -/
def projectGate (project : String) : Option String := gProject (okCode (WorkItem.validProject project))

theorem projectGate_valid (project : String) (h : WorkItem.validProject project = true) : projectGate project = none := by
  simp [projectGate, gProject, okCode, h, gate, WorkSetup.next, WorkSetup.succ]

theorem projectGate_invalid (project : String) (h : WorkItem.validProject project = false) : projectGate project = some "badProject" := by
  simp [projectGate, gProject, okCode, h, gate, WorkSetup.next, WorkSetup.failKind, WorkSetup.blocking]

example : projectGate "bad/name" = some "badProject" := by decide

end LungSpec.WorkSteps
