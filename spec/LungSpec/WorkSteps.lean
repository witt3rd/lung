import LeanJson.Compat
import LungSpec.WorkSetup
import LungSpec.AgentEnd
import LungSpec.ChatTrace
import LungSpec.DispatchRunRead
import LungSpec.WorkRun
import LungSpec.WorkPlan
import LungSpec.WorkLaunch
import LungSpec.WorkItem
import LungSpec.ProviderProfile
import LungSpec.ProviderResolve
import LungSpec.ProviderReaders
import LungSpec.ProviderLaunch
import LungSpec.ProviderEnv
import LungSpec.BrokerMint
import LungSpec.WorkCalls
import LungSpec.LaunchRoute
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
6. **The command line** (`parseArgs`): `run`, `reap ID`, `learn` or the usage line. Theorems: `parseArgs_run`, `parseArgs_reap`, `parseArgs_other`.
8. **The end of a run as acts** (`Proc`, `endAct`, `endActs`, `endIn`, `projectGate`). Theorems: `endAct_patch`, `endAct_evidence`, `endAct_prune`, `endActs_last`, `endAct_branchDelete`, `endAct_wtRemove`, `endIn_hasWork`, `projectGate_valid`, `projectGate_invalid`.
7. **Reading the files, and the child's `PATH`** (`parseJson`, `projectOf`, `meOf`, `claimOf`, `pathEnv`). Theorems: `pathEnv_none`, `pathEnv_some`.

Not proved: that the real commands exit with the codes and print what these functions read (that is `scripts/test_work.sh`, which runs the real tools). -/
namespace LungSpec.WorkSteps
open LeanJson.Compat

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

/-- The router's answer, field by field. -/
def answerOf (a : Option Json) : WorkRun.Answer :=
  { model := a.bind (strKey · "model"), cls := a.bind (strKey · "class"), reasoning := a.bind (strKey · "reasoning") }

/-- Non-vacuity: a profile with a clone for `proj`, and a router that did not answer. -/
example : repoPath (Json.mkObj [("repos", Json.mkObj [("proj", Json.str "/c")])]) "proj" = "/c" ∧ repoPath (Json.mkObj []) "proj" = "" := by decide

example : listOf (Json.mkObj [("tools", Json.mkObj [("p", Json.arr #[Json.str "/a", Json.str "/b"])])]) "tools" "p" = ["/a", "/b"] := by decide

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

/-- Lookup a `.broker` credential binding `(endpoint, identity)` for `project` in `HostFacts`. -/
def brokerBindingFor (project : String) (host : HostCredentials.HostFacts) : Option (String × String) :=
  host.credentials.findSome? fun b =>
    if b.project == project then
      match b.kind with
      | .broker endpoint identity => some (endpoint, identity)
      | _ => none
    else none

theorem brokerBindingFor_empty (project : String) (repos : List String) (dl : Option (List String)) :
    brokerBindingFor project { repos := repos, defaultLauncher := dl, credentials := [] } = none := rfl

example : brokerBindingFor "p"
    { repos := ["p"], defaultLauncher := none, credentials := [⟨"b1", "p", .broker "http://b" "w1"⟩] } =
    some ("http://b", "w1") := by decide

/-- **How `askRouter` launches `lung-agent route`** (decision 0070: zero Doppler in cloud):
when `project` has a `.broker` binding on the host, runs `lungBin` directly (no `default_launcher` wrapper);
otherwise wraps with `default_launcher` when present, or runs `lungBin` directly. -/
def routerLaunchOf (profJson : Json) (project lungBin file : String) : String × List String :=
  match ProviderReaders.hostFactsOf profJson with
  | .ok host =>
    match brokerBindingFor project host with
    | some _ => (lungBin, ["route", file])
    | none =>
      match host.defaultLauncher with
      | some (lcmd :: largs) => (lcmd, largs ++ [lungBin, "route", file])
      | _ => (lungBin, ["route", file])
  | .error _ => (lungBin, ["route", file])

theorem routerLaunchOf_broker_direct (profJson : Json) (project lungBin file : String)
    (host : HostCredentials.HostFacts) (ep id : String)
    (hh : ProviderReaders.hostFactsOf profJson = .ok host)
    (hb : brokerBindingFor project host = some (ep, id)) :
    routerLaunchOf profJson project lungBin file = (lungBin, ["route", file]) := by
  simp [routerLaunchOf, hh, hb]

theorem routerLaunchOf_default_launcher (profJson : Json) (project lungBin file : String)
    (host : HostCredentials.HostFacts) (lcmd : String) (largs : List String)
    (hh : ProviderReaders.hostFactsOf profJson = .ok host)
    (hnb : brokerBindingFor project host = none)
    (hdl : host.defaultLauncher = some (lcmd :: largs)) :
    routerLaunchOf profJson project lungBin file = (lcmd, largs ++ [lungBin, "route", file]) := by
  simp [routerLaunchOf, hh, hnb, hdl]

example : routerLaunchOf
    (Json.mkObj [("repos", Json.arr #[Json.str "p"]),
                 ("default_launcher", Json.arr #[Json.str "doppler", Json.str "run", Json.str "--"]),
                 ("credentials", Json.mkObj [("b1", Json.mkObj [("project", Json.str "p"),
                   ("broker", Json.mkObj [("endpoint", Json.str "https://localhost"), ("identity", Json.str "w1")])])])])
    "p" "/bin/lung-agent" "/s/route.json" = ("/bin/lung-agent", ["route", "/s/route.json"]) := by decide

/-! ## 5. The orchestrator's launch -/

/-- Map a host credential binding to its `ProviderLaunch.Delivery` (`scope` injects launcher words; `login`/`broker` deliver by file with empty tail). -/
def deliveryOf : HostCredentials.BindingKind → ProviderLaunch.Delivery
  | .scope launcher _ => .inject launcher
  | .login store => .file store
  | .broker endpoint _ => .file endpoint

theorem deliveryOf_login (s : String) : ProviderLaunch.tailOf (deliveryOf (.login s)) = "" := rfl

theorem deliveryOf_broker (e i : String) : ProviderLaunch.tailOf (deliveryOf (.broker e i)) = "" := rfl

theorem deliveryOf_scope_nonempty (w : String) (ws n : List String) :
    ProviderLaunch.tailOf (deliveryOf (.scope (w :: ws) n)) = " " ++ " ".intercalate (w :: ws) := rfl

/-- **The agent's environment** (`WorkLaunch.envList`) for this run: the delivery's tail (`ProviderLaunch.tailOf`), the foreign project's clone as a seam, the toolchain's read-only list and `PATH` only when non-empty. -/
def launchEnv (delivery : ProviderLaunch.Delivery) (ambient : List String) (scratch lungBin : String) (foreign : Bool) (repo xro xpath wall : String) (members : List (String × String)) :
    List (String × Option String) :=
  WorkLaunch.envList (ProviderLaunch.tailOf delivery) ambient
    { scratch, lungBin, members, repo := if foreign then some repo else none, ro := WorkRun.nonEmpty xro, path := WorkRun.nonEmpty xpath, wall }

/-- **A foreign project's clone is a seam of the agent's environment.** -/
theorem launchEnv_foreign (delivery : ProviderLaunch.Delivery) (ambient : List String) (scratch lungBin repo xro xpath wall : String) (members : List (String × String)) :
    launchEnv delivery ambient scratch lungBin true repo xro xpath wall members =
      WorkLaunch.envList (ProviderLaunch.tailOf delivery) ambient { scratch, lungBin, members, repo := some repo, ro := WorkRun.nonEmpty xro, path := WorkRun.nonEmpty xpath, wall } := rfl

/-- **The tool's own project names no clone.** -/
theorem launchEnv_own (delivery : ProviderLaunch.Delivery) (ambient : List String) (scratch lungBin repo xro xpath wall : String) (members : List (String × String)) :
    launchEnv delivery ambient scratch lungBin false repo xro xpath wall members =
      WorkLaunch.envList (ProviderLaunch.tailOf delivery) ambient { scratch, lungBin, members, repo := none, ro := WorkRun.nonEmpty xro, path := WorkRun.nonEmpty xpath, wall } := rfl

/-- **The orchestrator's own environment**: the lander's deadline and attempts, the review output; a foreign project also trusts the pool's `repos` for `mise`. -/
def reviewEnv (scratch home : String) (foreign : Bool) : List (String × Option String) :=
  [("LAND_DEADLINE", some "3600"), ("LAND_ATTEMPTS", some "30"), ("LUNG_REVIEW_OUT", some (scratch ++ "/review.json"))]
    ++ (if foreign then [("MISE_TRUSTED_CONFIG_PATHS", some (home ++ "/repos"))] else [])

theorem reviewEnv_own (scratch home : String) : (reviewEnv scratch home false).length = 3 := by
  simp [reviewEnv]

theorem reviewEnv_foreign (scratch home : String) : (reviewEnv scratch home true).getLast? = some ("MISE_TRUSTED_CONFIG_PATHS", some (home ++ "/repos")) := by
  simp [reviewEnv]

/-- **The plan's facts** for this run: the agent runs in the tool directory under its wall, on the route the router gave. -/
def factsOf (tid mesh scratch work journal lungBin landCmd toolDir wall : String) (taken : List String) (route : WorkEnv.Route) (deadlineMs : Nat) : WorkPlan.Facts :=
  { taskId := tid, host := mesh, scratch, workdir := work, journal, lungBin, landCmd, agentCommand := WorkLaunch.agentCommand toolDir wall, agentCwd := toolDir, taken,
    route := some route, deadlineMs }

/-- **The agent's command is the launch wrapper in the tool directory.** -/
theorem factsOf_agentCommand (tid mesh scratch work journal lungBin landCmd toolDir wall : String) (taken : List String) (route : WorkEnv.Route) (d : Nat) :
    (factsOf tid mesh scratch work journal lungBin landCmd toolDir wall taken route d).agentCommand = WorkLaunch.agentCommand toolDir wall ∧
    (factsOf tid mesh scratch work journal lungBin landCmd toolDir wall taken route d).agentCwd = toolDir := ⟨rfl, rfl⟩

/-- The kind of the end for an item that has no plan. -/
def badItem : String := "badItem"

/-- A text deliverable uses one ordinary chat turn. Only a completed turn's
    final assistant reply counts, never tool output or interim commentary. -/
def answerText (events : List ChatTrace.Body) : Option String :=
  match events.reverse.filter (fun e => match e with | .usage .. | .thinking .. => false | _ => true) with
  | .turnEnd .answered _ :: .assistant text :: _ => WorkRun.nonEmpty text
  | _ => none

def textReport (code : UInt32) (base : String) (entries : List Entry) : Json := Id.run do
  let stop := AgentEnd.endOf true entries
  let stats := CallNumbers.totals (CallNumbers.rows (CallNumbers.recsOf entries))
  let reply := answerText ((ChatTrace.events entries).map (·.body))
  let ok := code == 0 && reply.isSome && !base.isEmpty && stop.outcome == some (.done [])
  let result := match stop.outcome with
    | some (.blocked kind why cites) => VbmWork.Outcome.blocked kind why cites
    | some (.needsClarification q d cites) => .needsClarification q d cites
    | _ => if ok then .done [] else AgentEnd.noEnd code.toNat
  let fields := [("outcome", DispatchRunRead.outcomeJson result), ("landed", Json.null),
    ("reply", if ok then toJson reply else .null), ("revision", .str base)]
  if entries.isEmpty then return Json.mkObj fields
  return Json.mkObj (fields ++ [("calls",toJson stats.calls), ("rounds",toJson 1), ("spent",toJson stop.spent),
    ("spentExact",toJson stop.spentKnown), ("promptTokens",toJson stats.prompt),
    ("cachedTokens",toJson stats.cached), ("completionTokens",toJson stats.completion)])

theorem answerText_failed (prior : List ChatTrace.Body) (reason : Option String) :
    answerText (prior ++ [.turnEnd .failed reason]) = none := by simp [answerText]

example : answerText [.assistant "text", .turnEnd .answered none] = some "text" := rfl

/-! ## 6. The command line -/

inductive Command where
  | run | reap (id : String) | learn
  deriving DecidableEq

def parseArgs : List String → Option Command
  | ["run"] => some .run
  | ["reap", id] => some (.reap id)
  | ["learn"] => some .learn
  | _ => none

theorem parseArgs_run : parseArgs ["run"] = some .run := rfl
theorem parseArgs_reap (id : String) : parseArgs ["reap", id] = some (.reap id) := rfl
theorem parseArgs_learn : parseArgs ["learn"] = some .learn := rfl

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

/-- **What one end step asks of the interpreter** (`WorkRun.Step`): `inl 0` the patch, `inl 1` the evidence, `inl 2` the pruning (file steps; `inl 3` confirms checkout retirement), or `inr` the exact process of a destroy step. Plain
types, so the interpreter runs the answer without branching on a spec type. -/
def endAct (repo work branch scratch runDir : String) : WorkRun.Step → Sum Nat Proc
  | .keepPatch => .inl 0
  | .keepEvidence => .inl 1
  | .pruneKept => .inl 2
  | .wtClear => .inr ("scripts/wt", ["config", "state", "vars", "clear", "claim", "--branch", branch], some repo)
  | .wtRemove => .inr ("scripts/wt", ["remove", branch, "--force", "--foreground"], some repo)
  | .gitWorktreeRemove => .inr ("git", ["-C", repo, "worktree", "remove", "--force", work], none)
  | .confirmCheckout => .inl 3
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
    [.inl 0, .inl 1, .inl 2, .inr ("git", ["-C", "/r", "worktree", "remove", "--force", "/w"], none), .inl 3,
     .inr ("git", ["-C", "/r", "branch", "-D", "b"], none), .inr ("rmdir", ["/r.wt"], none), .inr ("rm", ["-rf", "--", "/s"], none), .inr ("rm", ["-rf", "--", "/d"], none)] := by decide

/-- **The project's gate** (`WorkItem.validProject`): the first setup step. -/
def projectGate (project : String) : Option String := gProject (okCode (WorkItem.validProject project))

theorem projectGate_valid (project : String) (h : WorkItem.validProject project = true) : projectGate project = none := by
  simp [projectGate, gProject, okCode, h, gate, WorkSetup.next, WorkSetup.succ]

theorem projectGate_invalid (project : String) (h : WorkItem.validProject project = false) : projectGate project = some "badProject" := by
  simp [projectGate, gProject, okCode, h, gate, WorkSetup.next, WorkSetup.failKind, WorkSetup.blocking]

example : projectGate "bad/name" = some "badProject" := by decide

/-! ## 9. Resolving route and credentials from a DB-loaded `ProviderProfile` (slice 3a, decisions 0072, 0080) -/

/-- Outcome of resolving a `ProviderProfile` for a requested class and level against `HostFacts`:
carries the `(WorkEnv.Route, Class)` pair, the resolved `ProviderResolve.ResolvedProvider`, and the
credential environment members (`LUNG_PROVIDER`, plus `LUNG_OAUTH_DIR` or `LUNG_CREDENTIAL_FILE` for
`login`/`broker` bindings) needed by `WorkMain`. Fails closed on missing class, missing/invalid
profile, or unreachable DB. -/
structure ResolvedRoute where
  route    : WorkEnv.Route
  cls      : String
  resolved : ProviderResolve.ResolvedProvider
  credEnv  : List (String × String)
  deriving DecidableEq, Repr

/-- Credential environment variables derived from a `ProviderResolve.ResolvedProvider`:
always sets `LUNG_PROVIDER` to `r.kind`, plus `LUNG_OAUTH_DIR` for `login` or
`LUNG_CREDENTIAL_FILE` for `broker` (empty path omitted; `scope` relies on launcher injection). -/
def credEnvOf (r : ProviderResolve.ResolvedProvider) : List (String × String) :=
  let bindMembers := match r.binding with
    | .scope _ _ => []
    | .login dir => if dir.isEmpty then [] else [(WorkEnv.oauthKey, dir)]
    | .broker endpoint _ => if endpoint.isEmpty then [] else [("LUNG_CREDENTIAL_FILE", endpoint)]
  [("LUNG_PROVIDER", r.kind)] ++ bindMembers

private def toResolveCred : ProviderProfile.CredentialSource → ProviderResolve.CredentialKind
  | .scope r => .scope r.val
  | .login r => .login r.val
  | .broker r => .broker r.val

private def adapterCredKeys (a : ProviderProfile.AdapterData) : List String :=
  a.filterMap fun (k, v) => if k == "credential_key" && !v.isEmpty then some v else none

private def toResolveProvider (pe : ProviderProfile.ProviderEntry) : ProviderResolve.ProviderEntry :=
  { ref := pe.ref.val
    kind := pe.kind
    credential := toResolveCred pe.credential
    credentialKeys := adapterCredKeys pe.adapter
    allowanceId := pe.allowance.id }

private def lookupReasoningWord (lvl : Route.Level) : Option (List (Route.Level × String)) → Option String
  | none => none
  | some pairs => (pairs.find? (fun p => p.1 == lvl)).map (·.2)

private def toResolveRouteEntry (lvl : Route.Level) (re : ProviderProfile.RouteEntry) :
    ProviderResolve.ClassRouteEntry :=
  { providerRef := re.providerRef.val
    model := re.model
    reasoning := lookupReasoningWord lvl re.reasoning
    cache := re.cache }

/-- Project a DB-loaded `ProviderProfile` onto a single requested class and reasoning level for
`ProviderResolve.resolve`. Returns `none` when `cls` is not configured in `prof.models.routes`
(fail closed: never falls back to `routeDefault` or another class). -/
def projectForClass (prof : ProviderProfile.ProviderProfile) (cls : String)
    (lvl : Route.Level := .low) : Option ProviderResolve.ProjectProfile :=
  (prof.models.lookupStr cls).map fun rt =>
    { providers := prof.providers.map toResolveProvider
      route := rt.map (toResolveRouteEntry lvl)
      defaults := { reasoning := prof.defaults.reasoning, cache := prof.defaults.cache } }

/-- Resolve `(WorkEnv.Route, Class)` and credential env vars from a DB-loaded `ProviderProfile`
(wrapped in `Except String` from `Lung.ProviderConfig`), failing closed on unreachable DB
(`.error`), missing `ProviderProfile` (`none`), or missing requested class. -/
def resolveFromProfile (project : String) (dbProfile : Except String (Option ProviderProfile.ProviderProfile))
    (requestedClass : Option String) (lvl : Route.Level := .low)
    (host : HostCredentials.HostFacts) (obs : String → ProviderFailover.ProviderObs)
    (scopeNames : String → Option (List String)) : Except String (Option ResolvedRoute) :=
  match dbProfile with
  | .error dbErr => .error s!"provider DB unreachable: {dbErr}"
  | .ok none => .ok none
  | .ok (some prof) =>
    let cls := requestedClass.getD prof.models.routeDefault.val
    match projectForClass prof cls lvl with
    | none => .error s!"missing class in provider profile: {cls}"
    | some projProf =>
      match ProviderResolve.resolve project (some (.ok projProf)) host obs scopeNames with
      | .use r =>
        let rte : WorkEnv.Route := { model := r.model, reasoning := r.reasoning, cache := r.cache }
        .ok (some { route := rte, cls, resolved := r, credEnv := credEnvOf r })
      | .decline why => .error s!"provider declined: {reprStr why}"
      | .refuse why => .error s!"provider refused: {reprStr why}"
      | .legacy _ => .error "unexpected legacy resolution for profiled project"

/-- **Unreachable DB fails closed**: an `.error` from the DB loader always returns `.error`, never
falling back to legacy or defaults. -/
theorem resolveFromProfile_unreachable (project dbErr : String) (reqCls : Option String)
    (lvl : Route.Level) (host : HostCredentials.HostFacts) (obs : String → ProviderFailover.ProviderObs)
    (sn : String → Option (List String)) :
    resolveFromProfile project (.error dbErr) reqCls lvl host obs sn =
      .error s!"provider DB unreachable: {dbErr}" := rfl

/-- **Missing class fails closed**: a requested class not present in `prof.models.routes`
returns `.error` rather than falling back to `routeDefault` or another class. -/
theorem resolveFromProfile_missing_class (project : String) (prof : ProviderProfile.ProviderProfile)
    (cls : String) (lvl : Route.Level) (host : HostCredentials.HostFacts)
    (obs : String → ProviderFailover.ProviderObs) (sn : String → Option (List String))
    (hmiss : prof.models.lookupStr cls = none) :
    resolveFromProfile project (.ok (some prof)) (some cls) lvl host obs sn =
      .error s!"missing class in provider profile: {cls}" := by
  simp [resolveFromProfile, projectForClass, hmiss]

/-- **Matches `ProviderResolve`**: whenever `resolveFromProfile` succeeds with `some rr`,
`rr.resolved` is the exact `ProviderResolve.resolve` outcome for `projectForClass prof rr.cls lvl`. -/
theorem resolveFromProfile_matches_resolve (project : String) (prof : ProviderProfile.ProviderProfile)
    (reqCls : Option String) (lvl : Route.Level) (host : HostCredentials.HostFacts)
    (obs : String → ProviderFailover.ProviderObs) (sn : String → Option (List String))
    (rr : ResolvedRoute)
    (hok : resolveFromProfile project (.ok (some prof)) reqCls lvl host obs sn = .ok (some rr)) :
    ∃ projProf, projectForClass prof rr.cls lvl = some projProf ∧
      ProviderResolve.resolve project (some (.ok projProf)) host obs sn = .use rr.resolved ∧
      rr.route = { model := rr.resolved.model, reasoning := rr.resolved.reasoning, cache := rr.resolved.cache } ∧
      rr.credEnv = credEnvOf rr.resolved := by
  simp only [resolveFromProfile] at hok
  cases hp : projectForClass prof (reqCls.getD prof.models.routeDefault.val) lvl with
  | none => simp [hp] at hok
  | some projProf =>
    simp only [hp] at hok
    cases hr : ProviderResolve.resolve project (some (.ok projProf)) host obs sn with
    | legacy _ => simp [hr] at hok
    | decline _ => simp [hr] at hok
    | refuse _ => simp [hr] at hok
    | use r =>
      simp only [hr, Except.ok.injEq, Option.some.injEq] at hok
      subst hok
      exact ⟨projProf, hp, hr, rfl, rfl⟩

/-- Non-vacuity witness: missing class (`"vision"`) on `wLungJson` fails closed. -/
example :
    ∃ prof, ProviderProfile.decode ProviderProfile.wLungJson = .ok prof ∧
      (resolveFromProfile "lung" (.ok (some prof)) (some "vision") .low HostCredentials.ownerHost
        (fun _ => ⟨none, .ok⟩) (fun _ => none)).isOk = false := by
  refine ⟨_, rfl, ?_⟩
  decide

/-- Non-vacuity witness: unreachable DB fails closed. -/
example :
    resolveFromProfile "lung" (.error "connection refused") (some "fast") .low HostCredentials.ownerHost
      (fun _ => ⟨none, .ok⟩) (fun _ => none) = .error "provider DB unreachable: connection refused" := by
  decide

/-- Resolve route and credentials for a worker run from the host profile JSON, router answer,
and DB-loaded `ProviderProfile`. Fails closed when DB is unreachable, no `ProviderProfile` exists
for the project, the host profile has invalid `HostFacts`, or the requested class is missing. -/
def resolveForWork (project : String) (profJson : Json) (answer : Option Json)
    (dbProfile : Except String (Option ProviderProfile.ProviderProfile))
    (obs : String → ProviderFailover.ProviderObs) (scopeNames : String → Option (List String)) :
    Except String ResolvedRoute := do
  let host ← (ProviderReaders.hostFactsOf profJson).mapError (fun r => s!"invalid host facts: {reprStr r}")
  let ans := answerOf answer
  let lvl := (ans.reasoning.bind ProviderProfile.decodeLevel).getD .low
  match ← resolveFromProfile project dbProfile ans.cls lvl host obs scopeNames with
  | some rr => pure rr
  | none => throw s!"no provider profile in database for project: {project}"

/-- **Missing DB profile fails closed in `resolveForWork`** (no fallback to host `model`/`classes`). -/
theorem resolveForWork_missing_profile (project : String) (profJson : Json) (answer : Option Json)
    (host : HostCredentials.HostFacts) (obs : String → ProviderFailover.ProviderObs)
    (sn : String → Option (List String)) (hh : ProviderReaders.hostFactsOf profJson = .ok host) :
    resolveForWork project profJson answer (.ok none) obs sn =
      .error s!"no provider profile in database for project: {project}" := by
  simp [resolveForWork, hh, resolveFromProfile, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]

example :
    resolveForWork "lung" (Json.mkObj []) none (.ok none) (fun _ => ⟨none, .ok⟩) (fun _ => none) =
      .error "no provider profile in database for project: lung" := by
  decide +kernel

/-- Scratch file path for a broker-minted per-run API key (`0600`). -/
def brokerCredFile (scratch : String) : String := scratch ++ "/credential.key"

/-- Scratch file path for a broker-minted router API key (`0600`). -/
def routerCredFile (scratch : String) : String := scratch ++ "/router.key"

/-- Replace any `LUNG_CREDENTIAL_FILE` placeholder with the minted `0600` credential file path. -/
def withCredFile (credFile : String) (members : List (String × String)) : List (String × String) :=
  members.filter (fun kv => kv.1 != "LUNG_CREDENTIAL_FILE") ++ [("LUNG_CREDENTIAL_FILE", credFile)]

theorem withCredFile_mem (credFile : String) (members : List (String × String)) :
    ("LUNG_CREDENTIAL_FILE", credFile) ∈ withCredFile credFile members := by
  simp [withCredFile]

example : withCredFile "/s/credential.key" [("LUNG_CREDENTIAL_FILE", "https://b"), ("A", "1")] =
    [("A", "1"), ("LUNG_CREDENTIAL_FILE", "/s/credential.key")] := by decide

/-- Extract the broker endpoint if a binding is `.broker`, else `none`. -/
def brokerEndpointOf : HostCredentials.BindingKind → Option String
  | .broker ep _ => some ep
  | _ => none

theorem brokerEndpointOf_broker (ep id : String) : brokerEndpointOf (.broker ep id) = some ep := rfl

theorem brokerEndpointOf_login (s : String) : brokerEndpointOf (.login s) = none := rfl

/-- Decision 0072 I10: do not enlarge a worker's admitted exposure. Missing,
    invalid and zero fuses cannot produce a mint request. -/
def brokerMintReq (project runId allowanceId : String) (pico : Option Nat) (expiresBy : Nat) :
    Option BrokerMint.MintRequest := do
  let some (limit+1) := pico | none
  return { project, runId, allowanceId, unit := .money "USD", limit := limit+1, expiresBy }

theorem brokerMintReq_exact (p r a : String) (n : Option Nat) (d : Nat) (req : BrokerMint.MintRequest)
    (ok : brokerMintReq p r a n d = some req) : n = some req.limit ∧ 0 < req.limit ∧ req.expiresBy = d := by
  cases n with
  | none => contradiction
  | some k => cases k with
    | zero => contradiction
    | succ k => cases ok; exact ⟨rfl, Nat.succ_pos _, rfl⟩

#guard ((brokerMintReq "p" "r" "a" (some 125000000000) 99).map (·.limit)) == some 125000000000
#guard (brokerMintReq "p" "r" "a" none 99).isNone
#guard (brokerMintReq "p" "r" "a" (some 0) 99).isNone

def brokerLimitPico (item prof : Json) (cls : Option String) : Option Nat := do
  let pr ← (WorkProfile.profileForTask item prof cls).toOption
  WorkPrompt.picoOfUsd pr.fuseUsd

/-- Map run completion status to `BrokerMint.RunEndEvent` for `endRevokes`. -/
def brokerRevokeReason (landed : Bool) (code : Nat) : BrokerMint.RunEndEvent :=
  if landed then .completed "done"
  else if code == 0 then .completed "ended"
  else .workerFailed code

theorem brokerRevokeReason_landed (code : Nat) :
    brokerRevokeReason true code = .completed "done" := rfl

/-- Broker mint request for the router (`1` USD ceiling, `120` s TTL). -/
def routerMintReq (project id : String) (nowS : Nat) : BrokerMint.MintRequest :=
  { project, runId := id ++ "-route", allowanceId := "router", unit := .money "USD",
    limit := Money.picoPerDollar, expiresBy := nowS + 120 }

/-- Revocation request for the router's minted key. -/
def routerRevokeOf (mk : BrokerMint.MintedKey) : Option BrokerMint.RevokeRequest :=
  BrokerMint.endRevokes mk (.completed "route")

/-- Environment overrides for `lung-agent route` when launched with a broker-minted credential file. -/
def routerCredEnv (profPath keyFile : String) : List (String × Option String) :=
  [("LUNG_MODEL", none), ("LUNG_REASONING", none),
   ("LUNG_HOST_PROFILE", if profPath.isEmpty then none else some profPath),
   ("LUNG_CREDENTIAL_FILE", some keyFile)]

/-- Broker binding `(endpoint, identity)` for `project` from host profile JSON, if any. -/
def hostBrokerBinding (profJson : Json) (project : String) : Option (String × String) :=
  match ProviderReaders.hostFactsOf profJson with
  | .ok host => brokerBindingFor project host
  | .error _ => none

/-! ## 10. Profile, router, launch, finish and reap prep helpers -/

/-- A seconds setting of the host profile that guards the machine from a hung process (`docs/limits.md`):
the profile's own value, else the default. -/
def secondsOr (j : Json) (k : String) (dflt : Nat) : Nat := WorkRun.secondsOr (natKey j k) dflt

theorem secondsOr_missing (j : Json) (k : String) (dflt : Nat) (h : natKey j k = none) :
    secondsOr j k dflt = dflt := by
  simp [secondsOr, h, WorkRun.secondsOr]

example : secondsOr (Json.mkObj []) "prep_s" 900 = 900 := by decide

/-- The `lung_bin` path from the host profile JSON, or empty when absent. -/
def lungBinOf (prof : Json) : String := (strKey prof "lung_bin").getD ""

theorem lungBinOf_empty : lungBinOf (Json.mkObj []) = "" := rfl

example : lungBinOf (Json.mkObj [("lung_bin", Json.str "/usr/bin/lung-agent")]) = "/usr/bin/lung-agent" := by decide

/-- Filter an optional string, keeping only non-empty values. -/
def envNonEmpty (v : Option String) : Option String := v.filter (fun s => !s.isEmpty)

theorem envNonEmpty_none : envNonEmpty none = none := rfl

theorem envNonEmpty_empty : envNonEmpty (some "") = none := rfl

example : envNonEmpty (some "/etc/host.json") = some "/etc/host.json" := by decide

/-- Decode a host profile file's text into `(prof, profPath)`, failing closed when not JSON. -/
def decodeHostProfile (profPath raw : String) : Except String (Json × String) :=
  match parseJson raw with
  | some prof => .ok (prof, profPath)
  | none => .error s!"{profPath} is not JSON"

theorem decodeHostProfile_bad (profPath raw : String) (h : parseJson raw = none) :
    decodeHostProfile profPath raw = .error s!"{profPath} is not JSON" := by
  simp [decodeHostProfile, h]

theorem decodeHostProfile_ok (profPath raw : String) (prof : Json) (h : parseJson raw = some prof) :
    decodeHostProfile profPath raw = .ok (prof, profPath) := by
  simp [decodeHostProfile, h]

/-- Pure setup preparation derived from the host profile and project name. -/
structure SetupPrep where
  tool : String
  foreign : Bool
  own : Bool
  checkTool : Bool
  supplied : String
  askCache : Bool
  prep : Option String
  setup : WorkCalls.Setup

/-- Compute `SetupPrep` from the host profile JSON and `project`. -/
def setupPrepOf (prof : Json) (project : String) : SetupPrep :=
  let tool := repoPath prof "lung"
  let foreign := WorkRun.isForeign project
  let own := runsPrebuild foreign
  let checkTool := runsTool foreign
  let supplied := repoPath prof project
  let askCache := runsCache foreign supplied
  let prep := prepOf prof project
  { tool, foreign, own, checkTool, supplied, askCache, prep,
    setup := WorkCalls.Setup.start foreign project tool prep }

/-- The installation supplies the trusted scripts directory and sibling agent.
    Neither can be selected by enrollment names or clone URLs. -/
def installedSetup (sp : SetupPrep) (root : String) : SetupPrep :=
  { sp with tool := root, setup := { sp.setup with tool := root } }

theorem installed_paths (sp : SetupPrep) (root : String) :
    (installedSetup sp root).setup.tool = root ∧ (installedSetup sp root).tool = root ∧
    (installedSetup sp root).supplied = sp.supplied := by exact ⟨rfl, rfl, rfl⟩

def installedAgent (binDir : String) : String := binDir ++ "/lung-agent"

example : installedAgent "/bin" = "/bin/lung-agent" := rfl

theorem setupPrepOf_own (prof : Json) :
    (setupPrepOf prof "lung").foreign = false ∧
    (setupPrepOf prof "lung").own = true ∧
    (setupPrepOf prof "lung").checkTool = false := by
  simp [setupPrepOf, WorkRun.isForeign, runsPrebuild, runsTool]

theorem setupPrepOf_foreign (prof : Json) (project : String) (h : project ≠ "lung") :
    (setupPrepOf prof project).foreign = true ∧
    (setupPrepOf prof project).own = false ∧
    (setupPrepOf prof project).checkTool = true := by
  have hf : WorkRun.isForeign project = true := by simp [WorkRun.isForeign, h]
  simp [setupPrepOf, hf, runsPrebuild, runsTool]

example : (setupPrepOf (Json.mkObj []) "other").askCache = true := by decide

/-- Pure toolchain and timeout preparation derived from the host profile, project, and `PATH`. -/
structure ToolchainPrep where
  xpath : String
  xro : String
  penv : List (String × Option String)
  prepS : Nat
  buildS : Nat
  deriving DecidableEq, Repr

/-- Compute `ToolchainPrep` from the host profile JSON, `project`, and ambient `PATH`. -/
def toolchainPrepOf (prof : Json) (project oldPath : String) : ToolchainPrep :=
  let xtools := listOf prof "tools" project
  let xpath := WorkRun.toolPath xtools
  let xro := WorkRun.roPath xtools (listOf prof "ro" project)
  let penv := pathEnv xpath oldPath
  { xpath, xro, penv, prepS := secondsOr prof "prep_s" 900, buildS := secondsOr prof "build_s" 900 }

theorem toolchainPrepOf_defaults (prof : Json) (project oldPath : String)
    (h1 : natKey prof "prep_s" = none) (h2 : natKey prof "build_s" = none) :
    (toolchainPrepOf prof project oldPath).prepS = 900 ∧
    (toolchainPrepOf prof project oldPath).buildS = 900 := by
  simp [toolchainPrepOf, secondsOr, h1, h2, WorkRun.secondsOr]

example : (toolchainPrepOf (Json.mkObj [("prep_s", Json.num 120)]) "p" "/bin").prepS = 120 := by decide

/-- Orchestrator wall-clock limit in seconds (`orchestrate_wall_s`, default 21600). -/
def owallOf (prof : Json) : Nat := secondsOr prof "orchestrate_wall_s" 21600

/-- Agent step wall-clock limit as a decimal string (`wall_s`, default 900). -/
def wallStrOf (prof : Json) : String := toString (secondsOr prof "wall_s" 900)

theorem owallOf_empty : owallOf (Json.mkObj []) = 21600 := rfl

theorem wallStrOf_empty : wallStrOf (Json.mkObj []) = "900" := rfl

/-- Decide the launch route from the host profile, item, and optional mesh file text. -/
def launchRouteFromText (dec : LaunchRoute.Decoder) (rt : LaunchRoute.Router)
    (prof item : Json) (text : Option String) : LaunchRoute.Verdict :=
  let on := LaunchRoute.switchOn prof
  let registry := (parseJson (text.getD "")).getD Json.null
  LaunchRoute.decideWith dec rt on registry item

theorem launchRouteFromText_off (dec : LaunchRoute.Decoder) (rt : LaunchRoute.Router)
    (prof item : Json) (text : Option String) (h : LaunchRoute.switchOn prof = false) :
    launchRouteFromText dec rt prof item text = .today := by
  simp [launchRouteFromText, LaunchRoute.decideWith, h]

example : launchRouteFromText Addressing.decode Addressing.route (Json.mkObj []) (Json.mkObj []) none = .today := by decide

/-- Assemble the agent's launch members from the route verdict, resolved members, and provider kind. -/
def launchMembers (route : LaunchRoute.Verdict) (resolvedMembers : List (String × String))
    (kind : String) : List (String × String) :=
  LaunchRoute.withMembers route resolvedMembers ++ [("LUNG_PROVIDER", kind)]

theorem launchMembers_provider (route : LaunchRoute.Verdict) (resolvedMembers : List (String × String))
    (kind : String) : ("LUNG_PROVIDER", kind) ∈ launchMembers route resolvedMembers kind := by
  simp [launchMembers]

example : launchMembers .today [("A", "1")] "openai" = [("A", "1"), ("LUNG_PROVIDER", "openai")] := by decide

/-- Arguments to `timeout` for launching `lung-orchestrate`. -/
def orchestrateArgs (scratch : String) (owall : Nat) : List String :=
  ["--kill-after=60", toString owall, "lung-orchestrate", scratch ++ "/orch-spec.json"]

theorem orchestrateArgs_len (scratch : String) (owall : Nat) :
    (orchestrateArgs scratch owall).length = 4 := rfl

/-- Log line summarizing the resolved route for a worker run. -/
def routeLogLine (id : String) (rr : ResolvedRoute) : String :=
  s!"route {id}: class {rr.cls}, model {rr.route.model}{rr.route.reasoning.map (", reasoning " ++ ·) |>.getD ""}"

theorem routeLogLine_no_reasoning (id : String) (rr : ResolvedRoute) (h : rr.route.reasoning = none) :
    routeLogLine id rr = s!"route {id}: class {rr.cls}, model {rr.route.model}" := by
  simp [routeLogLine, h]
  rfl

/-- Path to a named file inside `scratch`. -/
def scratchPath (scratch name : String) : String := scratch ++ "/" ++ name

theorem scratchPath_eq (scratch name : String) : scratchPath scratch name = scratch ++ "/" ++ name := rfl

/-- Scratch file path for the router input JSON. -/
def routerItemFile (scratch : String) : String := scratch ++ "/route.item.json"

theorem routerItemFile_eq (scratch : String) : routerItemFile scratch = scratch ++ "/route.item.json" := rfl

/-- Default environment overrides for `lung-agent route`. -/
def routerDefaultEnv (profPath : String) : List (String × Option String) :=
  [("LUNG_MODEL", none), ("LUNG_REASONING", none),
   ("LUNG_HOST_PROFILE", if profPath.isEmpty then none else some profPath)]

theorem routerDefaultEnv_empty :
    routerDefaultEnv "" = [("LUNG_MODEL", none), ("LUNG_REASONING", none), ("LUNG_HOST_PROFILE", none)] := rfl

theorem routerDefaultEnv_nonempty (p : String) (h : p.isEmpty = false) :
    routerDefaultEnv p = [("LUNG_MODEL", none), ("LUNG_REASONING", none), ("LUNG_HOST_PROFILE", some p)] := by
  simp [routerDefaultEnv, h]

/-- Log message when `lung-agent route` exits non-zero. -/
def routerRefusedLine (id err : String) : String :=
  s!"route {id}: the router refused ({firstLine err}): the host's configured route is used, recorded as default"

/-- Log message when broker minting for the router fails. -/
def routerMintFailedLine (id detail : String) : String :=
  s!"route {id}: broker mint failed ({detail}): the host's configured route is used, recorded as default"

theorem routerRefusedLine_eq (id err : String) :
    routerRefusedLine id err =
      s!"route {id}: the router refused ({firstLine err}): the host's configured route is used, recorded as default" := rfl

/-- The run record directory for an item: `<home>/runs/<id>`. -/
def runDir (home id : String) : String := home ++ "/runs/" ++ id

/-- The landed marker file path inside the run record directory. -/
def landedFlagPath (home id : String) : String := runDir home id ++ "/landed"

/-- The evidence destination directory for a run: `<keep>/<id>`. -/
def keepDest (keep id : String) : String := keep ++ "/" ++ id

theorem runDir_eq (home id : String) : runDir home id = home ++ "/runs/" ++ id := rfl

/-- Non-empty `(filename, value)` pairs written to the run record directory. -/
def madeFiles (project repo work branch scratch base : String) : List (String × String) :=
  [("project", project), ("repo", repo), ("work", work), ("branch", branch),
   ("scratch", scratch), ("base", base)].filter (fun kv => !kv.2.isEmpty)

theorem madeFiles_empty : madeFiles "" "" "" "" "" "" = [] := rfl

example : madeFiles "p" "" "" "agent/1" "" "" = [("project", "p"), ("branch", "agent/1")] := by decide

/-- Story 3.4.1: Git created a foreign checkout but HEAD was not recorded.
    There is no base for a preservation patch. Never force this removal. -/
def pendingCheckout (project work base : String) : Bool :=
  WorkRun.isForeign project && work != "" && base == ""

def checkoutRef (work : String) : WorkCalls.Call :=
  { cmd := "git", args := ["-C", work, "symbolic-ref", "--quiet", "HEAD"] }

/-- Only the recorded layout and branch can proceed to Git's clean-tree check.
    The run record is written after a successful add, not from an intended path. -/
def cleanRemoval? (repo work branch : String) (code : UInt32) (ref : String) : Option WorkCalls.Call :=
  if repo != "" && branch != "" && work == WorkRun.foreignWork repo (WorkRun.taskIdOf branch) &&
      code == 0 && trim ref == "refs/heads/" ++ branch then
    some { cmd := "git", args := ["-C", repo, "worktree", "remove", "--", work] }
  else none

theorem cleanRemoval_exact (repo work branch : String) (code : UInt32) (ref : String) (call : WorkCalls.Call) :
    cleanRemoval? repo work branch code ref = some call ↔
      repo ≠ "" ∧ branch ≠ "" ∧ work = WorkRun.foreignWork repo (WorkRun.taskIdOf branch) ∧
      code = 0 ∧ trim ref = "refs/heads/" ++ branch ∧
      call = { cmd := "git", args := ["-C", repo, "worktree", "remove", "--", work] } := by
  simp [cleanRemoval?, and_assoc, eq_comm (a := call)]

#guard (cleanRemoval? "/r" "/r.wt/agent-a" "agent/a" 0 "refs/heads/agent/a\n").isSome
#guard (cleanRemoval? "/r" "/r.wt/agent-a" "agent/a" 0 "refs/heads/agent/b\n").isNone

/-- A refused removal must stop before scratch or recovery records are erased.
    Success passes no checkout to the ordinary force-removal path. -/
def retirePending {m : Type → Type} [Monad m]
    (run : WorkCalls.Call → m (UInt32 × String × String))
    (project repo work branch base : String) : m (Except String String) := do
  unless pendingCheckout project work base do return .ok work
  let (code, ref, _) ← run (checkoutRef work)
  let some call := cleanRemoval? repo work branch code ref
    | return .error s!"cannot confirm checkout {work} belongs to {branch}; run record retained"
  let (rc, _, err) ← run call
  if rc != 0 then return .error s!"cannot remove {work}; run record retained: {trim err}"
  return .ok ""

#guard (Id.run (retirePending (fun _ => (1, "", "")) "p" "/r" "/r.wt/agent-a" "agent/a" "")).toOption.isNone

/-- The ordered cleanup acts for `finish` and `reap`. -/
def finishActs (project repo work branch scratch base : String) (landed : Bool)
    (keep home id : String) (workExists : Bool) : List (Sum Nat Proc) :=
  let e := endIn project repo work base scratch keep home workExists landed
  endActs e repo work branch scratch (runDir home id)

theorem finishActs_last (project repo work branch scratch base : String) (landed : Bool)
    (keep home id : String) (workExists : Bool) :
    (finishActs project repo work branch scratch base landed keep home id workExists).getLast? =
      some (.inr ("rm", ["-rf", "--", runDir home id], none)) := by
  exact endActs_last _ _ _ _ _ _

/-- `(source, destDir)` pairs for copying evidence files into `keep/<id>/`. -/
def evidenceCopies (keep id scratch : String) : List (String × String) :=
  WorkRun.evidenceFiles.map fun f => (scratch ++ "/" ++ f, keepDest keep id)

theorem evidenceCopies_length (keep id scratch : String) :
    (evidenceCopies keep id scratch).length = WorkRun.evidenceFiles.length := by
  simp [evidenceCopies]

/-- Typed result of running a cleanup or evidence process: exit code, stdout, and stderr. -/
structure ProcResult where
  code : UInt32
  out : String := ""
  err : String := ""
  deriving DecidableEq, Repr

/-- Story 3.4.1: a removal attempt is not a retirement receipt. Worktrunk
may already have removed the checkout when Git is asked. Check both the
filesystem and Git's NUL-delimited register before retiring recovery data.
Assumes a truthful Git listing and a stable, exclusively owned run path. -/
def registryProc (repo : String) : Proc :=
  ("git", ["-C", repo, "worktree", "list", "--porcelain", "-z"], none)

def checkoutGone (work branch : String) (absent : Bool) (listing : ProcResult) : Bool :=
  let fields := listing.out.splitOn "\x00"
  work != "" && absent && listing.code == 0 && listing.out.startsWith "worktree " && listing.out.endsWith "\x00\x00" &&
    !fields.contains ("worktree " ++ work) && !fields.contains ("branch refs/heads/" ++ branch)

theorem checkoutGone_iff (work branch : String) (absent : Bool) (listing : ProcResult) :
    checkoutGone work branch absent listing = true ↔
    work ≠ "" ∧ absent = true ∧ listing.code = 0 ∧ listing.out.startsWith "worktree " = true ∧
    listing.out.endsWith "\x00\x00" = true ∧
    "worktree " ++ work ∉ listing.out.splitOn "\x00" ∧
    "branch refs/heads/" ++ branch ∉ listing.out.splitOn "\x00" := by
  simp [checkoutGone, and_assoc]

private def remaining : ProcResult := ⟨0,"worktree /clone\x00HEAD abc\x00branch refs/heads/main\x00\x00",""⟩
#guard checkoutGone "/work" "agent/task" true remaining
#guard !checkoutGone "" "agent/task" true remaining
#guard !checkoutGone "/work" "agent/task" false remaining
#guard !checkoutGone "/clone" "agent/task" true remaining
#guard !checkoutGone "/work" "main" true remaining
#guard !checkoutGone "/work" "agent/task" true {remaining with code := 1}
#guard !checkoutGone "/work" "agent/task" true {remaining with out := ""}

def confirmRetirement (metadata : System.FilePath → IO IO.FS.Metadata) (run : Proc → IO ProcResult)
    (repo work branch : String) : IO (Except String Unit) := do
  let absent ← try
    discard (metadata work)
    pure false
  catch e => pure (match e with | .noFileOrDirectory .. => true | _ => false)
  let listing ← run (registryProc repo)
  if checkoutGone work branch absent listing then return .ok ()
  return .error s!"checkout retirement unconfirmed for {work} ({branch}); scratch and run record retained"

/-- Convert a process result for `proc` into `Except String Unit`, failing on nonzero exit code. -/
def procExcept (proc : Proc) (res : ProcResult) : Except String Unit :=
  if res.code == 0 then .ok ()
  else
    let target := proc.2.1.getLast?.getD proc.1
    .error s!"{proc.1} failed on {target} (exit {res.code}): {trim res.err}"

theorem procExcept_ok (proc : Proc) (out err : String) :
    procExcept proc { code := 0, out, err } = .ok () := rfl

theorem procExcept_nonzero (proc : Proc) (res : ProcResult) (h : res.code ≠ 0) :
    procExcept proc res =
      .error s!"{proc.1} failed on {proc.2.1.getLast?.getD proc.1} (exit {res.code}): {trim res.err}" := by
  simp [procExcept, h]

/-- The `(rm, cp)` process pair used to copy an existing scratch `journals` directory into `keep/<id>/`. -/
def journalCopyProcs (keep id scratch : String) : Proc × Proc :=
  let dest := keepDest keep id
  let jsrc := scratchPath scratch "journals"
  (("rm", ["-rf", "--", s!"{dest}/journals"], none),
   ("cp", ["-a", jsrc, dest], none))

/-- Copy an existing scratch `journals` directory into `keep/<id>/`, failing closed if `rm` or `cp -a` exits nonzero. -/
def keepJournal {m : Type → Type} [Monad m]
    (runProc : Proc → m ProcResult)
    (keep id scratch : String) : m (Except String Unit) := do
  let (rmProc, cpProc) := journalCopyProcs keep id scratch
  match procExcept rmProc (← runProc rmProc) with
  | .error why => pure (.error why)
  | .ok () => pure (procExcept cpProc (← runProc cpProc))

theorem keepJournal_cp_failure {m : Type → Type} [Monad m] [LawfulMonad m]
    (runProc : Proc → m ProcResult) (keep id scratch : String)
    (rmOut rmErr : String) (cpRes : ProcResult)
    (hrm : runProc (journalCopyProcs keep id scratch).1 = pure { code := 0, out := rmOut, err := rmErr })
    (hcp : runProc (journalCopyProcs keep id scratch).2 = pure cpRes)
    (_hfail : cpRes.code ≠ 0) :
    keepJournal runProc keep id scratch =
      pure (procExcept (journalCopyProcs keep id scratch).2 cpRes) := by
  simp [keepJournal, hrm, hcp, procExcept_ok]

theorem keepJournal_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (runProc : Proc → m ProcResult) (keep id scratch : String)
    (rmOut rmErr cpOut cpErr : String)
    (hrm : runProc (journalCopyProcs keep id scratch).1 = pure { code := 0, out := rmOut, err := rmErr })
    (hcp : runProc (journalCopyProcs keep id scratch).2 = pure { code := 0, out := cpOut, err := cpErr }) :
    keepJournal runProc keep id scratch = pure (.ok ()) := by
  simp [keepJournal, hrm, hcp, procExcept_ok]

#guard (Id.run (keepJournal
  (fun p => if p.1 == "cp" then { code := 1, err := "cp failed" } else { code := 0 })
  "/k" "id" "/s")).toOption.isNone

#guard (Id.run (keepJournal (fun _ => { code := 0 }) "/k" "id" "/s")).toOption.isSome

/-- Whether an end step is required to succeed before `rmRunDir` can erase the run record,
and whether its own failure makes `finish` / `reap` report nonzero.
Worktrunk and Git removal attempts can overlap. Their observed postcondition,
not either exit code, must succeed before scratch or the run record is retired. -/
def endStepRequired : WorkRun.Step → Bool
  | .keepEvidence | .confirmCheckout => true
  | .rmScratch => true
  | .rmRunDir => true
  | _ => false

theorem endStepRequired_keepEvidence : endStepRequired .keepEvidence = true := rfl
theorem endStepRequired_checkout : endStepRequired .confirmCheckout = true := rfl
theorem endStepRequired_rmScratch : endStepRequired .rmScratch = true := rfl
theorem endStepRequired_rmRunDir : endStepRequired .rmRunDir = true := rfl
theorem endStepRequired_rmdirWt : endStepRequired .rmdirWt = false := rfl

/-- Ordered `(step, act)` pairs for `finish` and `reap`, preserving the typed `WorkRun.Step`
alongside its `endAct` so the interpreter can check `endStepRequired` without parsing strings. -/
def finishStepActs (project repo work branch scratch base : String) (landed : Bool)
    (keep home id : String) (workExists : Bool) : List (WorkRun.Step × Sum Nat Proc) :=
  let e := endIn project repo work base scratch keep home workExists landed
  (WorkRun.steps e).map fun s => (s, endAct repo work branch scratch (runDir home id) s)

theorem finishStepActs_map_snd (project repo work branch scratch base : String) (landed : Bool)
    (keep home id : String) (workExists : Bool) :
    (finishStepActs project repo work branch scratch base landed keep home id workExists).map Prod.snd =
      finishActs project repo work branch scratch base landed keep home id workExists := by
  simp [finishStepActs, finishActs, endActs]

/-- Interpret `finishStepActs` sequentially, stopping at the first required step whose file action
or process returns a nonzero/error result and returning an error naming the target path; best-effort
steps ignore failures. -/
def runEndStepActs {m : Type → Type} [Monad m]
    (runFile : Nat → m (Except String Unit))
    (runProc : Proc → m ProcResult)
    : List (WorkRun.Step × Sum Nat Proc) → m (Except String Unit)
  | [] => pure (.ok ())
  | (step, .inl k) :: rest => do
    match ← runFile k with
    | .error why =>
      if endStepRequired step then pure (.error why)
      else runEndStepActs runFile runProc rest
    | .ok () => runEndStepActs runFile runProc rest
  | (step, .inr proc) :: rest => do
    let result ← runProc proc
    match procExcept proc result with
    | .error why =>
      if endStepRequired step then pure (.error why)
      else runEndStepActs runFile runProc rest
    | .ok () => runEndStepActs runFile runProc rest

/-- A failed required removal returns the error independently of the tail.
In particular a failed scratch removal cannot execute the following record deletion. -/
theorem required_failure_stops {m : Type → Type} [Monad m] [LawfulMonad m]
    (runFile : Nat → m (Except String Unit)) (runProc : Proc → m ProcResult)
    (step : WorkRun.Step) (proc : Proc) (rest : List (WorkRun.Step × Sum Nat Proc))
    (rc : UInt32) (out err : String) (required : endStepRequired step = true)
    (failed : rc ≠ 0) (reply : runProc proc = pure { code := rc, out, err }) :
    runEndStepActs runFile runProc ((step, .inr proc) :: rest) =
      pure (.error s!"{proc.1} failed on {proc.2.1.getLast?.getD proc.1} (exit {rc}): {trim err}") := by
  simp [runEndStepActs, reply, procExcept, failed, required]

/-- A failed required file step (such as `keepEvidence`) stops cleanup before `rmScratch` or `rmRunDir`. -/
theorem required_file_failure_stops {m : Type → Type} [Monad m] [LawfulMonad m]
    (runFile : Nat → m (Except String Unit)) (runProc : Proc → m ProcResult)
    (step : WorkRun.Step) (k : Nat) (rest : List (WorkRun.Step × Sum Nat Proc))
    (why : String) (required : endStepRequired step = true)
    (reply : runFile k = pure (.error why)) :
    runEndStepActs runFile runProc ((step, .inl k) :: rest) = pure (.error why) := by
  simp [runEndStepActs, reply, required]

/-- A best-effort step like `rmdirWt` failing with a nonzero exit code does not stop `runEndStepActs`. -/
theorem runEndStepActs_rmdirWt_continues
    (runFile : Nat → Id (Except String Unit))
    (runProc : Proc → Id ProcResult)
    (proc : Proc) (rest : List (WorkRun.Step × Sum Nat Proc)) :
    runEndStepActs runFile runProc ((.rmdirWt, .inr proc) :: rest) =
      runEndStepActs runFile runProc rest := by
  dsimp [runEndStepActs, bind]
  cases procExcept proc (runProc proc) <;> simp [endStepRequired]

#guard (Id.run (runEndStepActs (fun _ => pure (.ok ()))
  (fun p => if p.1 == "rm" && p.2.1.getLast? == some "/s" then { code := 1, err := "denied" } else { code := 0 })
  (finishStepActs "p" "/r" "/w" "b" "/s" "base" false "/k" "/h" "id" false))).toOption.isNone

#guard (Id.run (runEndStepActs (fun _ => pure (.ok ()))
  (fun p => if p.1 == "rmdir" then { code := 1, err := "not empty" } else { code := 0 })
  (finishStepActs "p" "/r" "/w" "b" "/s" "base" false "/k" "/h" "id" false))).toOption.isSome

#guard (Id.run (runEndStepActs (fun _ => pure (.ok ()))
  (fun p => if p.1 == "rm" && p.2.1.getLast? == some "/h/runs/id" then { code := 1, err := "busy" } else { code := 0 })
  (finishStepActs "p" "/r" "/w" "b" "/s" "base" false "/k" "/h" "id" false))).toOption.isNone

#guard (Id.run (runEndStepActs
  (fun k => if k == 1 then pure (.error "cp failed") else pure (.ok ()))
  (fun _ => pure { code := 0 })
  (finishStepActs "p" "/r" "/w" "b" "/s" "base" false "/k" "/h" "id" false))).toOption.isNone

#guard (Id.run (runEndStepActs
  (fun k => if k == 1 then pure (.error "cp failed") else pure (.ok ()))
  (fun _ => pure { code := 0 })
  (finishStepActs "p" "/r" "/w" "b" "/s" "base" false "off" "/h" "id" false))).toOption.isSome

end LungSpec.WorkSteps
