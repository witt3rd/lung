import Lean.Data.Json
import LungSpec.WorkEnv
import LungSpec.PoolSession
/-! # WorkRun: the pure decisions of `lung-work`, the pool worker's interpreter (decision 0043, slice 5; decision 0047)

`Lung.WorkMain` reads files, runs processes and writes files; this module is everything it used to CHOOSE, as total functions with theorems and a witness beside each. The interpreter
asks them and does what they answer. Six groups:

1. **The route** (`routeOf`): the router's answer as the agent's `WorkEnv.Route` and the class it chose. An answer with no model (or an empty one) is "the router did not answer": the host's
   configured route and no class. Theorems: `routeOf_answered`, `routeOf_unanswered`, `routeOf_cache_read`, `routeOf_cache_class`.
2. **The lander command** (`landCmd`): the host's `landers.<project>`, else `.land/land-direct` when that file is executable in the worktree, else `scripts/land-direct`. Theorems:
   `landCmd_host`, `landCmd_vendored`, `landCmd_default`.
3. **The layout**: `foreignWork` (the worktree path of a foreign project), `taskIdOf` (the task id of a branch), `journalPath` (`journalPath_eq`: the writer's `PoolSession.journalName`), `toolPath` and `roPath` (the project's `PATH` and read-only list),
   `pathPrefix` (the worker's `PATH` for a child), `ambientNames` (the variable names of `env -0`). Theorems: `taskIdOf_agent`, `toolPath_nil`, `toolPath_single`, `roPath_nil`,
   `pathPrefix_none`, `pathPrefix_some`, `mem_ambientNames`.
4. **The report** (`lastLine`, `reportOf`, `passOn`, `landedOf`): the orchestrator's report is the LAST non-empty line of its stdout; it is passed on only when it parses as a JSON object; the item
   `landed` exactly when the report has a non-null `landed` member. Theorems: `lastLine_empty`, `passOn_obj`, `landedOf_obj`, `landedOf_none`, `landedOf_member`.
5. **The end** (`steps`, `evidenceFiles`, `retain`, `toPrune`, `prunes`): what `finish` keeps, which directory prunes (only the default one), the order and the conditions of the destroy steps.
   Theorems: `steps_last`, `steps_patch_first`, `branchDelete_only_landed_foreign`, `wtRemove_only_lung`, `pruneKept_only_default`, `keepEvidence_not_off`, `toPrune_short`, `toPrune_not_current`,
   `toPrune_mem`, `prunes_iff`, `evidenceFiles_nodup`.
6. **The seconds settings** (`secondsOr`): the profile's own number, else the default; the defaults live at the call sites and are docs/limits.md's "Worker time settings (lung-work)", each with the harm
   it prevents (a hung process holding a worktree). Theorems: `secondsOr_some`, `secondsOr_none`. The remaining small decisions are `member` (a non-null member of a JSON object), `isForeign`, `toolDir`,
   `deadlineMs` and `words`.

Not proved: that `Lean.Json.parse` reads a line the way the orchestrator wrote it, and that the real commands do what a `Step` names (that is `scripts/test_work.sh`, which runs the real tools). -/
namespace LungSpec.WorkRun
open Lean

/-! ## A non-null member -/

/-- **A member of a JSON object that is present and not `null`**: a missing member, a `null` member and a value that is not an object are all "no member". -/
def member (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

/-- A non-empty string, or nothing. -/
def keepNonEmpty (s : Option String) : Option String := s.filter (fun x => !x.isEmpty)

/-- A string that is empty is no string. -/
def nonEmpty (s : String) : Option String := if s.isEmpty then none else some s

theorem member_not_null (j : Json) (k : String) (v : Json) (h : member j k = some v) : v ≠ Json.null := by
  intro hv
  subst hv
  unfold member at h
  cases hg : j.getObjVal? k with
  | error e => rw [hg] at h; simp at h
  | ok w => rw [hg] at h; cases w <;> simp at h

/-- A missing member is no member. -/
example : (member (Json.mkObj [("a", Json.str "x")]) "b").isSome = false := by decide

/-- A `null` member is no member; a present one is. -/
example : (member (Json.mkObj [("a", Json.null)]) "a").isSome = false ∧ (member (Json.mkObj [("a", Json.str "x")]) "a").isSome = true := by decide

/-- A value that is not an object has no member. -/
theorem member_nonobj (k : String) : member (Json.str "x") k = none ∧ member Json.null k = none := ⟨rfl, rfl⟩

/-! ## Splitting at one character -/

/-- The pieces of a character list between the occurrences of `c` (structural, so it reduces: `decide` can check it). -/
def splitChar (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    match splitChar c xs with
    | [] => [[]]
    | h :: t => if x = c then [] :: h :: t else (x :: h) :: t

/-- The pieces of a string between the occurrences of the character `c`. -/
def splitOnC (c : Char) (s : String) : List String := (splitChar c s.toList).map String.ofList

example : splitOnC ' ' "a  b c" = ["a", "", "b", "c"] := by decide

example : splitOnC '=' "B=x=y" = ["B", "x", "y"] := by decide

/-! ## 1. The route -/

/-- The router's answer, field by field as the router printed it (a missing or non-string field is absent). -/
structure Answer where
  /-- The routed model; absent or empty means the router did not answer. -/
  model : Option String := none
  /-- The class it chose. -/
  cls : Option String := none
  /-- The reasoning level it chose. -/
  reasoning : Option String := none

/-- What the host profile itself says: its `model` and its `agent_env.LUNG_REASONING`. -/
structure Host where
  /-- The profile's model. -/
  model : String
  /-- The profile's `agent_env.LUNG_REASONING`, when it names one. -/
  reasoning : Option String := none

/-- **The router's answer as the agent's route, and the class it chose.** With a model the answer is the route (its reasoning when non-empty, the cache word of the chosen class's entry, read through
`cacheOf` only for a class that was chosen); without one the router did not answer: the host's own model and reasoning, no cache word, no class. -/
def routeOf (h : Host) (cacheOf : String → Option String) (a : Answer) : WorkEnv.Route × Option String :=
  let model := a.model.getD ""
  if model.isEmpty then
    ({ model := h.model, reasoning := keepNonEmpty h.reasoning, cache := none }, none)
  else
    let cls := keepNonEmpty a.cls
    ({ model, reasoning := keepNonEmpty a.reasoning, cache := cls.bind cacheOf }, cls)

/-- **An answer with a model gives that model.** -/
theorem routeOf_answered (h : Host) (cacheOf : String → Option String) (a : Answer) (m : String)
    (hm : a.model = some m) (hne : m.isEmpty = false) : (routeOf h cacheOf a).1.model = m := by
  unfold routeOf
  simp [hm, hne]

/-- **An answer with no model gives the profile's route and no class.** -/
theorem routeOf_unanswered (h : Host) (cacheOf : String → Option String) (a : Answer) (hm : (a.model.getD "").isEmpty = true) :
    routeOf h cacheOf a = ({ model := h.model, reasoning := keepNonEmpty h.reasoning, cache := none }, none) := by
  unfold routeOf
  simp [hm]

/-- **The cache word is read only when a class was chosen**: it is `cacheOf` of the class, and nothing without one. -/
theorem routeOf_cache_read (h : Host) (cacheOf : String → Option String) (a : Answer) :
    (routeOf h cacheOf a).1.cache = (routeOf h cacheOf a).2.bind cacheOf := by
  unfold routeOf
  by_cases hm : (a.model.getD "").isEmpty = true <;> simp [hm]

/-- A cache word implies a class. -/
theorem routeOf_cache_class (h : Host) (cacheOf : String → Option String) (a : Answer) (w : String)
    (hc : (routeOf h cacheOf a).1.cache = some w) : (routeOf h cacheOf a).2.isSome = true := by
  rw [routeOf_cache_read] at hc
  cases hk : (routeOf h cacheOf a).2 with
  | none => rw [hk] at hc; simp at hc
  | some k => rfl

/-- Non-vacuity: an answered route with a class takes that class's cache word; an unanswered one takes the host's model and no class. -/
example : routeOf ⟨"base", some "high"⟩ (fun k => if k = "everyday" then some "breakpoint" else none) ⟨some "routed/m", some "everyday", some "low"⟩
    = ({ model := "routed/m", reasoning := some "low", cache := some "breakpoint" }, some "everyday") := by decide

example : routeOf ⟨"base", some "high"⟩ (fun _ => some "breakpoint") ⟨some "", some "everyday", some "low"⟩
    = ({ model := "base", reasoning := some "high", cache := none }, none) := by decide

/-! ## 2. The lander command -/

/-- **The lander command**: the host's `landers.<project>`, else `.land/land-direct` when that file is executable in the worktree, else `scripts/land-direct`. -/
def landCmd (host : Option String) (vendoredExec : Bool) : String :=
  match host with
  | some l => l
  | none => if vendoredExec then ".land/land-direct" else "scripts/land-direct"

theorem landCmd_host (l : String) (b : Bool) : landCmd (some l) b = l := rfl

theorem landCmd_vendored : landCmd none true = ".land/land-direct" := rfl

theorem landCmd_default : landCmd none false = "scripts/land-direct" := rfl

/-! ## 3. The layout -/

/-- The project that is the tool's own repository; every other project is foreign. -/
def isForeign (project : String) : Bool := project != "lung"

/-- The agent's working directory: the worktree for the tool's own project, the tool checkout for a foreign one. -/
def toolDir (project work tool : String) : String := if isForeign project then tool else work

/-- The worktree of a foreign project: `<repo>.wt/agent-<tid>`. -/
def foreignWork (repo tid : String) : String := s!"{repo}.wt/agent-{tid}"

/-- The task id of a branch: the branch without its `agent/` prefix. -/
def taskIdOf (branch : String) : String := String.ofList (branch.toList.drop "agent/".length)

/-- **A branch `agent/<id>` has the task id `<id>`.** -/
theorem taskIdOf_agent (t : String) : taskIdOf ("agent/" ++ t) = t := by
  have h : ("agent/" ++ t).toList = "agent/".toList ++ t.toList := String.toList_append
  have hl : "agent/".toList.length = "agent/".length := by simp [String.length]
  unfold taskIdOf
  rw [h, ← hl, List.drop_left]
  exact String.ofList_toList

/-- The orchestrator's journal file, in the scratch's `journals`. -/
def journalPath (scratch tid : String) : String := s!"{scratch}/journals/task-{tid}.journal"

/-- **One string for the journal**: the reader's path (`WorkRun.journalPath scratch tid`) is the writer's name (`PoolSession.journalName`, which `scripts/task` writes and `test_task.sh` pins) under the
directory `WorkLaunch.seams` hands it as `LUNG_TASK_JOURNALS` (`<scratch>/journals`). -/
theorem journalPath_eq (s t : String) : journalPath s t = PoolSession.journalName (s ++ "/journals") t := by
  simp only [journalPath, PoolSession.journalName, String.append_assoc]
  rfl

example : journalPath "/scratch" "item-7" = PoolSession.journalName "/scratch/journals" "item-7" := journalPath_eq _ _
example : journalPath "/scratch" "item-7" = "/scratch/journals/task-item-7.journal" := by decide +kernel

/-- **The project's `PATH`**: each toolchain's `bin`, joined by `:`. -/
def toolPath (tools : List String) : String := ":".intercalate (tools.map (· ++ "/bin"))

/-- **The project's read-only list**: its toolchains and then its `ro` entries, joined by `:`. -/
def roPath (tools ro : List String) : String := ":".intercalate (tools ++ ro)

theorem toolPath_nil : toolPath [] = "" := rfl

theorem toolPath_single (t : String) : toolPath [t] = t ++ "/bin" := rfl

theorem roPath_nil : roPath [] [] = "" := rfl

/-- The `PATH` a child runs under: the project's tools before the worker's own `PATH`, or no change when the project has none. -/
def pathPrefix (xpath oldPath : String) : Option String := if xpath.isEmpty then none else some (xpath ++ ":" ++ oldPath)

theorem pathPrefix_none (old : String) : pathPrefix "" old = none := rfl

theorem pathPrefix_some (x old : String) (h : x.isEmpty = false) : pathPrefix x old = some (x ++ ":" ++ old) := by
  unfold pathPrefix; simp [h]

/-- **The ambient variable names** of `env -0` output: each NUL-separated entry's part before its first `=`, never empty. -/
def ambientNames (envOut : String) : List String :=
  (splitOnC '\x00' envOut).filterMap (fun kv => (splitOnC '=' kv).head?.filter (fun x => !x.isEmpty))

/-- **No ambient name is empty.** -/
theorem mem_ambientNames (envOut n : String) (h : n ∈ ambientNames envOut) : n.isEmpty = false := by
  unfold ambientNames at h
  obtain ⟨kv, -, hk⟩ := List.mem_filterMap.1 h
  cases hh : (splitOnC '=' kv).head? with
  | none => rw [hh] at hk; simp at hk
  | some x =>
    rw [hh] at hk
    simp only [Option.filter] at hk
    by_cases hx : (!x.isEmpty) = true
    · simp [hx] at hk; subst hk; simpa using hx
    · simp [hx] at hk

/-- Non-vacuity: the project's tools, and the ambient names of a small `env -0`. -/
example : toolPath ["/a", "/b"] = "/a/bin:/b/bin" ∧ roPath ["/a"] ["/r"] = "/a:/r" := by decide

example : taskIdOf "agent/item2-2" = "item2-2" := by decide

example : ambientNames "A=1\x00B=x=y\x00=z\x00" = ["A", "B"] := by decide

/-! ## 4. The report -/

/-- **The last non-empty line** of the orchestrator's stdout. -/
def lastLine (out : String) : Option String := ((splitOnC '\n' out).filter (fun l => !l.isEmpty)).getLast?

/-- Is the value a JSON object? -/
def isObj : Json → Bool
  | .obj _ => true
  | _ => false

/-- **The report**: the last non-empty line, when it parses as JSON. -/
def reportOf (out : String) : Option Json := (lastLine out).bind (fun l => (Json.parse l).toOption)

/-- **What is passed on**: the report only when it is a JSON object. -/
def passOn (r : Option Json) : Option Json := r.filter isObj

/-- **The item landed exactly when the report has a non-null `landed` member.** -/
def landedOf (r : Option Json) : Bool := (r.bind (member · "landed")).isSome

/-- No output has no last line. -/
theorem lastLine_empty : lastLine "" = none := by decide

/-- **Only an object is passed on.** -/
theorem passOn_obj (r : Option Json) (j : Json) (h : passOn r = some j) : isObj j = true := by
  unfold passOn at h
  cases r with
  | none => simp at h
  | some x => simp only [Option.filter] at h; split at h <;> simp_all

/-- **A landed report is an object**, so it is the one that is passed on. -/
theorem landedOf_obj (j : Json) (h : landedOf (some j) = true) : passOn (some j) = some j := by
  have ho : isObj j = true := by
    cases j with
    | obj _ => rfl
    | null => exact absurd h (by decide)
    | bool b => have : member (Json.bool b) "landed" = none := rfl; simp [landedOf, this] at h
    | num n => have : member (Json.num n) "landed" = none := rfl; simp [landedOf, this] at h
    | str s => have : member (Json.str s) "landed" = none := rfl; simp [landedOf, this] at h
    | arr a => have : member (Json.arr a) "landed" = none := rfl; simp [landedOf, this] at h
  simp [passOn, Option.filter, ho]

/-- No report did not land. -/
theorem landedOf_none : landedOf none = false := rfl

/-- **Landed means a non-null `landed` member.** -/
theorem landedOf_member (j : Json) (v : Json) (h : member j "landed" = some v) : landedOf (some j) = true := by
  unfold landedOf
  simp [h]

/-- Non-vacuity: a report with a `landed` sha landed and is passed on; one with `landed: null`, and one that is not an object, did not. -/
example : landedOf (some (Json.mkObj [("landed", Json.str "0123")])) = true ∧
    landedOf (some (Json.mkObj [("landed", Json.null)])) = false ∧ landedOf (some (Json.str "x")) = false := by decide

example : (passOn (some (Json.str "x"))).isSome = false ∧ (passOn (some (Json.mkObj []))).isSome = true := by decide

example : lastLine "progress\n{\"landed\":1}\n\n" = some "{\"landed\":1}" := by decide

/-! ## 5. The end -/

/-- **The evidence a run keeps** (each copied if it exists, on its own), then its `journals` directory. -/
def evidenceFiles : List String :=
  ["change.patch", "agent.out", "summary.json", "land.log", "review.json", "orch-spec.json", "orch-report.json", "orch.err", "trace.jsonl"]

theorem evidenceFiles_nodup : evidenceFiles.Nodup := by decide

/-- The default evidence directory keeps its newest runs (disk, docs/limits.md): the number kept. -/
def retain : Nat := 60

/-- **Which evidence directory prunes**: only the default one (`<home>/kept`); a chosen one (`LUNG_KEEP_RUN`) is never pruned. -/
def prunes (keep home : String) : Bool := keep == home ++ "/kept"

theorem prunes_iff (keep home : String) : prunes keep home = true ↔ keep = home ++ "/kept" := by
  unfold prunes
  simp

/-- Insert an entry into a list sorted newest first (structural, so `decide` reduces it). -/
def insertDesc (x : Int × String) : List (Int × String) → List (Int × String)
  | [] => [x]
  | y :: ys => if x.1 ≥ y.1 then x :: y :: ys else y :: insertDesc x ys

/-- Sort entries newest first. -/
def sortDesc : List (Int × String) → List (Int × String)
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

theorem mem_insertDesc (a x : Int × String) (l : List (Int × String)) : a ∈ insertDesc x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    by_cases h : x.1 ≥ y.1
    · simp [h]
    · simp [h, ih]
      constructor <;> intro hh <;> rcases hh with hh | hh | hh <;> simp [hh]

theorem mem_sortDesc (a : Int × String) (l : List (Int × String)) : a ∈ sortDesc l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, mem_insertDesc, ih]

theorem length_insertDesc (x : Int × String) (l : List (Int × String)) : (insertDesc x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    by_cases h : x.1 ≥ y.1
    · simp [h]
    · simp [h, ih]

theorem length_sortDesc (l : List (Int × String)) : (sortDesc l).length = l.length := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, length_insertDesc, ih]

/-- **The runs to remove**: the entries (modification time, path) sorted newest first, all but the first `retain`, never the current run's own directory. -/
def toPrune (entries : List (Int × String)) (current : String) : List String :=
  (((sortDesc entries).drop retain).map (·.2)).filter (fun p => p != current)

/-- **A directory of at most `retain` runs loses none.** -/
theorem toPrune_short (entries : List (Int × String)) (current : String) (h : entries.length ≤ retain) : toPrune entries current = [] := by
  unfold toPrune
  have hl : (sortDesc entries).length ≤ retain := by rw [length_sortDesc]; exact h
  rw [List.drop_of_length_le hl]
  rfl

/-- **The current run is never removed.** -/
theorem toPrune_not_current (entries : List (Int × String)) (current p : String) (h : p ∈ toPrune entries current) : p ≠ current := by
  unfold toPrune at h
  have := (List.mem_filter.1 h).2
  intro hp; subst hp; simp at this

/-- **Only an existing entry is removed.** -/
theorem toPrune_mem (entries : List (Int × String)) (current p : String) (h : p ∈ toPrune entries current) : ∃ t, (t, p) ∈ entries := by
  unfold toPrune at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1
  have h2 := List.mem_of_mem_drop he
  exact ⟨e.1, (mem_sortDesc e entries).1 h2⟩

/-- Non-vacuity: 62 runs of rising age lose the two oldest, and the current one is spared even when old. -/
example : toPrune ((List.range 62).map (fun i => (((i : Nat) : Int), toString i))) "99" = ["1", "0"] := by decide

example : toPrune ((List.range 62).map (fun i => (((i : Nat) : Int), toString i))) "0" = ["1"] := by decide

/-- One thing `finish` does, in the order it does it. -/
inductive Step where
  /-- Make `change.patch` from the worktree's unsaved work, before anything is removed. -/
  | keepPatch
  /-- Copy the evidence files into `keep/<id>/`. -/
  | keepEvidence
  /-- Prune the default evidence directory to its newest runs. -/
  | pruneKept
  /-- The tool's own project: clear the claim state of the branch (`scripts/wt config state vars clear`). -/
  | wtClear
  /-- The tool's own project: remove the worktree with `scripts/wt remove`. -/
  | wtRemove
  /-- `git worktree remove --force <work>`. -/
  | gitWorktreeRemove
  /-- `git worktree prune`. -/
  | gitWorktreePrune
  /-- `git branch -D <branch>`: the one place a branch is deleted. -/
  | branchDelete
  /-- Remove `<repo>.wt` when it is empty. -/
  | rmdirWt
  /-- Remove the scratch directory. -/
  | rmScratch
  /-- Remove the run record. -/
  | rmRunDir
  deriving DecidableEq, Repr

/-- What the end of a run knows: the project, which of the run's paths exist, the chosen evidence directory and whether the item landed. -/
structure EndIn where
  /-- The project. -/
  project : String
  /-- The clone is known. -/
  hasRepo : Bool
  /-- The worktree path is known. -/
  hasWork : Bool
  /-- The base commit is known. -/
  hasBase : Bool
  /-- The worktree exists on disk. -/
  workExists : Bool
  /-- The scratch path is known. -/
  hasScratch : Bool
  /-- The evidence directory: `off`, the default or a chosen one. -/
  keep : String
  /-- The worker's home. -/
  home : String
  /-- The orchestrator reported a landing. -/
  landed : Bool

/-- **The end of a run, as steps in order**: the patch first (it needs the worktree); the evidence unless the evidence is `off` or there is no scratch, pruned only in the default directory; with a
clone: the tool's own project removes its worktree through `scripts/wt`, then the git worktree and its prune, the branch only for a landed FOREIGN project, then the `.wt` directory; the scratch; the run
record last. Idempotent: every step tolerates its target being gone. -/
def steps (e : EndIn) : List Step :=
  (if e.hasWork && e.hasBase && e.workExists then [Step.keepPatch] else []) ++
  (if e.keep == "off" || !e.hasScratch then [] else Step.keepEvidence :: (if prunes e.keep e.home then [Step.pruneKept] else [])) ++
  (if e.hasRepo then
    (if e.project == "lung" then [Step.wtClear, Step.wtRemove] else []) ++ (if e.hasWork then [Step.gitWorktreeRemove] else []) ++ [Step.gitWorktreePrune] ++
    (if e.landed && e.project != "lung" then [Step.branchDelete] else []) ++ [Step.rmdirWt]
   else []) ++
  (if e.hasScratch then [Step.rmScratch] else []) ++ [Step.rmRunDir]

/-- **The run record goes last.** -/
theorem steps_last (e : EndIn) : (steps e).getLast? = some Step.rmRunDir := by
  unfold steps
  simp [List.getLast?_append]

/-- **The patch, when made, is the first step**: before anything is removed. -/
theorem steps_patch_first (e : EndIn) (h : Step.keepPatch ∈ steps e) : (steps e).head? = some Step.keepPatch := by
  unfold steps at h ⊢
  by_cases h1 : (e.hasWork && e.hasBase && e.workExists) = true <;> by_cases h2 : (e.keep == "off" || !e.hasScratch) = true <;>
    by_cases h3 : e.hasRepo = true <;> by_cases h4 : (e.project == "lung") = true <;> by_cases h5 : e.hasWork = true <;>
    by_cases h6 : (e.landed && e.project != "lung") = true <;> by_cases h7 : prunes e.keep e.home = true <;> by_cases h8 : e.hasScratch = true <;>
    simp_all [prunes_iff]

/-- **A branch is deleted only when a foreign project landed**: nothing else deletes one. -/
theorem branchDelete_only_landed_foreign (e : EndIn) (h : Step.branchDelete ∈ steps e) : e.landed = true ∧ e.project ≠ "lung" := by
  unfold steps at h
  by_cases h1 : (e.hasWork && e.hasBase && e.workExists) = true <;> by_cases h2 : (e.keep == "off" || !e.hasScratch) = true <;>
    by_cases h3 : e.hasRepo = true <;> by_cases h4 : (e.project == "lung") = true <;> by_cases h5 : e.hasWork = true <;>
    by_cases h6 : (e.landed && e.project != "lung") = true <;> by_cases h7 : prunes e.keep e.home = true <;> by_cases h8 : e.hasScratch = true <;>
    simp_all [prunes_iff]

/-- **The tool's own worktree is removed through `scripts/wt`**, and only for the tool's own project. -/
theorem wtRemove_only_lung (e : EndIn) (h : Step.wtRemove ∈ steps e) : e.project = "lung" := by
  unfold steps at h
  by_cases h1 : (e.hasWork && e.hasBase && e.workExists) = true <;> by_cases h2 : (e.keep == "off" || !e.hasScratch) = true <;>
    by_cases h3 : e.hasRepo = true <;> by_cases h4 : (e.project == "lung") = true <;> by_cases h5 : e.hasWork = true <;>
    by_cases h6 : (e.landed && e.project != "lung") = true <;> by_cases h7 : prunes e.keep e.home = true <;> by_cases h8 : e.hasScratch = true <;>
    simp_all [prunes_iff]

/-- **Only the default evidence directory is pruned.** -/
theorem pruneKept_only_default (e : EndIn) (h : Step.pruneKept ∈ steps e) : e.keep = e.home ++ "/kept" := by
  unfold steps at h
  by_cases h2 : (e.keep == "off" || !e.hasScratch) = true <;> by_cases h7 : prunes e.keep e.home = true <;>
    simp_all [prunes_iff]

/-- **`off` keeps nothing.** -/
theorem keepEvidence_not_off (e : EndIn) (h : Step.keepEvidence ∈ steps e) : e.keep ≠ "off" := by
  unfold steps at h
  by_cases h1 : (e.hasWork && e.hasBase && e.workExists) = true <;> by_cases h2 : (e.keep == "off" || !e.hasScratch) = true <;>
    by_cases h3 : e.hasRepo = true <;> by_cases h4 : (e.project == "lung") = true <;> by_cases h5 : e.hasWork = true <;>
    by_cases h6 : (e.landed && e.project != "lung") = true <;> by_cases h7 : prunes e.keep e.home = true <;> by_cases h8 : e.hasScratch = true <;>
    simp_all [prunes_iff]

/-- Non-vacuity: a landed foreign run with a worktree in the default directory takes every step in order; the tool's own project removes its worktree through `scripts/wt` and deletes no branch. -/
example : steps { project := "proj", hasRepo := true, hasWork := true, hasBase := true, workExists := true, hasScratch := true, keep := "/h/kept", home := "/h", landed := true }
    = [Step.keepPatch, Step.keepEvidence, Step.pruneKept, Step.gitWorktreeRemove, Step.gitWorktreePrune, Step.branchDelete, Step.rmdirWt, Step.rmScratch, Step.rmRunDir] := by decide

example : steps { project := "lung", hasRepo := true, hasWork := true, hasBase := true, workExists := true, hasScratch := true, keep := "off", home := "/h", landed := true }
    = [Step.keepPatch, Step.wtClear, Step.wtRemove, Step.gitWorktreeRemove, Step.gitWorktreePrune, Step.rmdirWt, Step.rmScratch, Step.rmRunDir] := by decide

example : steps { project := "", hasRepo := false, hasWork := false, hasBase := false, workExists := false, hasScratch := false, keep := "off", home := "/h", landed := false }
    = [Step.rmRunDir] := by decide

/-! ## 6. The seconds settings, and the small rest -/

/-- **A seconds setting**: the profile's own number, else the default the call site names. The defaults (`prep_s` 900, `build_s` 900, `wall_s` 900, `orchestrate_wall_s` 21600) are docs/limits.md's "Worker time
settings (lung-work)", each a timeout against a hung process holding a worktree, never a limit on what a model reads or produces. -/
def secondsOr (v : Option Nat) (dflt : Nat) : Nat := v.getD dflt

theorem secondsOr_some (n d : Nat) : secondsOr (some n) d = n := rfl

theorem secondsOr_none (d : Nat) : secondsOr none d = d := rfl

/-- **The orchestrator's deadline**: now plus its wall, in milliseconds. -/
def deadlineMs (nowMs wallSeconds : Nat) : Nat := nowMs + wallSeconds * 1000

theorem deadlineMs_ge (n w : Nat) : n ≤ deadlineMs n w := by unfold deadlineMs; omega

/-- **The prebuild targets**: the words of what the finish gate printed, none empty. -/
def words (s : String) : List String := (splitOnC ' ' s).filter (fun x => !x.isEmpty)

theorem mem_words (s x : String) (h : x ∈ words s) : x.isEmpty = false := by
  unfold words at h
  simpa using (List.mem_filter.1 h).2

example : words "a  b c" = ["a", "b", "c"] := by decide

example : deadlineMs 5 2 = 2005 := by decide

end LungSpec.WorkRun
