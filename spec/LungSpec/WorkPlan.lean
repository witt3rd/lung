import LeanJson.Compat
import LungSpec.WorkItem
import LungSpec.WorkProfile
import LungSpec.WorkBranch
import LungSpec.WorkEnv
import LungSpec.WorkPrompt
import LungSpec.WorkSpec
import LungSpec.MemoryBanks
/-! # LungSpec.WorkPlan: the worker's plan, assembled from the landed specs (decision 0043, slice 3; roadmap section 3)

TODAY `pool/claim` holds the worker's plan in a few hundred lines of shell: it reads the item with a `jq` per field, the profile with a `jq` per number (and defaults the missing ones), picks the branch
with a loop, builds the agent's environment, the prompt and the orchestrator's spec. Each piece is now a landed pure function; this module is the ONE place that composes them, and `Lung.WorkPlanCheck` compares it, case by case, with the same functions called one by one.

* `Facts`: what only the host knows and no JSON holds: the task id, the host (the mesh the agent's `LUNG_MESH` names), the scratch, workdir and journal paths, the `lung` binary path, the lander command,
  the agent's command and its working directory, plus the three things the pieces need that the shell reads off the machine: the branch names already taken (`taken`), the router's
  answer (`route`) and the deadline in milliseconds. The `lung` binary path is the caller's, for building the agent's command; `plan` does not read it.
* `Plan`: the branch (`WorkBranch.pick` over `agent/<task id>`), the agent's environment (`WorkEnv.agentEnv`, orchestrated), the prompt (`WorkPrompt.prompt` of the decoded item) and the orchestrator's input
  (`WorkSpec.spec`, its fuse the exact picodollars of the profile's fuse text).
* `plan item profile cls f`: decode the item (`WorkItem.decode`), authorize the item budget under the routed class (`WorkProfile.profileForTask`), read the fuse text as picodollars (`WorkPrompt.picoOfUsd`), then call
  the landed functions. The first refusal, in that order, is the answer: `Refusal.item`, `Refusal.profile`, `Refusal.fuse` (a fuse text that is not an exact decimal). No default is ever put in place of one.

Proved: `plan_branch` (the branch is `WorkBranch`'s for the task id), `plan_spec_carries` (the spec's `taskId` is the task id and its `prompt` is the plan's), `plan_refuses_item` and
`plan_refuses_profile` (a refusal of the decoding is the plan's refusal, never replaced by another) and `plan_deterministic` (the same inputs give the same plan), each beside a non-vacuity witness
(`plan_branch_witness`, `plan_spec_carries_witness`, `plan_refuses_item_witness`, `plan_refuses_profile_witness`, `plan_deterministic_witness`).

**Memory (slice 10, decision 0073; S8).** The host profile may carry a `memory` object (`WorkProfile.memoryOf`, `MemoryBanks.Rule`); `memoryMembersOf` turns it, the item's project, and (when provided) the run id into `LUNG_MEMORY=1`,
`LUNG_MEMORY_PROFILE=<json>`, and `LUNG_RUN_ID=<item.id>`, which `plan` appends AFTER `WorkEnv.agentEnv` (so nothing in the profile's own `agent_env` overrides them). **Absent is today** (`memoryMembersOf_absent`, `plan_env_off`: the plan's environment is
`agentEnv` and nothing else); a `memory` object that is not usable, or whose identity bank collides with a derived bank, is a profile refusal, never a silent off. The members carry the NAME of the token's variable and never a
token (`MemoryBanks`); they are no harness key (`memoryMembersOf_no_harness`).

Not proved: that the pieces agree with the shell (each landed module has its own suite), and that the agent's command, the lander's command and the paths are what the host runs (they are the caller's facts). -/
namespace LungSpec.WorkPlan
open LeanJson.Compat

/-- What only the host knows. -/
structure Facts where
  /-- The item's id: `LUNG_INSTANCE`, the spec's `taskId`, the branch's name. -/
  taskId : String
  /-- The host's mesh: the value of `LUNG_MESH` (the shell's `:-` substitution is the caller's). -/
  host : String
  /-- The run's scratch directory. -/
  scratch : String
  /-- The worktree. -/
  workdir : String
  /-- The journal file. -/
  journal : String
  /-- The `lung` binary's path (for the caller's agent command; `plan` does not read it). -/
  lungBin : String
  /-- The lander's command, words separated by single spaces. -/
  landCmd : String
  /-- The agent's argv. -/
  agentCommand : List String
  /-- The agent's working directory. -/
  agentCwd : String
  /-- The branch names the repository already has. -/
  taken : List String
  /-- The router's answer, when the router ran. -/
  route : Option WorkEnv.Route
  /-- The deadline, in milliseconds since the epoch. -/
  deadlineMs : Nat

/-- Why no plan: the item, the profile, or the fuse text is refused. -/
inductive Refusal where
  /-- The pool item is refused by `WorkItem.decode`. -/
  | item (r : WorkItem.Refusal)
  /-- The profile or task budget is refused by `WorkProfile.profileForTask`. -/
  | profile (r : WorkProfile.Refusal)
  /-- The fuse text is not an exact decimal dollar amount (`WorkPrompt.picoOfUsd` is none). -/
  | fuse (text : String)
  deriving DecidableEq, Repr

/-- The worker's plan. -/
structure Plan where
  /-- The branch the worker's worktree is made on. -/
  branch : String
  /-- The agent's environment, in `env`'s assignment order. -/
  env : List (String × String)
  /-- The agent's prompt. -/
  prompt : String
  /-- The orchestrator's input spec. -/
  spec : Json

/-- The run-id environment variable name (`MemoryRetain.runIdVar`). -/
def runIdVar : String := "LUNG_RUN_ID"

/-- **The memory members for an item**: the profile's `memory` rule (`WorkProfile.memoryOf`) attached to the item's project (`MemoryBanks.attach`: class, domain, identity), as `LUNG_MEMORY`, `LUNG_MEMORY_PROFILE`, and (when `runId` is non-empty) `LUNG_RUN_ID`; none for no rule. An identity bank
that is the class or the domain bank (the same bank twice) refuses, naming `memory.identity_bank`. -/
def memoryMembersOf (profile : Json) (project : String) (runId : String := "") : Except WorkProfile.Refusal (List (String × String)) :=
  match WorkProfile.memoryOf profile with
  | .error r => .error r
  | .ok none => .ok []
  | .ok (some r) =>
    match MemoryBanks.attach r project with
    | none => .error (.wrongType "memory.identity_bank")
    | some a => .ok (MemoryBanks.members (some r) (some a) ++ (if runId.isEmpty then [] else [(runIdVar, runId)]))

/-- The branch for a task id: `WorkBranch.pick` over `agent/<id>`. -/
def branchOf (taken : List String) (taskId : String) : String := WorkBranch.pick taken ("agent/" ++ taskId)

/-- **The plan**: decode the item, read the profile for the class, read the fuse as picodollars, and assemble the rest from the landed functions. The first refusal is the answer. -/
def planWith (envOf : List (String × String) → List (String × Option String)) (item : Json) (profile : Json) (cls : Option String) (f : Facts)
    (memoryRunId : String) (membersOf : WorkEnv.Input → List (String × String) := WorkEnv.agentEnv) : Except Refusal Plan :=
  match WorkItem.decode item with
  | .error r => .error (.item r)
  | .ok it =>
    match WorkProfile.profileForTask item profile cls with
    | .error r => .error (.profile r)
    | .ok pr =>
      match WorkPrompt.picoOfUsd pr.fuseUsd with
      | none => .error (.fuse pr.fuseUsd)
      | some pico =>
        match memoryMembersOf profile it.project memoryRunId with
        | .error r => .error (.profile r)
        | .ok mem =>
          let env := membersOf
            { profile := pr, tid := f.taskId, mesh := f.host, scratch := f.scratch, orchestrated := true, route := f.route } ++ mem
          let prompt := WorkPrompt.prompt it.intent it.doneWhen it.files
          .ok { branch := branchOf f.taken f.taskId, env, prompt
                spec := WorkSpec.spec
                  { fusePico := pico, deadlineMs := f.deadlineMs, workdir := f.workdir, journal := f.journal, scratch := f.scratch,
                    taskId := f.taskId, prompt, landCmd := f.landCmd, agentCommand := f.agentCommand, agentCwd := f.agentCwd,
                    agentEnv := envOf env, taskKind := it.taskKind } }

/-- **The plan** with the spec's agent environment as the plain members (the first form of this module; `planWith` takes the builder the launch needs: `LungSpec.WorkLaunch.envList`). -/
def plan (item : Json) (profile : Json) (cls : Option String) (f : Facts) : Except Refusal Plan :=
  planWith (fun env => env.map (fun kv => (kv.1, some kv.2))) item profile cls f f.taskId

/-- **The branch is `WorkBranch`'s** for the task id (and the names the repository has). -/
theorem plan_branch (item profile : Json) (cls : Option String) (f : Facts) (p : Plan)
    (h : plan item profile cls f = .ok p) : p.branch = WorkBranch.pick f.taken ("agent/" ++ f.taskId) := by
  unfold plan planWith at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

/-- **The spec carries the task id and the plan's prompt**, verbatim. -/
theorem plan_spec_carries (item profile : Json) (cls : Option String) (f : Facts) (p : Plan)
    (h : plan item profile cls f = .ok p) :
    p.spec.getObjVal? "taskId" = .ok (Json.str f.taskId) ∧ p.spec.getObjVal? "prompt" = .ok (Json.str p.prompt) := by
  unfold plan planWith at h
  split at h
  · cases h
  · rename_i it _
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          unfold WorkSpec.spec WorkSpec.specWith
          exact ⟨(WorkSpec.spec_carries _).2.1, (WorkSpec.spec_carries _).1⟩

/-- **An item refusal is the plan's refusal**, whatever the profile and the facts. -/
theorem plan_refuses_item (item profile : Json) (cls : Option String) (f : Facts) (r : WorkItem.Refusal)
    (h : WorkItem.decode item = .error r) : plan item profile cls f = .error (.item r) := by
  unfold plan planWith; rw [h]

/-- **A profile refusal is the plan's refusal** when the item decodes, whatever the facts. -/
theorem plan_refuses_profile (item profile : Json) (cls : Option String) (f : Facts) (it : WorkItem.Item) (r : WorkProfile.Refusal)
    (hi : WorkItem.decode item = .ok it) (h : WorkProfile.profileForTask item profile cls = .error r) :
    plan item profile cls f = .error (.profile r) := by
  unfold plan planWith; rw [hi]; simp only []; rw [h]

/-- **The same inputs give the same plan**: two runs on equal inputs that both answer, answer the same plan, and refuse the same refusal. -/
theorem plan_deterministic (item item' profile profile' : Json) (cls cls' : Option String) (f f' : Facts)
    (hi : item = item') (hp : profile = profile') (hc : cls = cls') (hf : f = f') :
    plan item profile cls f = plan item' profile' cls' f' := by
  subst hi hp hc hf; rfl

/-! ## Memory -/

/-- **No `memory` key, no memory members** (and no refusal), whatever the project and run id. -/
theorem memoryMembersOf_absent (profile : Json) (project : String) (h : WorkProfile.fieldOf profile "memory" = none) (runId : String := "") :
    memoryMembersOf profile project runId = .ok [] := by
  unfold memoryMembersOf
  rw [WorkProfile.memoryOf_absent profile h]

/-- **The memory members are no harness key**: `LUNG_MEMORY`, `LUNG_MEMORY_PROFILE`, and (when present) `LUNG_RUN_ID`, never `LUNG_TASK_…`. -/
theorem memoryMembersOf_no_harness (profile : Json) (project : String) (runId : String := "") (ms : List (String × String))
    (h : memoryMembersOf profile project runId = .ok ms) :
    ∀ kv ∈ ms, WorkEnv.startsWith WorkEnv.taskPrefix kv.1 = false := by
  intro kv hkv
  have hk : kv.1 ∈ ms.map Prod.fst := List.mem_map.2 ⟨kv, hkv, rfl⟩
  unfold memoryMembersOf at h
  split at h
  · cases h
  · cases h; simp at hk
  · split at h
    · cases h
    · cases h
      simp only [List.map_append, List.mem_append] at hk
      rcases hk with hk | hk
      · rcases MemoryBanks.members_keys (some _) (some _) with hm | hm
        · rw [hm] at hk; simp at hk
        · rw [hm] at hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with hk | hk <;> rw [hk] <;> decide
      · by_cases he : runId.isEmpty = true
        · simp [he] at hk
        · simp [he, runIdVar] at hk
          rw [hk]; decide

/-- **The memory member keys**: empty when absent, or `["LUNG_MEMORY", "LUNG_MEMORY_PROFILE"]` (empty `runId`), or `["LUNG_MEMORY", "LUNG_MEMORY_PROFILE", "LUNG_RUN_ID"]` (non-empty `runId`). -/
theorem memoryMembersOf_keys (profile : Json) (project runId : String) (ms : List (String × String))
    (h : memoryMembersOf profile project runId = .ok ms) :
    ms = [] ∨
      ms.map Prod.fst = ["LUNG_MEMORY", "LUNG_MEMORY_PROFILE"] ++ (if runId.isEmpty then [] else [runIdVar]) := by
  unfold memoryMembersOf at h
  split at h
  · cases h
  · cases h; exact Or.inl rfl
  · split at h
    · cases h
    · cases h
      right
      by_cases he : runId.isEmpty = true <;>
        simp [MemoryBanks.members, MemoryBanks.switchVar, MemoryBanks.profileVar, he]

/-- **The run id is the item id**: when `memoryMembersOf` succeeds for a non-empty `runId` and produces a non-empty list, `(runIdVar, runId)` is in `ms` (at the end). -/
theorem memoryMembersOf_run_id_is_item (profile : Json) (project runId : String) (ms : List (String × String))
    (h : memoryMembersOf profile project runId = .ok ms) (hne : ms ≠ []) (hr : runId.isEmpty = false) :
    (runIdVar, runId) ∈ ms := by
  unfold memoryMembersOf at h
  split at h
  · cases h
  · cases h; exact absurd rfl hne
  · split at h
    · cases h
    · cases h
      simp [hr]

/-- **What the plan's environment is**: for every plan that was made, the item decoded, the profile was read for the class, the memory members were read, and the environment is `WorkEnv.agentEnv` followed by them. -/
theorem plan_env (item profile : Json) (cls : Option String) (f : Facts) (p : Plan) (h : plan item profile cls f = .ok p) :
    ∃ it pr mem, WorkItem.decode item = .ok it ∧ WorkProfile.profileForTask item profile cls = .ok pr ∧ memoryMembersOf profile it.project f.taskId = .ok mem ∧
      p.env = WorkEnv.agentEnv { profile := pr, tid := f.taskId, mesh := f.host, scratch := f.scratch, orchestrated := true, route := f.route } ++ mem := by
  unfold plan planWith at h
  split at h
  · cases h
  · rename_i it hit
    split at h
    · cases h
    · rename_i pr hpr
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i mem hmem
          cases h
          exact ⟨it, pr, mem, hit, hpr, hmem, rfl⟩

/-- **Off is today**: a plan for a profile with no `memory` key has exactly `WorkEnv.agentEnv` as its environment, byte for byte what it was before slice 10. -/
theorem plan_env_off (item profile : Json) (cls : Option String) (f : Facts) (p : Plan) (h : plan item profile cls f = .ok p)
    (hm : WorkProfile.fieldOf profile "memory" = none) :
    ∃ pr, WorkProfile.profileForTask item profile cls = .ok pr ∧
      p.env = WorkEnv.agentEnv { profile := pr, tid := f.taskId, mesh := f.host, scratch := f.scratch, orchestrated := true, route := f.route } := by
  obtain ⟨it, pr, mem, _, hpr, hmem, he⟩ := plan_env item profile cls f p h
  rw [memoryMembersOf_absent profile it.project hm f.taskId] at hmem
  cases hmem
  exact ⟨pr, hpr, by rw [he]; simp⟩

/-- **A memory profile is carried last**: with a usable rule the members `LUNG_MEMORY`, `LUNG_MEMORY_PROFILE`, and (when `f.taskId` is non-empty) `LUNG_RUN_ID` are the END of the environment, so no earlier member (the profile's own `agent_env` included) overrides them. -/
theorem plan_env_on (item profile : Json) (cls : Option String) (f : Facts) (p : Plan) (h : plan item profile cls f = .ok p) :
    ∃ mem, (mem = [] ∨ mem.map Prod.fst = ["LUNG_MEMORY", "LUNG_MEMORY_PROFILE"] ++ (if f.taskId.isEmpty then [] else [runIdVar])) ∧
      ∃ front, p.env = front ++ mem := by
  obtain ⟨it, pr, mem, _, _, hmem, he⟩ := plan_env item profile cls f p h
  refine ⟨mem, ?_, _, he⟩
  exact memoryMembersOf_keys profile it.project f.taskId mem hmem

/-! ## Witnesses: the hypotheses can hold -/

/-- A pool item for the witnesses. -/
def witnessItem : Json :=
  Json.mkObj [("intent", Json.str "fix it\n"), ("done_when", Json.str "it builds"), ("project", Json.str "lung")]

/-- A host profile for the witnesses: a model, the two numbers and a fuse of `2.5` dollars. -/
def witnessProfile : Json :=
  Json.mkObj [("model", Json.str "m"), ("calls_per_hour", (60 : Nat)), ("verify_rounds", (6 : Nat)), ("orchestrate_fuse_usd", Json.str "2.5")]

/-- The host's facts for the witnesses: `agent/t1` is already taken. -/
def witnessFacts : Facts :=
  { taskId := "t1", host := "/h/mesh.json", scratch := "/s", workdir := "/w", journal := "/s/j.jsonl", lungBin := "/b/lung",
    landCmd := ".land/land-direct", agentCommand := ["bash", "-c", "x"], agentCwd := "/w", taken := ["agent/t1"],
    route := none, deadlineMs := 1000 }

/-- `plan` answers on the witness inputs. -/
private theorem witnessItem_decode :
    WorkItem.decode witnessItem = .ok ⟨"fix it\n", "it builds", none, "lung", none, none, none, none⟩ := by
  rfl

private theorem witnessProfile_decode :
    WorkProfile.profileForTask witnessItem witnessProfile none = .ok { model := "m", callsPerHour := 60, verifyRounds := 6, fuseUsd := "2.5", allowanceUsd := "2.5" } := by
  rfl

private theorem witnessProfile_no_memory :
    WorkProfile.fieldOf witnessProfile "memory" = none := by
  rfl

theorem plan_ok_witness : ∃ p, plan witnessItem witnessProfile none witnessFacts = .ok p := by
  unfold plan planWith
  rw [witnessItem_decode]
  simp only [witnessProfile_decode]
  have hu : WorkPrompt.picoOfUsd "2.5" = some 2500000000000 := by decide +kernel
  simp only [hu]
  rw [memoryMembersOf_absent witnessProfile "lung" witnessProfile_no_memory witnessFacts.taskId]
  exact ⟨_, rfl⟩

/-- **`plan_branch` can apply**: the witness plan's branch is the first free name, `agent/t1-2`. -/
theorem plan_branch_witness : ∃ p, plan witnessItem witnessProfile none witnessFacts = .ok p ∧ p.branch = "agent/t1-2" := by
  obtain ⟨p, hp⟩ := plan_ok_witness
  refine ⟨p, hp, ?_⟩
  rw [plan_branch _ _ _ _ _ hp]
  decide +kernel

/-- **`plan_spec_carries` can apply**: the witness plan's spec holds the task id `t1`. -/
theorem plan_spec_carries_witness : ∃ p, plan witnessItem witnessProfile none witnessFacts = .ok p ∧ p.spec.getObjVal? "taskId" = .ok (Json.str "t1") := by
  obtain ⟨p, hp⟩ := plan_ok_witness
  exact ⟨p, hp, (plan_spec_carries _ _ _ _ _ hp).1⟩

/-- **`plan_refuses_item` can apply**: an item with no intent is refused as such. -/
theorem plan_refuses_item_witness :
    plan (Json.mkObj [("done_when", Json.str "d"), ("project", Json.str "lung")]) witnessProfile none witnessFacts
      = .error (.item (.missing "intent")) := by
  apply plan_refuses_item
  rfl

/-- **`plan_refuses_profile` can apply**: a good item with a profile that lacks `calls_per_hour` is refused as the profile is. -/
theorem plan_refuses_profile_witness :
    plan witnessItem (Json.mkObj [("model", Json.str "m"), ("orchestrate_fuse_usd", Json.str "5")]) none witnessFacts
      = .error (.profile (.missing "calls_per_hour")) := by
  apply plan_refuses_profile _ _ _ _ _ _ witnessItem_decode
  rfl

/-- **`plan_deterministic` can apply**: the witness inputs equal themselves, so two runs answer alike. -/
theorem plan_deterministic_witness :
    plan witnessItem witnessProfile none witnessFacts = plan witnessItem witnessProfile none witnessFacts :=
  plan_deterministic _ _ _ _ _ _ _ _ rfl rfl rfl rfl

/-- **A `task_kind` on the item propagates to the spec's `taskKind`**: when `it.taskKind = some k`, `p.spec.getObjVal? "taskKind" = .ok (Json.str k)`. -/
theorem plan_spec_carries_taskKind (item profile : Json) (cls : Option String) (f : Facts) (p : Plan)
    (it : WorkItem.Item) (k : String)
    (hi : WorkItem.decode item = .ok it) (htk : it.taskKind = some k)
    (h : plan item profile cls f = .ok p) :
    p.spec.getObjVal? "taskKind" = .ok (Json.str k) := by
  unfold plan planWith at h
  rw [hi] at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact WorkSpec.spec_taskKind_some _ k htk

theorem plan_spec_carries_taskKind_witness :
    ∃ p, plan (Json.mkObj [("intent", Json.str "fix it\n"), ("done_when", Json.str "it builds"), ("project", Json.str "lung"), ("task_kind", Json.str "plan_wave")])
      witnessProfile none witnessFacts = .ok p ∧ p.spec.getObjVal? "taskKind" = .ok (Json.str "plan_wave") := by
  let item := Json.mkObj [("intent", Json.str "fix it\n"), ("done_when", Json.str "it builds"), ("project", Json.str "lung"), ("task_kind", Json.str "plan_wave")]
  have hdec : WorkItem.decode item = .ok ⟨"fix it\n", "it builds", none, "lung", none, none, none, some "plan_wave"⟩ := rfl
  have hok : ∃ p, plan item witnessProfile none witnessFacts = .ok p := by
    unfold plan planWith
    rw [hdec]
    have hp : WorkProfile.profileForTask item witnessProfile none =
        .ok { model := "m", callsPerHour := 60, verifyRounds := 6, fuseUsd := "2.5", allowanceUsd := "2.5" } := rfl
    simp only [hp]
    have hu : WorkPrompt.picoOfUsd "2.5" = some 2500000000000 := by decide +kernel
    simp only [hu]
    rw [memoryMembersOf_absent witnessProfile "lung" witnessProfile_no_memory witnessFacts.taskId]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hok
  exact ⟨p, hp, plan_spec_carries_taskKind item witnessProfile none witnessFacts p _ "plan_wave" hdec rfl hp⟩

/-! ## Memory witnesses: on, off, refused -/

/-- The witness profile with the documented memory object (`WorkProfile.witnessMemory`; the documentation's example, in no host profile of the repository). -/
def witnessMemoryProfile : Json :=
  Json.mkObj [("model", Json.str "m"), ("calls_per_hour", (60 : Nat)), ("verify_rounds", (6 : Nat)), ("orchestrate_fuse_usd", Json.str "2.5"), ("memory", WorkProfile.witnessMemory)]

/-- **`plan_env_on` can apply**: the plan for the documented memory profile ends its environment with `LUNG_MEMORY`, `LUNG_MEMORY_PROFILE`, and `LUNG_RUN_ID`, in that order, with `LUNG_RUN_ID = witnessFacts.taskId`. -/
example : (match plan witnessItem witnessMemoryProfile none witnessFacts with
    | .ok p => (p.env.map Prod.fst).reverse.take 3
    | .error _ => []) = ["LUNG_RUN_ID", "LUNG_MEMORY_PROFILE", "LUNG_MEMORY"] := by decide +kernel

/-- **`memoryMembersOf_run_id_is_item` can apply**: on `witnessMemoryProfile` and `witnessFacts.taskId`, `LUNG_RUN_ID` carries the item's id. -/
example : (match memoryMembersOf witnessMemoryProfile "lung" witnessFacts.taskId with
    | .ok ms => (runIdVar, witnessFacts.taskId) ∈ ms
    | .error _ => false) = true := by decide +kernel

/-- **`plan_env_off` can apply**: the profile of the other witnesses has no `memory` key, the members are none, and the environment carries neither variable. -/
example : memoryMembersOf witnessProfile "lung" = .ok [] := memoryMembersOf_absent _ _ witnessProfile_no_memory
example : (match plan witnessItem witnessProfile none witnessFacts with
    | .ok p => (p.env.map Prod.fst).contains "LUNG_MEMORY" || (p.env.map Prod.fst).contains "LUNG_MEMORY_PROFILE"
    | .error _ => true) = false := by decide +kernel

/-- The banks are the project's: the same profile for another project gives other domain banks in the members, the class bank unchanged (the profile object, by `MemoryBanks.attach`). -/
example : (MemoryBanks.attach MemoryBanks.witnessRule "lung").map (·.banks) = some ["lung-class-coder", "lung-domain-lung"] ∧
    (MemoryBanks.attach MemoryBanks.witnessRule "other").map (·.banks) = some ["lung-class-coder", "lung-domain-other"] := by decide +kernel

/-- **An unusable memory object refuses the plan**, never a silent off: a token that is a value, not a name. -/
example : plan witnessItem (Json.mkObj [("model", Json.str "m"), ("calls_per_hour", (60 : Nat)), ("verify_rounds", (6 : Nat)), ("orchestrate_fuse_usd", Json.str "2.5"),
    ("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "sk-secret"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-")])]) none witnessFacts
    = .error (.profile (.wrongType "memory.token_env")) := by
  unfold plan planWith
  rw [witnessItem_decode]
  have hp : WorkProfile.profileForTask witnessItem (Json.mkObj [("model", Json.str "m"), ("calls_per_hour", Json.num (JsonNumber.fromNat 60)), ("verify_rounds", Json.num (JsonNumber.fromNat 6)), ("orchestrate_fuse_usd", Json.str "2.5"),
    ("memory", Json.mkObj [("url", Json.str "u"), ("token_env", Json.str "sk-secret"), ("zdr", Json.bool false), ("profile", Json.str "p"), ("class_prefix", Json.str "c-"), ("domain_prefix", Json.str "d-")])]) none = .ok { model := "m", callsPerHour := 60, verifyRounds := 6, fuseUsd := "2.5", allowanceUsd := "2.5" } := by rfl
  simp only [hp]
  have hu : WorkPrompt.picoOfUsd "2.5" = some 2500000000000 := by decide +kernel
  simp only [hu]
  rfl

end LungSpec.WorkPlan
