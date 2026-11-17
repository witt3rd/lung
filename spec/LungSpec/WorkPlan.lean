import LungSpec.WorkItem
import LungSpec.WorkProfile
import LungSpec.WorkBranch
import LungSpec.WorkEnv
import LungSpec.WorkPrompt
import LungSpec.WorkSpec
/-! # LungSpec.WorkPlan: the worker's plan, assembled from the landed specs (decision 0043, slice 3; roadmap section 3)

TODAY `pool/claim` holds the worker's plan in a few hundred lines of shell: it reads the item with a `jq` per field, the profile with a `jq` per number (and defaults the missing ones), picks the branch
with a loop, builds the agent's environment, the prompt and the orchestrator's spec. Each piece is now a landed pure function; this module is the ONE place that composes them, **unwired**: nothing in
`impl/` imports it, and `Lung.WorkPlanCheck` compares it, case by case, with the same functions called one by one.

* `Facts`: what only the host knows and no JSON holds: the task id, the host (the mesh the agent's `LUNG_MESH` names), the scratch, workdir and journal paths, the `lung` binary path, the lander command,
  the agent's command and its working directory, plus the four things the pieces need that the shell reads off the machine: the branch names already taken (`taken`), the session switch, the router's
  answer (`route`) and the deadline in milliseconds. The `lung` binary path is the caller's, for building the agent's command; `plan` does not read it.
* `Plan`: the branch (`WorkBranch.pick` over `agent/<task id>`), the agent's environment (`WorkEnv.agentEnv`, orchestrated), the prompt (`WorkPrompt.prompt` of the decoded item) and the orchestrator's input
  (`WorkSpec.spec`, its fuse the exact picodollars of the profile's fuse text).
* `plan item profile cls f`: decode the item (`WorkItem.decode`), read the profile for the routed class (`WorkProfile.profileOfClass`), read the fuse text as picodollars (`WorkPrompt.picoOfUsd`), then call
  the landed functions. The first refusal, in that order, is the answer: `Refusal.item`, `Refusal.profile`, `Refusal.fuse` (a fuse text that is not an exact decimal). No default is ever put in place of one.

Proved: `plan_branch` (the branch is `WorkBranch`'s for the task id), `plan_spec_carries` (the spec's `taskId` is the task id and its `prompt` is the plan's), `plan_refuses_item` and
`plan_refuses_profile` (a refusal of the decoding is the plan's refusal, never replaced by another) and `plan_deterministic` (the same inputs give the same plan), each beside a non-vacuity witness
(`plan_branch_witness`, `plan_spec_carries_witness`, `plan_refuses_item_witness`, `plan_refuses_profile_witness`, `plan_deterministic_witness`).

Not proved: that the pieces agree with the shell (each landed module has its own suite), and that the agent's command, the lander's command and the paths are what the host runs (they are the caller's facts). -/
namespace LungSpec.WorkPlan
open Lean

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
  /-- The host profile's `sessions` switch. -/
  session : Bool
  /-- The router's answer, when the router ran. -/
  route : Option WorkEnv.Route
  /-- The deadline, in milliseconds since the epoch. -/
  deadlineMs : Nat

/-- Why no plan: the item, the profile, or the fuse text is refused. -/
inductive Refusal where
  /-- The pool item is refused by `WorkItem.decode`. -/
  | item (r : WorkItem.Refusal)
  /-- The host profile is refused by `WorkProfile.profileOfClass`. -/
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

/-- The branch for a task id: `WorkBranch.pick` over `agent/<id>`. -/
def branchOf (taken : List String) (taskId : String) : String := WorkBranch.pick taken ("agent/" ++ taskId)

/-- **The plan**: decode the item, read the profile for the class, read the fuse as picodollars, and assemble the rest from the landed functions. The first refusal is the answer. -/
def planWith (envOf : List (String × String) → List (String × Option String)) (item : Json) (profile : Json) (cls : Option String) (f : Facts) : Except Refusal Plan :=
  match WorkItem.decode item with
  | .error r => .error (.item r)
  | .ok it =>
    match WorkProfile.profileOfClass profile cls with
    | .error r => .error (.profile r)
    | .ok pr =>
      match WorkPrompt.picoOfUsd pr.fuseUsd with
      | none => .error (.fuse pr.fuseUsd)
      | some pico =>
        let env := WorkEnv.agentEnv
          { profile := pr, tid := f.taskId, mesh := f.host, scratch := f.scratch, session := f.session, orchestrated := true, route := f.route }
        let prompt := WorkPrompt.prompt it.intent it.doneWhen it.files
        .ok { branch := branchOf f.taken f.taskId, env, prompt
              spec := WorkSpec.spec
                { fusePico := pico, deadlineMs := f.deadlineMs, workdir := f.workdir, journal := f.journal, scratch := f.scratch,
                  taskId := f.taskId, prompt, landCmd := f.landCmd, agentCommand := f.agentCommand, agentCwd := f.agentCwd,
                  agentEnv := envOf env } }

/-- **The plan** with the spec's agent environment as the plain members (the first form of this module; `planWith` takes the builder the launch needs: `LungSpec.WorkLaunch.envList`). -/
def plan (item : Json) (profile : Json) (cls : Option String) (f : Facts) : Except Refusal Plan :=
  planWith (fun env => env.map (fun kv => (kv.1, some kv.2))) item profile cls f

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
      · cases h; rfl

/-- **The spec carries the task id and the plan's prompt**, verbatim. -/
theorem plan_spec_carries (item profile : Json) (cls : Option String) (f : Facts) (p : Plan)
    (h : plan item profile cls f = .ok p) :
    p.spec.getObjVal? "taskId" = .ok (Json.str f.taskId) ∧ p.spec.getObjVal? "prompt" = .ok (Json.str p.prompt) := by
  unfold plan planWith at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨(WorkSpec.spec_carries _).2.1, (WorkSpec.spec_carries _).1⟩

/-- **An item refusal is the plan's refusal**, whatever the profile and the facts. -/
theorem plan_refuses_item (item profile : Json) (cls : Option String) (f : Facts) (r : WorkItem.Refusal)
    (h : WorkItem.decode item = .error r) : plan item profile cls f = .error (.item r) := by
  unfold plan planWith; rw [h]

/-- **A profile refusal is the plan's refusal** when the item decodes, whatever the facts. -/
theorem plan_refuses_profile (item profile : Json) (cls : Option String) (f : Facts) (it : WorkItem.Item) (r : WorkProfile.Refusal)
    (hi : WorkItem.decode item = .ok it) (h : WorkProfile.profileOfClass profile cls = .error r) :
    plan item profile cls f = .error (.profile r) := by
  unfold plan planWith; rw [hi]; simp only []; rw [h]

/-- **The same inputs give the same plan**: two runs on equal inputs that both answer, answer the same plan, and refuse the same refusal. -/
theorem plan_deterministic (item item' profile profile' : Json) (cls cls' : Option String) (f f' : Facts)
    (hi : item = item') (hp : profile = profile') (hc : cls = cls') (hf : f = f') :
    plan item profile cls f = plan item' profile' cls' f' := by
  subst hi hp hc hf; rfl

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
    landCmd := ".land/land-direct", agentCommand := ["bash", "-c", "x"], agentCwd := "/w", taken := ["agent/t1"], session := true,
    route := none, deadlineMs := 1000 }

/-- `plan` answers on the witness inputs. -/
theorem plan_ok_witness : ∃ p, plan witnessItem witnessProfile none witnessFacts = .ok p := by
  unfold plan planWith
  have hi : WorkItem.decode witnessItem = .ok ⟨"fix it\n", "it builds", none, "lung", none, none, none⟩ := by rfl
  rw [hi]
  have hp : WorkProfile.profileOfClass witnessProfile none = .ok { model := "m", callsPerHour := 60, verifyRounds := 6, fuseUsd := "2.5" } := by
    rfl
  simp only [hp]
  have hu : WorkPrompt.picoOfUsd "2.5" = some 2500000000000 := by decide +kernel
  simp only [hu]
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
      = .error (.item (.missing "intent")) :=
  plan_refuses_item _ _ _ _ _ (WorkItem.decode_refuses_missing_intent _ ⟨_, rfl⟩ (by decide))

/-- **`plan_refuses_profile` can apply**: a good item with a profile that lacks `calls_per_hour` is refused as the profile is. -/
theorem plan_refuses_profile_witness :
    plan witnessItem (Json.mkObj [("model", Json.str "m"), ("orchestrate_fuse_usd", Json.str "5")]) none witnessFacts
      = .error (.profile (.missing "calls_per_hour")) :=
  plan_refuses_profile _ _ _ _ ⟨"fix it\n", "it builds", none, "lung", none, none, none⟩ _ (by rfl)
    (WorkProfile.profileOf_refuses_missing_calls_per_hour _ "m" rfl rfl)

/-- **`plan_deterministic` can apply**: the witness inputs equal themselves, so two runs answer alike. -/
theorem plan_deterministic_witness :
    plan witnessItem witnessProfile none witnessFacts = plan witnessItem witnessProfile none witnessFacts :=
  plan_deterministic _ _ _ _ _ _ _ _ rfl rfl rfl rfl

end LungSpec.WorkPlan
