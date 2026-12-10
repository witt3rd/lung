import LeanJson.Compat
/-! # LungSpec.WorkSpec: the orchestrator's input spec, from the worker's plan (decision 0043, slice 3, second part)

TODAY `pool/claim` (the orchestrated block, `jq -n --argjson fuse "$fuse_pico" ...`) assembles the spec `lung-orchestrate` reads with one `jq -n` program, and the lander's argv just above it with
`landj=$(jq -nc --arg l "$lcmd" '["mise","exec","--"] + ($l | split(" "))')`. This module STATES both as pure functions over a `Plan` (the values the shell holds when it runs them);
`Lung.WorkSpecCheck` compares it with the real `jq` program on a fixed corpus.

* `landerArgv`: `["mise","exec","--"]` followed by the command split on single spaces, empty pieces kept (`"a  b"` gives `["a","","b"]`, as jq's `split(" ")` and `String.splitOn " "` both do).
  ONE difference, known and intended: jq's `"" | split(" ")` is `[]` and `"".splitOn " "` is `[""]`; the claim never splits an empty command (`[ -n "$lcmd" ]` guards it), and the suite does not try it.
* `envObject`: the agent's environment as a JSON OBJECT, built by folding the pairs left to right with an insert, as the shell's `ej=$(jq -c --arg k .. '.[$k] = $v')` loop does: `(k, some v)` is a string,
  `(k, none)` is null, and a repeated key keeps the LAST value.
* `spec`: `{fuse, reviewers: [], deadlineMs, workdir, journal, scratch, taskId, prompt, lander, agent: {command, cwd, session: true, env}}`. The `agent.command` is the plan's whole list (the shell's
  `["bash","-c",$wrapper,"_",$tooldir,$wall]` is the caller's), and `cwd` the plan's `agentCwd`.

Proved: `spec_reviewers_empty` (reviewers is the empty array, whatever the plan), `spec_session_true` (`agent.session` is true), `spec_carries` (prompt, taskId, workdir, journal and scratch are the plan's strings
verbatim), `lander_prefix` (the argv starts with `mise exec --` and its tail is `c.splitOn " "`) and `env_last_wins` (a repeated key holds the last value), each beside a non-vacuity witness.

Not proved: that `Lean.Json.compress` and jq print a number or a string alike (the suite compares them on the corpus), nor anything about the JSON the orchestrator then reads. -/
namespace LungSpec.WorkSpec
open LeanJson.Compat

/-- Everything the shell holds when it assembles the spec: the fuse in picodollars, the deadline in milliseconds, the strings, the lander's command, and the agent's launch (argv, directory, environment). -/
structure Plan where
  /-- The money fuse, in picodollars (`fuse_pico`). -/
  fusePico : Nat
  /-- The deadline, in milliseconds since the epoch (`dl`). -/
  deadlineMs : Nat
  /-- The worktree (`work`). -/
  workdir : String
  /-- The journal file (`jf`). -/
  journal : String
  /-- The scratch directory (`scratch`). -/
  scratch : String
  /-- The item's id (`tid`). -/
  taskId : String
  /-- The agent's prompt (`prompt`). -/
  prompt : String
  /-- The lander's command, words separated by single spaces (`lcmd`). -/
  landCmd : String
  /-- The agent's argv (`agent.command`). -/
  agentCommand : List String
  /-- The agent's working directory (`agent.cwd`). -/
  agentCwd : String
  /-- The agent's environment: `(key, some value)` sets, `(key, none)` removes (null). -/
  agentEnv : List (String × Option String)
  /-- Optional task kind (`.task_kind`), e.g. `"plan_wave"`, propagated to `taskKind` when `some`. -/
  taskKind : Option String := none

/-- The lander's argv: `mise exec --` and then the command split on single spaces, empty pieces kept. -/
def landerArgv (cmd : String) : List String := ["mise", "exec", "--"] ++ cmd.splitOn " "

/-- One environment value as JSON: a string, or null. -/
def envValue : Option String → Json
  | some v => Json.str v
  | none => Json.null

/-- The map the environment folds into. -/
abbrev EnvMap := SMap Json

/-- Add one pair: an insert, so a later pair replaces an earlier one of the same key (jq's `.[$k] = $v`). -/
def envStep (m : EnvMap) (kv : String × Option String) : EnvMap := m.insert kv.1 (envValue kv.2)

/-- The environment object: the pairs inserted in order, from the empty object. -/
def envObject (l : List (String × Option String)) : Json := Json.obj (l.foldl envStep SMap.empty)

/-- A list of strings as a JSON array. -/
def strArr (l : List String) : Json := Json.arr (l.map Json.str).toArray

/-- Optional `taskKind` member: omitted when `none`, `("taskKind", Json.str k)` when `some k`. -/
def taskKindMembers : Option String → List (String × Json)
  | none => []
  | some k => [("taskKind", Json.str k)]

/-- The spec's members for `specWith`. -/
def specMembers (revs : List Json) (env : List (String × Option String) → Json) (p : Plan) : List (String × Json) :=
  [("fuse", Json.num (JsonNumber.fromNat p.fusePico)), ("reviewers", Json.arr revs.toArray),
   ("deadlineMs", Json.num (JsonNumber.fromNat p.deadlineMs)), ("workdir", Json.str p.workdir),
   ("journal", Json.str p.journal), ("scratch", Json.str p.scratch), ("taskId", Json.str p.taskId),
   ("prompt", Json.str p.prompt), ("lander", strArr (landerArgv p.landCmd)),
   ("agent", Json.mkObj
      [("command", strArr p.agentCommand), ("cwd", Json.str p.agentCwd), ("session", Json.bool true),
       ("env", env p.agentEnv)])] ++ taskKindMembers p.taskKind

/-- The spec with its two variable parts open (the reviewers and the environment builder), so the suite can state its mutants; `spec` is the one instance that matters. -/
def specWith (revs : List Json) (env : List (String × Option String) → Json) (p : Plan) : Json :=
  Json.mkObj (specMembers revs env p)

/-- The orchestrator's input spec for a plan. -/
def spec (p : Plan) : Json := specWith [] envObject p

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

/-- A key that occurs once in a list of members is found in the object `mkObj` makes of it, with that member's value. -/
theorem mkObj_get (l : List (String × Json)) (k : String) (v : Json)
    (distinct : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq)) (mem : (k, v) ∈ l) :
    (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact distinct.imp fun h heq => h (Std.compare_eq_iff_eq.mpr heq)
  have key : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro hnd' hne
      rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2 (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, key _ t hnd'.2 (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact Json.getObjVal?_obj _ k v (go SMap.empty l hnd mem)

private theorem specMembers_distinct (revs : List Json) (env : List (String × Option String) → Json) (p : Plan) :
    (specMembers revs env p).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  cases h : p.taskKind <;> simp [specMembers, taskKindMembers, h]

/-- The reviewers member is the empty array, whatever the plan. -/
theorem spec_reviewers_empty (p : Plan) : (spec p).getObjVal? "reviewers" = .ok (Json.arr #[]) := by
  unfold spec specWith
  exact mkObj_get _ _ _ (specMembers_distinct _ _ _) (by simp [specMembers])

example : (spec ⟨1, 2, "w", "j", "s", "t", "p", "l", [], "c", [], none⟩).getObjVal? "reviewers" = .ok (Json.arr #[]) := spec_reviewers_empty _

/-- The agent's `session` member is true. -/
theorem spec_session_true (p : Plan) : ((spec p).getObjVal? "agent").bind (fun a => a.getObjVal? "session") = .ok (Json.bool true) := by
  have h : (spec p).getObjVal? "agent" = .ok (Json.mkObj [("command", strArr p.agentCommand), ("cwd", Json.str p.agentCwd), ("session", Json.bool true), ("env", envObject p.agentEnv)]) := by
    unfold spec specWith
    exact mkObj_get _ _ _ (specMembers_distinct _ _ _) (by simp [specMembers])
  rw [h]
  exact mkObj_get [("command", strArr p.agentCommand), ("cwd", Json.str p.agentCwd), ("session", Json.bool true), ("env", envObject p.agentEnv)] "session" (Json.bool true) (by simp) (by simp)

example : ((spec ⟨1, 2, "w", "j", "s", "t", "p", "l", [], "c", [], none⟩).getObjVal? "agent").bind (fun a => a.getObjVal? "session") = .ok (Json.bool true) := spec_session_true _

/-- The prompt, the task id, the workdir, the journal and the scratch directory are the plan's strings verbatim. -/
theorem spec_carries (p : Plan) :
    (spec p).getObjVal? "prompt" = .ok (Json.str p.prompt) ∧ (spec p).getObjVal? "taskId" = .ok (Json.str p.taskId) ∧
    (spec p).getObjVal? "workdir" = .ok (Json.str p.workdir) ∧ (spec p).getObjVal? "journal" = .ok (Json.str p.journal) ∧
    (spec p).getObjVal? "scratch" = .ok (Json.str p.scratch) := by
  unfold spec specWith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact mkObj_get _ _ _ (specMembers_distinct _ _ _) (by simp [specMembers])

example : (spec ⟨1, 2, "w", "j", "s", "t", "p\n\"q\"", "l", [], "c", [], none⟩).getObjVal? "prompt" = .ok (Json.str "p\n\"q\"") := (spec_carries _).1

/-- When `taskKind` is `some k`, the spec carries `"taskKind"` as `Json.str k`. -/
theorem spec_taskKind_some (p : Plan) (k : String) (hk : p.taskKind = some k) :
    (spec p).getObjVal? "taskKind" = .ok (Json.str k) := by
  unfold spec specWith
  exact mkObj_get _ _ _ (specMembers_distinct _ _ _) (by simp [specMembers, taskKindMembers, hk])

example : (spec ⟨1, 2, "w", "j", "s", "t", "p", "l", [], "c", [], some "plan_wave"⟩).getObjVal? "taskKind" = .ok (Json.str "plan_wave") :=
  spec_taskKind_some _ "plan_wave" rfl

/-- The lander's argv starts with `mise exec --` and its tail is the command split on single spaces. -/
theorem lander_prefix (c : String) :
    (landerArgv c).take 3 = ["mise", "exec", "--"] ∧ (landerArgv c).drop 3 = c.splitOn " " := by
  simp [landerArgv]

example : (landerArgv "a  b").take 3 = ["mise", "exec", "--"] ∧ (landerArgv "a  b").drop 3 = "a  b".splitOn " " := lander_prefix _

/-- The environment map stays well formed through any run of steps. -/
theorem foldl_wf (l : List (String × Option String)) (m : EnvMap) (h : m.WF) : (l.foldl envStep m).WF := by
  induction l generalizing m with
  | nil => exact h
  | cons x xs ih => exact ih _ (SMap.wf_insert h x.1 (envValue x.2))

/-- Steps whose keys differ from `k` leave the value at `k` alone. -/
theorem foldl_other (l : List (String × Option String)) (m : EnvMap) (_h : m.WF) (k : String)
    (other : ∀ q ∈ l, q.1 ≠ k) : (l.foldl envStep m).get? k = m.get? k := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.1 ≠ k := other x (by simp)
    simp only [List.foldl_cons]
    change (xs.foldl envStep (m.insert x.1 (envValue x.2))).get? k = m.get? k
    rw [ih _ (SMap.wf_insert _h x.1 (envValue x.2)) (fun q hq => other q (by simp [hq]))]
    exact lookup_insertEntry_ne (Ne.symm hx) m.entries

/-- A repeated key keeps the LAST value: when the pair `(k, v)` is followed only by pairs of other keys, the object holds `v` at `k`. -/
theorem env_last_wins (pre post : List (String × Option String)) (k : String) (v : Option String)
    (last : ∀ q ∈ post, q.1 ≠ k) :
    (envObject (pre ++ (k, v) :: post)).getObjVal? k = .ok (envValue v) := by
  have h1 : ((pre ++ (k, v) :: post).foldl envStep SMap.empty).get? k = some (envValue v) := by
    rw [List.foldl_append, List.foldl_cons]
    have hw : (envStep (pre.foldl envStep SMap.empty) (k, v)).WF :=
      SMap.wf_insert (foldl_wf _ _ SMap.wf_empty) k (envValue v)
    rw [foldl_other post _ hw k last]
    exact SMap.get?_insert _ k (envValue v)
  exact Json.getObjVal?_obj _ k (envValue v) h1

/-- Witness: the first `A` is overwritten by the second, and a `null` after a string wins too. -/
example : (envObject [("A", some "1"), ("B", none), ("A", some "2")]).getObjVal? "A" = .ok (Json.str "2") :=
  env_last_wins [("A", some "1"), ("B", none)] [] "A" (some "2") (by simp)

example : (envObject [("A", some "1"), ("A", none)]).getObjVal? "A" = .ok Json.null :=
  env_last_wins [("A", some "1")] [] "A" none (by simp)

end LungSpec.WorkSpec
