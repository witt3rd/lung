import LungSpec.Mesh
import LungSpec.RoleSetup
import LungSpec.MeshConfig
/-! # From a booted instance to the kit a run builds (the bridge from the mesh to today's runtime)

A run that boots from the mesh (`Mesh.boot`) builds the same kit a run builds today, so nothing downstream changes: the plan is a `RoleSetup.Plan`. What
used to come from `LUNG_ROLE` and the role's environment comes from the instance and its profile:

* **the kit is the profile's**: exactly one capability set among `portfolio`, `project`, `code` (today's chief, steward and solo kits, named by
  configuration); none, or more than one, is refused in words (`planOf_one`, `planOf_none`);
* **the state directory is the instance's own** (`stateDir`), not a role's directory;
* **the commission cap is the profile's** (`commissions`), not `LUNG_MAX_ITEMS` / `LUNG_MAX_TASKS`;
* **the jail is the commission's plus the profile's**: the work tree and the project's protected list stay the commission's (a coder profile is
  generic across repositories); the profile's own read-only and protected paths are added, never removed (`planOf_code_keeps`);
* **no depth rule**: what a run may start is its kit and its authority, not how deep it is. -/
namespace LungSpec.Mesh
open LungSpec LungSpec.RoleSetup

def kits : List String := ["portfolio", "project", "code"]

/-- The capability sets a profile names that the runtime builds a kit for. -/
def kitsOf (s : Settings) : List String := (s.tools.getD []).filter (kits.contains ·)

/-- **The plan of a run booted from the mesh.** `e`: the commission's environment (work tree, repository, project and request, the project's jail
lists); `cwd`: where the run started. -/
def planOf (b : Boot) (e : Env) (cwd : String) : Plan :=
  let s := b.settings
  match kitsOf s with
  | ["portfolio"] =>
    { chief := some { dir := b.stateDir, repo := repoOf e cwd, project := projectOf e, maxItems := s.commissions.getD 8 } }
  | ["project"] =>
    { steward := some { dir := b.stateDir, repo := repoOf e cwd, project := projectOf e, request := RoleGuard.parseNat (e.get "LUNG_REQUEST") 0,
                        depth := 0, maxTasks := s.commissions.getD 8 } }
  | ["code"] =>
    let so := soloOf e cwd
    { solo := some { so with readOnlyPaths := so.readOnlyPaths ++ s.readOnly.getD [],
                             protect := so.protect ++ (s.protect.getD []).map (protectPath so.work),
                             network := so.network || s.network.getD false } }
  | [] => { refusal := some s!"instance {b.inst.id}: its profile names no kit (one of portfolio, project, code)" }
  | _ => { refusal := some s!"instance {b.inst.id}: its profile names more than one kit" }

/-- **A run builds at most one kit.** -/
theorem planOf_one (b : Boot) (e : Env) (cwd : String) : (planOf b e cwd).asks ≤ 1 := by
  unfold planOf
  dsimp only
  split <;> simp [Plan.asks]

/-- **A profile that names no kit is refused**, in words, and builds nothing. -/
theorem planOf_none (b : Boot) (e : Env) (cwd : String) (h : kitsOf b.settings = []) :
    (planOf b e cwd).refusal.isSome ∧ (planOf b e cwd).asks = 0 := by
  simp [planOf, h, Plan.asks]

/-- **A coder's jail keeps the commission's limits and adds the profile's**: every read-only and protected path the commission gave stays, and so
does every one the profile names; network is open only if one of them opens it. -/
theorem planOf_code_keeps (b : Boot) (e : Env) (cwd : String) (h : kitsOf b.settings = ["code"]) :
    ∃ so, (planOf b e cwd).solo = some so ∧ (soloOf e cwd).readOnlyPaths ⊆ so.readOnlyPaths ∧ (b.settings.readOnly.getD []) ⊆ so.readOnlyPaths ∧
      (soloOf e cwd).protect ⊆ so.protect ∧ so.work = (soloOf e cwd).work := by
  refine ⟨{ soloOf e cwd with readOnlyPaths := (soloOf e cwd).readOnlyPaths ++ b.settings.readOnly.getD [],
                              protect := (soloOf e cwd).protect ++ (b.settings.protect.getD []).map (protectPath (soloOf e cwd).work),
                              network := (soloOf e cwd).network || b.settings.network.getD false }, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [planOf, h]
  · exact List.subset_append_left _ _
  · exact List.subset_append_right _ _
  · exact List.subset_append_left _ _

/-- **A steward's state is the instance's own directory**, and its cap is the profile's. -/
theorem planOf_project_state (b : Boot) (e : Env) (cwd : String) (h : kitsOf b.settings = ["project"]) :
    ∃ st, (planOf b e cwd).steward = some st ∧ st.dir = b.stateDir ∧ st.maxTasks = b.settings.commissions.getD 8 ∧ st.depth = 0 :=
  ⟨{ dir := b.stateDir, repo := repoOf e cwd, project := projectOf e, request := RoleGuard.parseNat (e.get "LUNG_REQUEST") 0, depth := 0,
     maxTasks := b.settings.commissions.getD 8 }, by simp only [planOf, h], rfl, rfl, rfl⟩

/-- The name a run registers under in the instance index: its instance id when it booted from the mesh, else its kind (the old path). -/
def indexName (inst : Option String) (kind : String) : String := inst.getD kind

theorem indexName_inst (i k : String) : indexName (some i) k = i := rfl

/-- Where the deployment's mesh is read from: `LUNG_MESH`, else `~/.lung/mesh.json`. -/
def meshPath (v : Option String) (home : String) : String := v.getD (home ++ "/.lung/mesh.json")

/-- A plan that is a refusal surfaces as the error, in its words; any other plan is the result. -/
def surface (p : Plan) : Except String Plan :=
  match p.refusal with
  | some why => .error why
  | none => .ok p

/-- **What surfaces is never a refusal.** -/
theorem surface_ok {p q : Plan} (h : surface p = .ok q) : q.refusal = none := by
  unfold surface at h
  split at h <;> simp_all

/-- **A run's plan from the deployment's mesh**: the configuration's text, the instance (with a pool: the fresh id the runtime minted), home, the
commission's environment and where the run started. Every refusal is in words: not JSON, a field the reader refuses, a problem of the
configuration, a boot that is refused, a profile with no kit. -/
def planFromConfig (text inst : String) (pool : Option String) (home : String) (e : Env) (cwd : String) : Except String Plan := do
  let j ← (Lean.Json.parse text).mapError (s!"not JSON: {·}")
  let m ← meshOf j
  if !m.problems.isEmpty then throw ("; ".intercalate m.problems)
  let b ← m.boot home (match pool with | some p => .pool p inst | none => .inst inst)
  surface (planOf b e cwd)

end LungSpec.Mesh
