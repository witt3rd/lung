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

/-- Where the deployment's mesh is read from: `LUNG_MESH`, else `mesh.json` in lung's home. -/
def meshPath (v : Option String) (home : String) : String := v.getD (home ++ "/mesh.json")

/-- **What a booted instance's settings mean as the run's knobs**: its journal and inbox in its own state directory, and the profile's model,
call quota, gate rounds and instructions where it names them. -/
def varsOf (b : Boot) : List (String × String) :=
  [("LUNG_JOURNAL", b.stateDir ++ "/journal"), ("LUNG_INBOX", b.stateDir ++ "/inbox")] ++
  (b.settings.model.map fun m => [("LUNG_MODEL", m)]).getD [] ++
  (b.settings.callsPerHour.map fun n => [("LUNG_CALLS_PER_HOUR", toString n)]).getD [] ++
  (b.settings.gateRounds.map fun n => [("LUNG_VERIFY_ROUNDS", toString n)]).getD [] ++
  (b.settings.instructions.map fun x => [("LUNG_INSTRUCTIONS", x)]).getD []

/-- **A knob's value**: the environment's when it names one (an operator's or a test's explicit override), else the mesh's. -/
def pick (env mesh : Option String) : Option String := env.or mesh

theorem pick_env (v : String) (m : Option String) : pick (some v) m = some v := rfl
theorem pick_mesh (m : Option String) : pick none m = m := by simp [pick]

/-- The environment a kit is planned over: each variable the environment names keeps its value, the instance's knobs fill the rest. -/
def overlay (e : Env) (vs : List (String × String)) : Env :=
  e.map (fun (k, v) => (k, pick v (vs.lookup k))) ++ vs.map (fun (k, v) => (k, some v))

/-- **A durable instance's journal is in its own state directory.** -/
theorem varsOf_journal (b : Boot) : (varsOf b).lookup "LUNG_JOURNAL" = some (b.stateDir ++ "/journal") := by simp [varsOf]

/-- **A durable instance's inbox is in its own state directory.** -/
theorem varsOf_inbox (b : Boot) : (varsOf b).lookup "LUNG_INBOX" = some (b.stateDir ++ "/inbox") := by
  have h1 : ("LUNG_INBOX" == "LUNG_JOURNAL") = false := by decide
  simp [varsOf, List.lookup, h1]

/-- **The profile's model is the run's**, when the profile names one. -/
theorem varsOf_model (b : Boot) (m : String) (h : b.settings.model = some m) : (varsOf b).lookup "LUNG_MODEL" = some m := by
  have h1 : ("LUNG_MODEL" == "LUNG_JOURNAL") = false := by decide
  have h2 : ("LUNG_MODEL" == "LUNG_INBOX") = false := by decide
  simp [varsOf, List.lookup, h, h1, h2]

/-- A plan that is a refusal surfaces as the error, in its words; any other plan is the result. -/
def surface (p : Plan) : Except String Plan :=
  match p.refusal with
  | some why => .error why
  | none => .ok p

/-- **What surfaces is never a refusal.** -/
theorem surface_ok {p q : Plan} (h : surface p = .ok q) : q.refusal = none := by
  unfold surface at h
  split at h <;> simp_all

/-- **A run booted from the deployment's mesh**: the instance's boot and the kit it builds (planned over the environment overlaid with the
instance's knobs). Every refusal is in words: not JSON, a field the reader refuses, a problem of the configuration, a boot that is refused, a
profile with no kit. -/
def bootFromConfig (text inst : String) (pool : Option String) (home : String) (e : Env) (cwd : String) : Except String (Boot × Plan) := do
  let j ← (LeanJson.Compat.Json.parse text).mapError (s!"not JSON: {·}")
  let m ← meshOf j
  if !m.problems.isEmpty then throw ("; ".intercalate m.problems)
  let b ← m.boot home (match pool with | some p => .pool p inst | none => .inst inst)
  let p ← surface (planOf b (overlay e (varsOf b)) cwd)
  pure (b, p)

/-! ## What a run reads before it boots: the environment's four words, decided -/

/-- What booting from the mesh needs from the environment once the run is an instance: who, lung's home, and the mesh file's path. -/
structure BootRead where
  inst : String
  home : String
  path : String
  deriving DecidableEq, Repr

/-- **Whether a run boots from the mesh, and what it reads.** `inst`: `LUNG_INSTANCE`; `meshEnv`: `LUNG_MESH`; `lungHome`, `homeEnv`: `LUNG_HOME`, `HOME`. No instance
is no mesh (and nothing is read); an instance reads `meshPath` under lung's home (`RoleGuard.lungHomeOf`, the one function the judge's trail uses too). -/
def bootNeeds (inst meshEnv lungHome homeEnv : Option String) : Option BootRead :=
  inst.map fun i =>
    let h := RoleGuard.lungHomeOf lungHome homeEnv
    { inst := i, home := h, path := meshPath meshEnv h }

/-- **A run that is not an instance reads no mesh.** -/
theorem bootNeeds_none (m l h : Option String) : bootNeeds none m l h = none := rfl

/-- **An instance reads the mesh at `meshPath` under lung's home**, and boots as itself. -/
theorem bootNeeds_some (i : String) (m l h : Option String) :
    bootNeeds (some i) m l h =
      some { inst := i, home := RoleGuard.lungHomeOf l h, path := meshPath m (RoleGuard.lungHomeOf l h) } := rfl

/-- **`LUNG_MESH`, when set, is the file read**, wherever lung's home is. -/
theorem bootNeeds_mesh_env (i p : String) (l h : Option String) : bootNeeds (some i) (some p) l h = some { inst := i, home := RoleGuard.lungHomeOf l h, path := p } := rfl

/-- **The mesh's default place** is `mesh.json` in lung's home. -/
theorem meshPath_default (home : String) : meshPath none home = home ++ "/mesh.json" := rfl

/-- A refusal, named by the mesh file it came from: `mesh PATH: WHY`; a success passes unchanged. -/
def named {α : Type} (path : String) (r : Except String α) : Except String α := r.mapError (fun why => "mesh " ++ path ++ ": " ++ why)

/-- **A booted run's answer, with a refusal named by its file**: what `bootFromConfig` says over the text read at `r.path`. -/
def loaded (r : BootRead) (text : String) (pool : Option String) (e : Env) (cwd : String) : Except String (Boot × Plan) :=
  named r.path (bootFromConfig text r.inst pool r.home e cwd)

/-- **A success is `bootFromConfig`'s**, unchanged. -/
theorem loaded_ok (r : BootRead) (text : String) (pool : Option String) (e : Env) (cwd : String) (x : Boot × Plan) :
    loaded r text pool e cwd = .ok x ↔ bootFromConfig text r.inst pool r.home e cwd = .ok x := by
  unfold loaded named
  cases h : bootFromConfig text r.inst pool r.home e cwd <;> simp [Except.mapError]

/-- **A refusal begins `mesh PATH:`** and then says `bootFromConfig`'s words. -/
theorem loaded_error (r : BootRead) (text : String) (pool : Option String) (e : Env) (cwd : String) (msg : String)
    (h : loaded r text pool e cwd = .error msg) :
    ∃ why, bootFromConfig text r.inst pool r.home e cwd = .error why ∧ msg = "mesh " ++ r.path ++ ": " ++ why := by
  unfold loaded named at h
  cases h2 : bootFromConfig text r.inst pool r.home e cwd with
  | error why => simp [h2, Except.mapError] at h; exact ⟨why, rfl, by rw [← h]⟩
  | ok x => simp [h2, Except.mapError] at h

example : bootNeeds none (some "/m.json") (some "/l") (some "/h") = none := rfl
example : bootNeeds (some "dt") none none (some "/h") = some ⟨"dt", "/h/.lung", "/h/.lung/mesh.json"⟩ := rfl
example : bootNeeds (some "dt") (some "/m.json") (some "/l") (some "/h") = some ⟨"dt", "/l", "/m.json"⟩ := rfl

/-- Non-vacuity of `loaded_error`: a refusal is named by its file, and a success is not touched. -/
example : named "/l/mesh.json" (.error "no instance x in the mesh" : Except String Nat) = .error "mesh /l/mesh.json: no instance x in the mesh" := rfl
example : named "/l/mesh.json" (.ok 1 : Except String Nat) = .ok 1 := rfl

/-! ## Monadic orchestration of `Vars.get` and `Vars.load` -/

/-- The state `Vars.load` returns and `Vars.get` reads: the mesh's knobs and the planned role. -/
structure LoadedVars where
  mesh : List (String × String) := []
  plan : Option Plan := none
  deriving DecidableEq, Repr

/-- **Read one knob**: the environment's value (`getEnv k`), else the mesh's (`v.mesh.lookup k`). -/
def getVarM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (mesh : List (String × String)) (k : String) : m (Option String) := do
  pure (pick (← getEnv k) (mesh.lookup k))

/-- **Boot from the mesh if `LUNG_INSTANCE` is set, otherwise return `{}`.** Reads the mesh file, the role-setup environment,
`LUNG_POOL`, and `cwd`; creates `b.stateDir` and returns `b`'s knobs and plan, or raises `throwError` on refusal. -/
def loadVarsM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readFile : String → m String)
    (getCwd : m String)
    (createDirAll : String → m Unit)
    (throwError : String → m LoadedVars) : m LoadedVars := do
  let inst ← getEnv "LUNG_INSTANCE"
  let meshEnv ← getEnv "LUNG_MESH"
  let lungHome ← getEnv "LUNG_HOME"
  let homeEnv ← getEnv "HOME"
  let some r := bootNeeds inst meshEnv lungHome homeEnv | return {}
  let text ← readFile r.path
  let env ← RoleSetup.vars.mapM fun k => do pure (k, ← getEnv k)
  let pool ← getEnv "LUNG_POOL"
  let cwd ← getCwd
  match loaded r text pool env cwd with
  | .ok (b, p) =>
    createDirAll b.stateDir
    pure { mesh := varsOf b, plan := some p }
  | .error why => throwError why

/-- **`getVarM` returns the environment override when present**, regardless of the mesh. -/
theorem getVarM_env {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) (mesh : List (String × String)) (k v : String)
    (h : getEnv k = pure (some v)) :
    getVarM getEnv mesh k = pure (some v) := by
  simp [getVarM, h, pick]

/-- **`getVarM` falls back to the mesh when the environment does not set `k`.** -/
theorem getVarM_mesh {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) (mesh : List (String × String)) (k : String)
    (h : getEnv k = pure none) :
    getVarM getEnv mesh k = pure (mesh.lookup k) := by
  simp [getVarM, h, pick]

/-- **`loadVarsM` returns `{}` and performs no file read or directory creation when `LUNG_INSTANCE` is unset.** -/
theorem loadVarsM_no_instance {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (readFile : String → m String)
    (getCwd : m String)
    (createDirAll : String → m Unit)
    (throwError : String → m LoadedVars)
    (hInst : getEnv "LUNG_INSTANCE" = pure none)
    (hMesh : getEnv "LUNG_MESH" = pure none)
    (hLung : getEnv "LUNG_HOME" = pure none)
    (hHome : getEnv "HOME" = pure none) :
    loadVarsM getEnv readFile getCwd createDirAll throwError = pure {} := by
  simp [loadVarsM, hInst, hMesh, hLung, hHome, bootNeeds]

/-- Non-vacuity of `getVarM_env`, `getVarM_mesh`, and `loadVarsM_no_instance` in `Id`. -/
example : getVarM (m := Id) (fun _ => some "override") [("LUNG_MODEL", "mesh-m")] "LUNG_MODEL" = some "override" := rfl
example : getVarM (m := Id) (fun _ => none) [("LUNG_MODEL", "mesh-m")] "LUNG_MODEL" = some "mesh-m" := rfl
example : loadVarsM (m := Id) (fun _ => none) (fun _ => "") "" (fun _ => ()) (fun _ => {}) = {} := rfl

/-! ## Concrete `IO` wrappers (`ioGetVar`, `ioLoadVars`) -/

/-- Concrete `IO` knob reader over `IO.getEnv` and `getVarM`. -/
def ioGetVar (v : LoadedVars) (k : String) : IO (Option String) :=
  getVarM (fun x => (IO.getEnv x : IO (Option String))) v.mesh k

/-- Concrete `IO` mesh loader over `IO.getEnv`, `IO.FS.readFile`, `IO.currentDir`, `IO.FS.createDirAll`, and `IO.userError`. -/
def ioLoadVars : IO LoadedVars :=
  loadVarsM
    (fun x => (IO.getEnv x : IO (Option String)))
    (fun p => IO.FS.readFile p)
    (do pure (← IO.currentDir).toString)
    (fun d => IO.FS.createDirAll d)
    (fun why => throw (IO.userError why))

/-- **`ioGetVar` delegates directly to `getVarM` over `IO.getEnv`.** -/
theorem ioGetVar_eq (v : LoadedVars) (k : String) :
    ioGetVar v k = getVarM (fun x => (IO.getEnv x : IO (Option String))) v.mesh k := rfl

/-- **`ioLoadVars` delegates directly to `loadVarsM` over the standard `IO` hooks.** -/
theorem ioLoadVars_eq :
    ioLoadVars = loadVarsM
      (fun x => (IO.getEnv x : IO (Option String)))
      (fun p => IO.FS.readFile p)
      (do pure (← IO.currentDir).toString)
      (fun d => IO.FS.createDirAll d)
      (fun why => throw (IO.userError why)) := rfl

/-- Non-vacuity witness: `ioGetVar_eq` and `ioLoadVars_eq` hold for concrete `LoadedVars` and `k`. -/
example : ioGetVar { mesh := [("LUNG_MODEL", "m")] } "LUNG_MODEL" =
    getVarM (fun x => (IO.getEnv x : IO (Option String))) [("LUNG_MODEL", "m")] "LUNG_MODEL" ∧
    ioLoadVars = loadVarsM
      (fun x => (IO.getEnv x : IO (Option String)))
      (fun p => IO.FS.readFile p)
      (do pure (← IO.currentDir).toString)
      (fun d => IO.FS.createDirAll d)
      (fun why => throw (IO.userError why)) :=
  ⟨ioGetVar_eq _ _, ioLoadVars_eq⟩

end LungSpec.Mesh
