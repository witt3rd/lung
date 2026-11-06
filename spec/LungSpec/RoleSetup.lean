import LungSpec.RoleGuard
/-! # What a role is built from: the plan of `Roles.setupFor` as data (decision 0007, the plan-record design: `setupFor` becomes one interpreter)

`Lung.Roles.setupFor` read about seventeen environment variables, chose by the mode which role to build (the chief, the steward or the solo coder),
chose each directory and number it runs under (the chief's directory, the fleet's, the work tree, the state of the python sandbox, the project, the request,
the depth, the caps) and split the jail's path lists; the compiler lifted the choice into a `casesOn` on the mode. Here the **plan** is data: the refusal, or
the one role to build, with every directory and number it is given. The handler reads the variables `vars` names, hands them to `plan`, and performs the one
role that is set (opens the ledger, the queue, the port, the sandbox: the world).

* **A process asks for one role, a refused one for none** (`plan_asks`, `plan_refused`): the refusal is the guard's (`RoleGuard.refusal`), and nothing is built
  when there is one.
* **The role built is the mode's** (`plan_chief_iff`, `plan_steward_iff`, `plan_solo_iff`), and a steward is built only at the top or under a chief (`plan_steward_depth`).
* **The numbers and directories are the environment's, with the defaults written once** (`plan_chief_project`, `chief_dir_default`, `plan_steward_caps`).
* **The python namespace store is the run's own** (`stateOf_named`, `stateOf_per_journal`: beside the run's journal unless `LUNG_PY_STATE` names one, never the box-wide `$HOME/.lung/py/core`), and **a fresh run starts clean** unless `LUNG_PY_RESUME` is set (`staleNamespace`).
* **The jail's path lists** have no empty entry (`splitPaths_ne_empty`), and a protected path is the work tree's own unless it was absolute (`protectPath_abs`, `protectPath_rel`).

What is **not** proved: that the handler performs the plan as written (one `if let` per field); that the environment it read is the one it passes; what the
ports and the sandbox do once built. `impl/Lung/RoleCheck.lean` pins the plan of every role against what `setupFor` computed before. -/
namespace LungSpec.RoleSetup
open LungSpec LungSpec.RoleGuard

/-- The variables `setupFor` reads, in the order it read them. -/
def vars : List String :=
  ["HOME", "LUNG_ROLE", "LUNG_REPO", "LUNG_PROJECT", "LUNG_DEPTH", "LUNG_CHIEF_DIR", "LUNG_MAX_ITEMS", "LUNG_FLEET_DIR", "LUNG_REQUEST", "LUNG_MAX_TASKS",
   "LUNG_WORKDIR", "LUNG_PY_STATE", "LUNG_JAIL_RO", "LUNG_JAIL_PROTECT", "LUNG_JAIL_WORK_RO", "LUNG_JAIL_PATH", "LUNG_JAIL_NET", "LUNG_JOURNAL", "LUNG_PY_RESUME"]

/-- What the handler read: the environment as a list of the variables `vars` names and what each held. -/
abbrev Env := List (String × Option String)

def Env.get (e : Env) (k : String) : Option String := (e.lookup k).bind id

/-- The words of a chief with no ledger. -/
def chiefNeedsLedger : String := "chief mode needs LUNG_LEDGER=file:DIR or gh:OWNER/REPO#CHARTER"

/-- A colon-separated list of paths: the empty entries dropped. -/
def splitPaths (v : Option String) : List String := (v.getD "").splitOn ":" |>.filter (· != "")

theorem splitPaths_ne_empty (v : Option String) : ∀ p ∈ splitPaths v, p ≠ "" := by
  intro p hp
  simp only [splitPaths, List.mem_filter, bne_iff_ne, ne_eq] at hp
  exact hp.2

/-- A protected path of the jail: under the work tree, unless it is absolute. -/
def protectPath (work p : String) : String := if p.startsWith "/" then p else work ++ "/" ++ p

theorem protectPath_abs (work p : String) (h : p.startsWith "/" = true) : protectPath work p = p := by simp [protectPath, h]

theorem protectPath_rel (work p : String) (h : p.startsWith "/" = false) : protectPath work p = work ++ "/" ++ p := by simp [protectPath, h]

/-- The chief: where its state is kept, its repository, its project and the most items it holds. -/
structure ChiefSetup where
  dir : String
  repo : String
  project : Nat
  maxItems : Nat
  deriving DecidableEq, Repr

/-- The steward: where the fleet's state is kept, its repository, its project and request, its depth and the most tasks it holds. -/
structure StewardSetup where
  dir : String
  repo : String
  project : Nat
  request : Nat
  depth : Nat
  maxTasks : Nat
  deriving DecidableEq, Repr

/-- The solo coder: its work tree, the python sandbox's state, the jail's read-only and protected paths, and its switches; the work directory the environment
named (the instructions are found from it), if any. -/
structure SoloSetup where
  work : String
  state : String
  readOnlyPaths : List String
  protect : List String
  workReadOnly : Bool
  pathExtra : String
  network : Bool
  workNamed : Option String
  deriving DecidableEq, Repr

/-- What a process builds: its refusal, or the one role it is. -/
structure Plan where
  refusal : Option String := none
  chief : Option ChiefSetup := none
  steward : Option StewardSetup := none
  solo : Option SoloSetup := none
  deriving DecidableEq, Repr

def Plan.asks (p : Plan) : Nat := p.chief.isSome.toNat + p.steward.isSome.toNat + p.solo.isSome.toNat

def projectOf (e : Env) : Nat := parseNat (e.get "LUNG_PROJECT") 1
def depthOf (e : Env) : Nat := parseNat (e.get "LUNG_DEPTH") 0
def homeOf (e : Env) : String := (e.get "HOME").getD "."
/-- The journal of this run: the one a run starts, and the one `--recover` replays. It has one live writer, so it names one run. -/
def defaultJournal : String := "lung-agent.journal"
def journalOf (e : Env) : String := (e.get "LUNG_JOURNAL").getD defaultJournal
/-- **The python namespace store is the run's own**: unless `LUNG_PY_STATE` names one, it sits beside the run's journal (made absolute: the jail binds it), never in a directory every run on the
box shares (it was `$HOME/.lung/py/core`, which also held the guest's own source and another run's variables). A `--recover` of the run finds its store again. -/
def stateOf (e : Env) (cwd : String) : String := (e.get "LUNG_PY_STATE").getD (protectPath cwd (journalOf e) ++ ".py")
def repoOf (e : Env) (cwd : String) : String := (e.get "LUNG_REPO").getD cwd
def chiefDirOf (e : Env) : String := (e.get "LUNG_CHIEF_DIR").getD (homeOf e ++ s!"/.lung/chief/{projectOf e}")
def fleetDirOf (e : Env) : String := (e.get "LUNG_FLEET_DIR").getD (homeOf e ++ s!"/.lung/fleet/{projectOf e}")
def modeOf (e : Env) : Mode := Mode.ofEnv (e.get "LUNG_ROLE")

def chiefOf (e : Env) (cwd : String) : ChiefSetup :=
  { dir := chiefDirOf e, repo := repoOf e cwd, project := projectOf e, maxItems := parseNat (e.get "LUNG_MAX_ITEMS") 8 }

def stewardOf (e : Env) (cwd : String) : StewardSetup :=
  { dir := fleetDirOf e, repo := repoOf e cwd, project := projectOf e, request := parseNat (e.get "LUNG_REQUEST") 0, depth := depthOf e,
    maxTasks := parseNat (e.get "LUNG_MAX_TASKS") 8 }

def soloOf (e : Env) (cwd : String) : SoloSetup :=
  let work := (e.get "LUNG_WORKDIR").getD cwd
  { work, state := stateOf e cwd, readOnlyPaths := splitPaths (e.get "LUNG_JAIL_RO"),
    protect := (splitPaths (e.get "LUNG_JAIL_PROTECT")).map (protectPath work), workReadOnly := (e.get "LUNG_JAIL_WORK_RO").isSome,
    pathExtra := (e.get "LUNG_JAIL_PATH").getD "", network := (e.get "LUNG_JAIL_NET").isSome, workNamed := e.get "LUNG_WORKDIR" }

/-- **The plan of a process**: refused by the guard, or the one role its mode names, with its directories and numbers. -/
def plan (e : Env) (cwd : String) : Plan :=
  match refusal (modeOf e) (depthOf e) with
  | some why => { refusal := some why }
  | none =>
    match modeOf e with
    | .chief => { chief := some (chiefOf e cwd) }
    | .steward => { steward := some (stewardOf e cwd) }
    | .solo => { solo := some (soloOf e cwd) }

theorem stateOf_named (e : Env) (cwd s : String) (h : e.get "LUNG_PY_STATE" = some s) : stateOf e cwd = s := by simp [stateOf, h]

/-- With no store named, the store is the journal's: two runs with different journals never share one. -/
theorem stateOf_per_journal (e e' : Env) (cwd : String) (h : e.get "LUNG_PY_STATE" = none) (h' : e'.get "LUNG_PY_STATE" = none)
    (hne : protectPath cwd (journalOf e) ≠ protectPath cwd (journalOf e')) : stateOf e cwd ≠ stateOf e' cwd := by
  simp only [stateOf, h, h', Option.getD_none]
  intro heq
  exact hne ((String.append_left_inj ".py").mp heq)

/-- **A fresh run starts with a clean namespace** unless a resume is asked for (`LUNG_PY_RESUME` set): the file to remove, or none. A recovery never asks (it resumes the run its journal holds). -/
def staleNamespace (resume : Option String) (state : String) : Option String :=
  match resume with
  | some _ => none
  | none => some (state ++ "/namespace.pkl")

theorem staleNamespace_resume (r state : String) : staleNamespace (some r) state = none := rfl

theorem staleNamespace_fresh (state : String) : staleNamespace none state = some (state ++ "/namespace.pkl") := rfl

/-- **A refused process builds nothing**, and what it says is the guard's. -/
theorem plan_refused (e : Env) (cwd : String) (why : String) (h : refusal (modeOf e) (depthOf e) = some why) :
    (plan e cwd).refusal = some (why) ∧ (plan e cwd).asks = 0 := by
  simp [plan, h, Plan.asks]

/-- **An admitted process builds one role.** -/
theorem plan_asks (e : Env) (cwd : String) (h : refusal (modeOf e) (depthOf e) = none) : (plan e cwd).refusal = none ∧ (plan e cwd).asks = 1 := by
  unfold plan; rw [h]; dsimp only; cases modeOf e <;> simp [Plan.asks]

theorem plan_chief_iff (e : Env) (cwd : String) (c : ChiefSetup) :
    (plan e cwd).chief = some c ↔ refusal (modeOf e) (depthOf e) = none ∧ modeOf e = .chief ∧ c = chiefOf e cwd := by
  unfold plan; cases hr : refusal (modeOf e) (depthOf e) <;> cases hm : modeOf e <;> simp [eq_comm]

theorem plan_steward_iff (e : Env) (cwd : String) (s : StewardSetup) :
    (plan e cwd).steward = some s ↔ refusal (modeOf e) (depthOf e) = none ∧ modeOf e = .steward ∧ s = stewardOf e cwd := by
  unfold plan; cases hr : refusal (modeOf e) (depthOf e) <;> cases hm : modeOf e <;> simp [eq_comm]

theorem plan_solo_iff (e : Env) (cwd : String) (s : SoloSetup) :
    (plan e cwd).solo = some s ↔ refusal (modeOf e) (depthOf e) = none ∧ modeOf e = .solo ∧ s = soloOf e cwd := by
  unfold plan; cases hr : refusal (modeOf e) (depthOf e) <;> cases hm : modeOf e <;> simp [eq_comm]

/-- **A chief is built only at the top, a steward at the top or under a chief**: never deeper than its place. -/
theorem plan_chief_top (e : Env) (cwd : String) (c : ChiefSetup) (h : (plan e cwd).chief = some c) : depthOf e = 0 := by
  obtain ⟨hr, hm, _⟩ := (plan_chief_iff e cwd c).1 h
  rw [hm] at hr; simp [refusal] at hr; omega

theorem plan_steward_depth (e : Env) (cwd : String) (s : StewardSetup) (h : (plan e cwd).steward = some s) : s.depth ≤ 1 := by
  obtain ⟨hr, hm, hs⟩ := (plan_steward_iff e cwd s).1 h
  rw [hm] at hr; simp [refusal] at hr; subst hs; simp [stewardOf]; omega

/-- The project the role runs for is the environment's, 1 when it names none (or not a number). -/
theorem plan_project (e : Env) (cwd : String) (c : ChiefSetup) (s : StewardSetup) :
    ((plan e cwd).chief = some c → c.project = parseNat (e.get "LUNG_PROJECT") 1) ∧
    ((plan e cwd).steward = some s → s.project = parseNat (e.get "LUNG_PROJECT") 1) := by
  constructor
  · intro h; obtain ⟨_, _, rfl⟩ := (plan_chief_iff e cwd c).1 h; rfl
  · intro h; obtain ⟨_, _, rfl⟩ := (plan_steward_iff e cwd s).1 h; rfl

/-- The chief's directory is the one the environment named, else its place under the home directory (the working directory when there is none), per project. -/
theorem chief_dir_default (e : Env) (h : e.get "LUNG_CHIEF_DIR" = none) : chiefDirOf e = homeOf e ++ s!"/.lung/chief/{projectOf e}" := by
  simp [chiefDirOf, h]

theorem plan_steward_caps (e : Env) (cwd : String) (s : StewardSetup) (h : (plan e cwd).steward = some s) :
    s.maxTasks = parseNat (e.get "LUNG_MAX_TASKS") 8 ∧ s.request = parseNat (e.get "LUNG_REQUEST") 0 := by
  obtain ⟨_, _, rfl⟩ := (plan_steward_iff e cwd s).1 h; exact ⟨rfl, rfl⟩

/-- The solo coder's jail: every protected path is one the environment listed, under the work tree when it was not absolute. -/
theorem plan_solo_protect (e : Env) (cwd : String) (s : SoloSetup) (h : (plan e cwd).solo = some s) (p : String) (hp : p ∈ s.protect) :
    ∃ q ∈ splitPaths (e.get "LUNG_JAIL_PROTECT"), q ≠ "" ∧ p = protectPath s.work q := by
  obtain ⟨_, _, rfl⟩ := (plan_solo_iff e cwd s).1 h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨q, hq, splitPaths_ne_empty _ q hq, rfl⟩

end LungSpec.RoleSetup
