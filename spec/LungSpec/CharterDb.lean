import LeanJson.Compat
import LungSpec.Charter
import LungSpec.JsonRead
import LungSpec.QueueCli
import LungSpec.RegisterView
import LungSpec.SortCore
/-! # LungSpec.CharterDb: typed `lung.projects`/`lung.goals`/`lung.charters` DB rows & `docs/charters/*.json` importer (decision 0080, **unwired**)

Unwired spec module (branch by abstraction): imported by nothing in `impl/`.
Replaces file-based `docs/charters/*.json` loading with Postgres-backed state (`lung.projects`, `lung.goals`, `lung.charters`).

1. **Typed DB rows**:
   - `ProjectRow` (`lung.projects`: `project_id`, `slug`, `name`, `repo_url`, `problem_statement`, `status`)
   - `GoalRow` (`lung.goals`: `goal_id`, `project_id`, `slug`, `title`, `priority`, `active`)
   - `CharterRow` (`lung.charters`: `charter_id`, `scope_type`, `scope_id`, `project_slug`, `repo_url`, `version`, `steward`, `budget`, `autonomy`)
   Each with canonical `toJson`, fail-closed `ofJson`, `wellFormed` predicate, and soundness/refusal theorems.

2. **DB-to-Charter projection (`toCharter`, `decodeDbCharters`)**:
   Projects `(ProjectRow, CharterRow, List GoalRow)` into `LungSpec.Charter.Charter`,
   enforcing unique goal ids (`Charter.firstDup`) and deterministic goal ordering.

3. **Charter JSON import (`decodeCharterFiles`, `importSql`)**:
   Decodes `docs/charters/*.json` via `Charter.decode`, rejects duplicate project slugs,
   and emits transactional, idempotent SQL (`begin; ... commit;`) upserting
   `lung.projects`, `lung.goals`, and `lung.charters`.

4. **Pure program over ports (`runCharters`, `runImport`)**:
   Deterministic `charters.v1` JSON rendering and fail-closed refusal theorems with non-vacuity witnesses.

Generic: no machine, network address, project, forge, or person is named. -/

namespace LungSpec.CharterDb

open LeanJson.Compat
open LungSpec.Charter
open LungSpec.Records (mkObj_get)
open LungSpec.RegisterView (sqlQuote deterministicUuid)
open LungSpec.SortCore

/-- Typed refusal reasons for `CharterDb`, naming the offending field or project. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | invalidStatus (status : String)
  | invalidScopeType (scopeType : String)
  | invalidVersion (version : Nat)
  | invalidAction (name : String)
  | duplicateGoal (project : String) (id : String)
  | duplicateProject (slug : String)
  | charterError (project : String) (r : Charter.Refusal)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Human-readable refusal message. -/
def refusalMessage : Refusal → String
  | .missing k => s!"missing {k}"
  | .wrongType k => s!"wrong type for {k}"
  | .empty k => s!"empty {k}"
  | .invalidStatus s => s!"invalid project status: {s}"
  | .invalidScopeType s => s!"invalid charter scope_type: {s}"
  | .invalidVersion v => s!"invalid charter version {v} (must be >= 1)"
  | .invalidAction a => s!"invalid autonomy action: {a}"
  | .duplicateGoal p gid => s!"duplicate goal {gid} in project {p}"
  | .duplicateProject p => s!"duplicate project slug {p}"
  | .charterError p r => s!"charter error in {p}: {repr r}"

/-- Canonical string name of a `Charter.Action`. -/
def actionToName : Charter.Action → String
  | .landInProject => "landInProject"
  | .spend => "spend"
  | .deleteData => "deleteData"
  | .touchSecrets => "touchSecrets"
  | .actOutsideProject => "actOutsideProject"
  | .editCharter => "editCharter"
  | .editDecisions => "editDecisions"

theorem actionOfName_actionToName (a : Charter.Action) : actionOfName (actionToName a) = some a := by
  cases a <;> rfl

/-! ## Typed DB Rows -/

/-- Typed row of `lung.projects`. -/
structure ProjectRow where
  projectId        : String
  slug             : String
  name             : String
  repoUrl          : String
  problemStatement : String
  status           : String := "active"
  deriving DecidableEq, Repr

/-- Typed row of `lung.goals`. -/
structure GoalRow where
  goalId    : String
  projectId : String
  slug      : String
  title     : String
  priority  : Nat
  active    : Bool := true
  deriving DecidableEq, Repr

/-- Typed row of `lung.charters` joined with its project's `slug` and `repo_url`. -/
structure CharterRow where
  charterId   : String
  scopeType   : String := "project"
  scopeId     : String
  projectSlug : String
  repoUrl     : String
  version     : Nat
  steward     : Option String := none
  budget      : Option Budget := none
  autonomy    : Autonomy := ⟨[]⟩
  deriving DecidableEq, Repr

/-- Well-formedness of a `ProjectRow`. -/
def ProjectRow.wellFormed (p : ProjectRow) : Bool :=
  !p.projectId.isEmpty &&
  !p.slug.isEmpty &&
  !p.name.isEmpty &&
  !p.repoUrl.isEmpty &&
  !p.problemStatement.isEmpty &&
  (p.status == "active" || p.status == "archived")

/-- Well-formedness of a `GoalRow`. -/
def GoalRow.wellFormed (g : GoalRow) : Bool :=
  !g.goalId.isEmpty &&
  !g.projectId.isEmpty &&
  !g.slug.isEmpty &&
  !g.title.isEmpty

/-- Well-formedness of a `CharterRow`. -/
def CharterRow.wellFormed (c : CharterRow) : Bool :=
  !c.charterId.isEmpty &&
  (c.scopeType == "organisation" || c.scopeType == "portfolio" || c.scopeType == "project") &&
  !c.scopeId.isEmpty &&
  !c.projectSlug.isEmpty &&
  !c.repoUrl.isEmpty &&
  0 < c.version

/-! ## Canonical JSON Encoding -/

def ProjectRow.fields (p : ProjectRow) : List (String × Json) :=
  [ ("project_id", Json.str p.projectId)
  , ("slug", Json.str p.slug)
  , ("name", Json.str p.name)
  , ("repo_url", Json.str p.repoUrl)
  , ("problem_statement", Json.str p.problemStatement)
  , ("status", Json.str p.status) ]

def ProjectRow.keys : List String :=
  ["project_id", "slug", "name", "repo_url", "problem_statement", "status"]

def ProjectRow.toJson (p : ProjectRow) : Json :=
  Json.mkObj p.fields

def GoalRow.fields (g : GoalRow) : List (String × Json) :=
  [ ("goal_id", Json.str g.goalId)
  , ("project_id", Json.str g.projectId)
  , ("slug", Json.str g.slug)
  , ("title", Json.str g.title)
  , ("priority", (g.priority : Json))
  , ("active", Json.bool g.active) ]

def GoalRow.keys : List String :=
  ["goal_id", "project_id", "slug", "title", "priority", "active"]

def GoalRow.toJson (g : GoalRow) : Json :=
  Json.mkObj g.fields

private def budgetToJson : Option Budget → Json
  | none => Json.null
  | some b => Json.mkObj [("amount_pico", (b.amountPico : Json)), ("window_seconds", (b.windowSeconds : Json))]

private def autonomyToJson (a : Autonomy) : Json :=
  Json.mkObj [("alone", Json.arr (a.alone.map (fun act => Json.str (actionToName act))).toArray)]

def CharterRow.fields (c : CharterRow) : List (String × Json) :=
  [ ("charter_id", Json.str c.charterId)
  , ("scope_type", Json.str c.scopeType)
  , ("scope_id", Json.str c.scopeId)
  , ("project_slug", Json.str c.projectSlug)
  , ("repo_url", Json.str c.repoUrl)
  , ("version", (c.version : Json))
  , ("steward", match c.steward with | none => Json.null | some s => Json.str s)
  , ("budget", budgetToJson c.budget)
  , ("autonomy", autonomyToJson c.autonomy) ]

def CharterRow.keys : List String :=
  ["charter_id", "scope_type", "scope_id", "project_slug", "repo_url", "version", "steward", "budget", "autonomy"]

def CharterRow.toJson (c : CharterRow) : Json :=
  Json.mkObj c.fields

/-! ## Fail-Closed JSON Decoding -/

private def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok .null => none | .ok v => some v | .error _ => none

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok s
  | some _ => .error (.wrongType k)

private def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok (some s)
  | some _ => .error (.wrongType k)

private def reqNat (j : Json) (k : String) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

private def optBool (j : Json) (k : String) (defaultVal : Bool) : Except Refusal Bool :=
  match fieldOf j k with
  | none => .ok defaultVal
  | some (.bool b) => .ok b
  | some _ => .error (.wrongType k)

private def decodeActions : List Json → Except Refusal (List Action)
  | [] => .ok []
  | .str s :: rest =>
    match actionOfName s with
    | none => .error (.invalidAction s)
    | some a => do
      let tl ← decodeActions rest
      .ok (a :: tl)
  | _ :: _ => .error (.wrongType "autonomy.alone")

private def decodeAutonomy (j : Json) : Except Refusal Autonomy :=
  match fieldOf j "autonomy" with
  | none => .ok ⟨[]⟩
  | some a =>
    match fieldOf a "alone" with
    | none => .ok ⟨[]⟩
    | some (.arr xs) => do
      let acts ← decodeActions xs.toList
      .ok ⟨acts⟩
    | some _ => .error (.wrongType "autonomy.alone")

private def decodeBudget (j : Json) : Except Refusal (Option Budget) :=
  match fieldOf j "budget" with
  | none => .ok none
  | some b => do
    let amt ← reqNat b "amount_pico"
    let win ← reqNat b "window_seconds"
    .ok (some ⟨amt, win⟩)

/-- Decode a `ProjectRow` from JSON, failing closed on missing/empty fields or invalid status. -/
def ProjectRow.ofJson (j : Json) : Except Refusal ProjectRow := do
  let projectId ← reqStr j "project_id"
  let slug ← reqStr j "slug"
  let name ← reqStr j "name"
  let repoUrl ← reqStr j "repo_url"
  let problemStatement ← reqStr j "problem_statement"
  let status ← match fieldOf j "status" with
    | none => .ok "active"
    | some (.str s) =>
      if s == "active" || s == "archived" then .ok s
      else .error (.invalidStatus s)
    | some _ => .error (.wrongType "status")
  .ok { projectId, slug, name, repoUrl, problemStatement, status }

/-- Decode a `GoalRow` from JSON, failing closed on missing/empty fields or wrong types. -/
def GoalRow.ofJson (j : Json) : Except Refusal GoalRow := do
  let goalId ← reqStr j "goal_id"
  let projectId ← reqStr j "project_id"
  let slug ← reqStr j "slug"
  let title ← reqStr j "title"
  let priority ← reqNat j "priority"
  let active ← optBool j "active" true
  .ok { goalId, projectId, slug, title, priority, active }

/-- Decode a `CharterRow` from JSON, failing closed on invalid scope, version <= 0, or bad budget/autonomy. -/
def CharterRow.ofJson (j : Json) : Except Refusal CharterRow := do
  let charterId ← reqStr j "charter_id"
  let scopeType ← reqStr j "scope_type"
  if !(scopeType == "organisation" || scopeType == "portfolio" || scopeType == "project") then
    .error (.invalidScopeType scopeType)
  let scopeId ← reqStr j "scope_id"
  let projectSlug ← reqStr j "project_slug"
  let repoUrl ← reqStr j "repo_url"
  let version ← reqNat j "version"
  if version == 0 then .error (.invalidVersion 0)
  let steward ← optStr j "steward"
  let budget ← decodeBudget j
  let autonomy ← decodeAutonomy j
  .ok { charterId, scopeType, scopeId, projectSlug, repoUrl, version, steward, budget, autonomy }

/-! ## Soundness and Refusal Theorems -/

theorem ProjectRow.get {p : ProjectRow} {k : String} {v : Json}
    (hm : (k, v) ∈ p.fields) : p.toJson.getObjVal? k = .ok v :=
  mkObj_get p.fields ProjectRow.keys (by simp [ProjectRow.fields, ProjectRow.keys]) (by decide) hm

theorem GoalRow.get {g : GoalRow} {k : String} {v : Json}
    (hm : (k, v) ∈ g.fields) : g.toJson.getObjVal? k = .ok v :=
  mkObj_get g.fields GoalRow.keys (by simp [GoalRow.fields, GoalRow.keys]) (by decide) hm

theorem CharterRow.get {c : CharterRow} {k : String} {v : Json}
    (hm : (k, v) ∈ c.fields) : c.toJson.getObjVal? k = .ok v :=
  mkObj_get c.fields CharterRow.keys (by simp [CharterRow.fields, CharterRow.keys]) (by decide) hm

private theorem reqStr_ne_empty {j : Json} {k s : String} (h : reqStr j k = .ok s) :
    s.isEmpty = false := by
  unfold reqStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

/-- Soundness: every `ProjectRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem ProjectRow.ofJson_wellFormed (j : Json) (p : ProjectRow) (h : ProjectRow.ofJson j = .ok p) :
    p.wellFormed = true := by
  unfold ProjectRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hpid : reqStr j "project_id" with
  | error e => rw [hpid] at h; cases h
  | ok pid =>
    rw [hpid] at h; dsimp only at h
    cases hsl : reqStr j "slug" with
    | error e => rw [hsl] at h; cases h
    | ok slug =>
      rw [hsl] at h; dsimp only at h
      cases hnm : reqStr j "name" with
      | error e => rw [hnm] at h; cases h
      | ok name =>
        rw [hnm] at h; dsimp only at h
        cases hru : reqStr j "repo_url" with
        | error e => rw [hru] at h; cases h
        | ok repoUrl =>
          rw [hru] at h; dsimp only at h
          cases hps : reqStr j "problem_statement" with
          | error e => rw [hps] at h; cases h
          | ok ps =>
            rw [hps] at h; dsimp only at h

            cases hf : fieldOf j "status" with
            | none =>
              simp only [hf] at h
              cases h
              simp [ProjectRow.wellFormed, reqStr_ne_empty hpid, reqStr_ne_empty hsl,
                reqStr_ne_empty hnm, reqStr_ne_empty hru, reqStr_ne_empty hps]
            | some v =>
              cases v with
              | str s =>
                by_cases hs : (s == "active" || s == "archived") = true
                · simp only [hf, hs, ↓reduceIte, Except.ok.injEq] at h
                  subst h
                  simp [ProjectRow.wellFormed, reqStr_ne_empty hpid, reqStr_ne_empty hsl,
                    reqStr_ne_empty hnm, reqStr_ne_empty hru, reqStr_ne_empty hps, hs]
                · simp [hf, hs] at h
              | _ => simp [hf] at h

/-- Soundness: every `GoalRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem GoalRow.ofJson_wellFormed (j : Json) (g : GoalRow) (h : GoalRow.ofJson j = .ok g) :
    g.wellFormed = true := by
  unfold GoalRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hgid : reqStr j "goal_id" with
  | error e => rw [hgid] at h; cases h
  | ok gid =>
    rw [hgid] at h; dsimp only at h
    cases hpid : reqStr j "project_id" with
    | error e => rw [hpid] at h; cases h
    | ok pid =>
      rw [hpid] at h; dsimp only at h
      cases hsl : reqStr j "slug" with
      | error e => rw [hsl] at h; cases h
      | ok slug =>
        rw [hsl] at h; dsimp only at h
        cases hti : reqStr j "title" with
        | error e => rw [hti] at h; cases h
        | ok title =>
          rw [hti] at h; dsimp only at h
          cases hpr : reqNat j "priority" with
          | error e => rw [hpr] at h; cases h
          | ok prio =>
            rw [hpr] at h; dsimp only at h
            cases hac : optBool j "active" true with
            | error e => rw [hac] at h; cases h
            | ok active =>
              rw [hac] at h; cases h
              simp [GoalRow.wellFormed, reqStr_ne_empty hgid, reqStr_ne_empty hpid,
                reqStr_ne_empty hsl, reqStr_ne_empty hti]

/-- Soundness: every `CharterRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem CharterRow.ofJson_wellFormed (j : Json) (c : CharterRow) (h : CharterRow.ofJson j = .ok c) :
    c.wellFormed = true := by
  unfold CharterRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hcid : reqStr j "charter_id" with
  | error e => rw [hcid] at h; cases h
  | ok cid =>
    rw [hcid] at h; dsimp only at h
    cases hst : reqStr j "scope_type" with
    | error e => rw [hst] at h; cases h
    | ok st =>
      rw [hst] at h; dsimp only at h
      split at h; · cases h
      rename_i hst_ok
      have hst_ok' : (st == "organisation" || st == "portfolio" || st == "project") = true := by
        cases hs : (st == "organisation" || st == "portfolio" || st == "project") <;> simp_all
      cases hsid : reqStr j "scope_id" with
      | error e => rw [hsid] at h; cases h
      | ok sid =>
        rw [hsid] at h; dsimp only at h
        cases hps : reqStr j "project_slug" with
        | error e => rw [hps] at h; cases h
        | ok pslug =>
          rw [hps] at h; dsimp only at h
          cases hru : reqStr j "repo_url" with
          | error e => rw [hru] at h; cases h
          | ok rurl =>
            rw [hru] at h; dsimp only at h
            cases hver : reqNat j "version" with
            | error e => rw [hver] at h; cases h
            | ok ver =>
              rw [hver] at h; dsimp only at h
              split at h; · cases h
              rename_i hver_nz
              have hver_pos : 0 < ver := by
                cases ver with
                | zero => simp at hver_nz
                | succ n => exact Nat.succ_pos n
              cases hstw : optStr j "steward" with
              | error e => rw [hstw] at h; cases h
              | ok stw =>
                rw [hstw] at h; dsimp only at h
                cases hbdg : decodeBudget j with
                | error e => rw [hbdg] at h; cases h
                | ok bdg =>
                  rw [hbdg] at h; dsimp only at h
                  cases haut : decodeAutonomy j with
                  | error e => rw [haut] at h; cases h
                  | ok aut =>
                    rw [haut] at h; cases h
                    simp [CharterRow.wellFormed, reqStr_ne_empty hcid, hst_ok',
                      reqStr_ne_empty hsid, reqStr_ne_empty hps, reqStr_ne_empty hru, hver_pos]

/-- Missing `slug` on `ProjectRow.ofJson` fails closed. -/
theorem ProjectRow.ofJson_missing_slug (j : Json) (pid : String)
    (hpid : reqStr j "project_id" = .ok pid) (hslug : fieldOf j "slug" = none) :
    ProjectRow.ofJson j = .error (.missing "slug") := by
  unfold ProjectRow.ofJson
  simp only [Bind.bind, Except.bind, hpid]
  simp [reqStr, hslug]

/-- Invalid `scope_type` on `CharterRow.ofJson` fails closed. -/
theorem CharterRow.ofJson_invalid_scopeType (j : Json) (cid st : String)
    (hcid : reqStr j "charter_id" = .ok cid)
    (hst : reqStr j "scope_type" = .ok st)
    (hbad : (st == "organisation" || st == "portfolio" || st == "project") = false) :
    CharterRow.ofJson j = .error (.invalidScopeType st) := by
  unfold CharterRow.ofJson
  simp [hcid, hst, hbad, bind, Except.bind]

/-! ## DB Projection to `LungSpec.Charter.Charter` -/

private def goalBefore (a b : GoalRow) : Bool :=
  if a.priority != b.priority then decide (a.priority ≤ b.priority)
  else decide (a.slug ≤ b.slug)

/-- Project one `(ProjectRow, CharterRow, List GoalRow)` into `LungSpec.Charter.Charter`. -/
def toCharter (p : ProjectRow) (c : CharterRow) (gs : List GoalRow) : Except Refusal Charter.Charter := do
  let pGoals := sortBy goalBefore (gs.filter fun g => g.projectId == p.projectId)
  let goals := pGoals.map fun g =>
    ({ id := g.slug, text := g.title, priority := g.priority, active := g.active } : Charter.Goal)
  match Charter.firstDup (goals.map (·.id)) with
  | some d => .error (.duplicateGoal p.slug d)
  | none =>
    .ok { project := p.slug
        , repoUrl := p.repoUrl
        , steward := c.steward
        , budget := c.budget
        , goals := goals
        , autonomy := c.autonomy
        , version := c.version }

/-- Ordering on `Charter.Charter` by project slug. -/
def charterBefore (a b : Charter.Charter) : Bool :=
  decide (a.project ≤ b.project)

theorem charterBefore_totalPre : TotalPre charterBefore where
  trans _ _ _ hab hbc := by
    simp only [charterBefore, decide_eq_true_eq] at *
    exact String.le_trans hab hbc
  total a b := by
    simp only [Bool.or_eq_true, charterBefore, decide_eq_true_eq]
    exact String.le_total a.project b.project

theorem charterBefore_antisymm {a b : Charter.Charter} (h1 : charterBefore a b = true) (h2 : charterBefore b a = true) :
    a.project = b.project := by
  simp only [charterBefore, decide_eq_true_eq] at *
  exact String.le_antisymm h1 h2

/-- Decode JSON lines from `lung.projects`, `lung.goals`, and `lung.charters` into sorted `Charter.Charter`s. -/
def decodeDbCharters (projLines goalLines charterLines : List String) : Except String (List Charter.Charter) := do
  let projects ← projLines.mapM fun l => Json.parse l >>= fun j => (ProjectRow.ofJson j).mapError refusalMessage
  let goals ← goalLines.mapM fun l => Json.parse l >>= fun j => (GoalRow.ofJson j).mapError refusalMessage
  let charters ← charterLines.mapM fun l => Json.parse l >>= fun j => (CharterRow.ofJson j).mapError refusalMessage
  match Charter.firstDup (projects.map (·.slug)) with
  | some dup => .error s!"duplicate project slug in lung.projects: {dup}"
  | none =>
    let projected ← charters.filter (fun c => c.scopeType == "project") |>.mapM fun c =>
      match projects.find? (fun p => p.projectId == c.scopeId) with
      | none => .error s!"charter {c.charterId} references missing project {c.scopeId}"
      | some p => (toCharter p c goals).mapError refusalMessage
    .ok (sortBy charterBefore projected)

/-! ## SQL Queries and `docs/charters/*.json` Importer -/

/-- SQL query selecting active projects as JSON lines. -/
def selectProjectsSql : String :=
  "select json_build_object(" ++
    "'project_id', project_id::text, " ++
    "'slug', slug, " ++
    "'name', name, " ++
    "'repo_url', repo_url, " ++
    "'problem_statement', problem_statement, " ++
    "'status', status" ++
  ") from lung.projects where status = 'active' order by slug asc"

/-- SQL query selecting goals as JSON lines. -/
def selectGoalsSql : String :=
  "select json_build_object(" ++
    "'goal_id', goal_id::text, " ++
    "'project_id', project_id::text, " ++
    "'slug', slug, " ++
    "'title', title, " ++
    "'priority', priority, " ++
    "'active', (horizon <> 'archived')" ++
  ") from lung.goals where slug <> 'unassigned' order by project_id asc, priority asc, slug asc"

/-- SQL query selecting project charters as JSON lines. -/
def selectChartersSql : String :=
  "select json_build_object(" ++
    "'charter_id', c.charter_id::text, " ++
    "'scope_type', c.scope_type, " ++
    "'scope_id', c.scope_id::text, " ++
    "'project_slug', p.slug, " ++
    "'repo_url', p.repo_url, " ++
    "'version', c.version, " ++
    "'steward', c.steward, " ++
    "'budget', case when c.budget_amount_pico is null or c.budget_window_s is null then null " ++
      "else json_build_object('amount_pico', c.budget_amount_pico, 'window_seconds', c.budget_window_s) end, " ++
    "'autonomy', coalesce(c.policy_ceilings->'autonomy', '{\"alone\":[]}'::jsonb)" ++
  ") from lung.charters c join lung.projects p on p.project_id = c.scope_id " ++
  "where c.scope_type = 'project' and p.status = 'active' order by p.slug asc"

/-- Whether a filename is a charter JSON file. -/
def isCharterFile (name : String) : Bool := name.endsWith ".json"

private def decodeOneCharterFile : String × Option String → Except String Charter.Charter
  | (n, none) => .error s!"cannot read charter file {n}"
  | (n, some raw) => do
    let j ← Json.parse raw
    match Charter.decode j with
    | .error r => .error (refusalMessage (.charterError n r))
    | .ok c => .ok c

/-- Decode a directory of `docs/charters/*.json` entries, refusing unreadable/invalid files or duplicate project slugs. -/
def decodeCharterFiles (files : List (String × Option String)) : Except String (List Charter.Charter) := do
  let jsonFiles := sortBy (fun a b => decide (a.1 ≤ b.1)) (files.filter fun f => isCharterFile f.1)
  let cs ← jsonFiles.mapM decodeOneCharterFile
  if cs.isEmpty then .error "no charter files found"
  match Charter.firstDup (cs.map (·.project)) with
  | some dup => .error (refusalMessage (.duplicateProject dup))
  | none => .ok (sortBy charterBefore cs)

private def problemStatementOf (c : Charter.Charter) : String :=
  match c.goals.head? with
  | some g => if g.text.isEmpty then s!"Project {c.project}" else g.text
  | none => s!"Project {c.project}"

private def sqlOptText : Option String → String
  | none => "null"
  | some s => sqlQuote s

private def sqlOptNat : Option Nat → String
  | none => "null"
  | some n => toString n

/-- Generate transactional, idempotent SQL to upsert `Charter.Charter`s into
`lung.projects`, `lung.goals`, and `lung.charters`. -/
def importSql (cs : List Charter.Charter) : String :=
  let stmts := cs.flatMap fun c =>
    let pid := deterministicUuid s!"project:{c.project}"
    let cid := deterministicUuid s!"charter:project:{pid}"
    let ps := problemStatementOf c
    let projStmt :=
      s!"insert into lung.projects (project_id, slug, name, repo_url, problem_statement, status) " ++
      s!"values ({sqlQuote pid}, {sqlQuote c.project}, {sqlQuote c.project}, {sqlQuote c.repoUrl}, {sqlQuote ps}, 'active') " ++
      "on conflict (slug) do update set repo_url = excluded.repo_url, status = 'active', updated_at = now();"
    let goalStmts := c.goals.map fun g =>
      let gid := deterministicUuid s!"goal:{pid}:{g.id}"
      let horizon := if g.active then "" else "archived"
      s!"insert into lung.goals (goal_id, project_id, slug, title, priority, horizon) " ++
      s!"values ({sqlQuote gid}, (select project_id from lung.projects where slug = {sqlQuote c.project}), {sqlQuote g.id}, {sqlQuote g.text}, {g.priority}, {sqlQuote horizon}) " ++
      "on conflict (project_id, slug) do update set title = excluded.title, priority = excluded.priority, horizon = excluded.horizon, updated_at = now();"
    let amtOpt := c.budget.map (·.amountPico)
    let winOpt := c.budget.map (·.windowSeconds)
    let ceilings := Json.mkObj [("autonomy", autonomyToJson c.autonomy)]
    let charterStmt :=
      s!"insert into lung.charters (charter_id, scope_type, scope_id, version, steward, budget_amount_pico, budget_window_s, policy_ceilings) " ++
      s!"values ({sqlQuote cid}, 'project', (select project_id from lung.projects where slug = {sqlQuote c.project}), {c.version}, {sqlOptText c.steward}, {sqlOptNat amtOpt}, {sqlOptNat winOpt}, {sqlQuote ceilings.compress}::jsonb) " ++
      "on conflict (scope_type, scope_id) do update set version = excluded.version, steward = excluded.steward, " ++
      "budget_amount_pico = excluded.budget_amount_pico, budget_window_s = excluded.budget_window_s, " ++
      "policy_ceilings = excluded.policy_ceilings, updated_at = now();"
    [projStmt] ++ goalStmts ++ [charterStmt]
  "\n".intercalate (["begin;"] ++ stmts ++ ["commit;"])

/-! ## Gateway View & Text Rendering -/

private def charterToJson (c : Charter.Charter) : Json :=
  let budgetJ := match c.budget with
    | none => Json.null
    | some b => Json.mkObj [("amountPico", (b.amountPico : Json)), ("windowSeconds", (b.windowSeconds : Json))]
  let goalsJ := Json.arr (c.goals.map fun g => Json.mkObj
    [ ("id", Json.str g.id)
    , ("text", Json.str g.text)
    , ("priority", (g.priority : Json))
    , ("active", Json.bool g.active) ]).toArray
  Json.mkObj
    [ ("project", Json.str c.project)
    , ("repoUrl", Json.str c.repoUrl)
    , ("version", (c.version : Json))
    , ("steward", match c.steward with | none => Json.null | some s => Json.str s)
    , ("budget", budgetJ)
    , ("goals", goalsJ)
    , ("autonomy", autonomyToJson c.autonomy) ]

/-- Render sorted charters into the canonical `charters.v1` gateway JSON envelope. -/
def renderGatewayView (tenant : String) (asOfMs : Nat) (cs : List Charter.Charter) : String :=
  let sorted := sortBy charterBefore cs
  let env := Json.mkObj
    [ ("as_of_ms", toJson asOfMs)
    , ("data", Json.mkObj [("charters", Json.arr (sorted.map charterToJson).toArray)])
    , ("freshness", Json.str "live")
    , ("project", Json.null)
    , ("tenant", Json.str tenant)
    , ("view", Json.str "charters.v1") ]
  env.compress

/-- Render sorted charters as human-readable text. -/
def renderText (cs : List Charter.Charter) : String :=
  let sorted := sortBy charterBefore cs
  let lines := if sorted.isEmpty then ["(none)"]
    else sorted.map fun c =>
      let bStr := match c.budget with | none => "none" | some b => s!"{b.amountPico}/{b.windowSeconds}s"
      s!"- {c.project} (v{c.version}, goals={c.goals.length}, budget={bStr}, repo={c.repoUrl})"
  "\n".intercalate (["# Project Charters"] ++ lines)

/-! ## Pure Program over Ports -/

/-- Ports for `lung-queue charters` and `lung-queue charters import`. -/
structure Ports (m : Type → Type) where
  queryProjects : m (Except QueueCli.Err (List String))
  queryGoals    : m (Except QueueCli.Err (List String))
  queryCharters : m (Except QueueCli.Err (List String))
  listDir       : String → m (Option (List String))
  readFile      : String → m (Option String)
  execSql       : String → m (Except QueueCli.Err String)
  nowMs         : m Nat
  out           : String → m Unit
  errLine       : String → m Unit

/-- `lung-queue charters [--json]`: read projects, goals, and charters from Postgres and print canonical JSON or text. -/
def runCharters {m : Type → Type} [Monad m] (p : Ports m) (asJson : Bool) (tenant : String := "default") : m Nat := do
  match ← p.queryProjects with
  | .error e => do p.errLine e.message; pure e.exit
  | .ok ps =>
    match ← p.queryGoals with
    | .error e => do p.errLine e.message; pure e.exit
    | .ok gs =>
      match ← p.queryCharters with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok cs =>
        match decodeDbCharters ps gs cs with
        | .error msg => do p.errLine s!"lung-queue: charters: {msg}"; pure QueueCli.exitRefused
        | .ok charters => do
          if asJson then
            let ts ← p.nowMs
            p.out (renderGatewayView tenant ts charters)
          else
            p.out (renderText charters)
          pure QueueCli.exitOk

/-- `lung-queue charters import [DIR]`: read `*.json` files from `DIR`, validate, upsert transactionally, and print `charters.v1` JSON. -/
def runImport {m : Type → Type} [Monad m] (p : Ports m) (dirPath : String := "docs/charters") (tenant : String := "default") : m Nat := do
  match ← p.listDir dirPath with
  | none => do p.errLine s!"lung-queue: charters import: cannot read directory {dirPath}"; pure QueueCli.exitRefused
  | some names =>
    let files ← (names.filter isCharterFile).mapM fun n => do
      pure (n, ← p.readFile (dirPath ++ "/" ++ n))
    match decodeCharterFiles files with
    | .error msg => do p.errLine s!"lung-queue: charters import: {msg}"; pure QueueCli.exitRefused
    | .ok cs =>
      match ← p.execSql (importSql cs) with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok _ => runCharters p true tenant

/-! ## Program Theorems and Non-Vacuity Witnesses -/

inductive Seen where
  | queryProjects
  | queryGoals
  | queryCharters
  | listDir (dir : String)
  | readFile (path : String)
  | execSql
  | nowMs
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts
    (ps gs cs : Except QueueCli.Err (List String))
    (dirNames : Option (List String) := none)
    (files : List (String × Option String) := [])
    (execRes : Except QueueCli.Err String := .ok "")
    (ts : Nat := 1763800000000) : Ports (StateM (List Seen)) where
  queryProjects := do modify (· ++ [.queryProjects]); pure ps
  queryGoals := do modify (· ++ [.queryGoals]); pure gs
  queryCharters := do modify (· ++ [.queryCharters]); pure cs
  listDir d := do modify (· ++ [.listDir d]); pure dirNames
  readFile path := do
    modify (· ++ [.readFile path])
    pure ((files.find? (fun kv => path.endsWith kv.1)).bind Prod.snd)
  execSql _ := do modify (· ++ [.execSql]); pure execRes
  nowMs := do modify (· ++ [.nowMs]); pure ts
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- Unreachable database on `charters` exits `e.exit` with one error line and nothing printed. -/
theorem charters_unreachable (e : QueueCli.Err) (asJson : Bool) :
    (runCharters (tracePorts (.error e) (.ok []) (.ok [])) asJson).run [] =
      (e.exit, [.queryProjects, .errLine e.message]) := by
  simp [runCharters, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Missing directory on `charters import` exits 2 before touching the database. -/
theorem import_missing_dir (dir : String) :
    (runImport (tracePorts (.ok []) (.ok []) (.ok []) none) dir).run [] =
      (QueueCli.exitRefused, [.listDir dir, .errLine s!"lung-queue: charters import: cannot read directory {dir}"]) := by
  simp [runImport, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Determinism: permuting charters with distinct project slugs produces byte-identical canonical JSON. -/
theorem render_deterministic (tenant : String) (ts : Nat) (a b : List Charter.Charter)
    (hp : a.Perm b) (hnd : (a.map (·.project)).Nodup) :
    renderGatewayView tenant ts a = renderGatewayView tenant ts b := by
  have hsort : sortBy charterBefore a = sortBy charterBefore b := by
    apply List.Perm.eq_of_pairwise (le := fun x y => charterBefore x y = true) _
      (sortBy_sorted charterBefore_totalPre a) (sortBy_sorted charterBefore_totalPre b)
    · exact ((sortBy_perm charterBefore a).trans hp).trans (sortBy_perm charterBefore b).symm
    · intro x y hx hy hxy hyx
      have hx' : x ∈ a := (sortBy_perm charterBefore a).mem_iff.1 hx
      have hy' : y ∈ a := hp.mem_iff.2 ((sortBy_perm charterBefore b).mem_iff.1 hy)
      have hid : x.project = y.project := charterBefore_antisymm hxy hyx
      have inj : ∀ {l : List Charter.Charter}, (l.map (·.project)).Nodup →
          ∀ {u v : Charter.Charter}, u ∈ l → v ∈ l → u.project = v.project → u = v := by
        intro l hl u v hu hv heq
        induction l with
        | nil => simp at hu
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.1 hu with hu' | hu' <;> rcases List.mem_cons.1 hv with hv' | hv'
          · rw [hu', hv']
          · exfalso; apply hl.1; rw [hu'] at heq; rw [heq]; exact List.mem_map_of_mem hv'
          · exfalso; apply hl.1; rw [hv'] at heq; rw [← heq]; exact List.mem_map_of_mem hu'
          · exact ih hl.2 hu' hv'
      exact inj hnd hx' hy' hid
  simp only [renderGatewayView, hsort]

/-! ## Non-vacuity Witnesses -/

def sampleProjectRow : ProjectRow :=
  { projectId := "00000000-0000-7000-8000-000000000001"
  , slug := "alpha"
  , name := "alpha"
  , repoUrl := "git@forge.example:org/alpha.git"
  , problemStatement := "Keep alpha green."
  , status := "active" }

def sampleGoalRow : GoalRow :=
  { goalId := "00000000-0000-7000-8000-000000000011"
  , projectId := "00000000-0000-7000-8000-000000000001"
  , slug := "g-1"
  , title := "Keep alpha green."
  , priority := 1
  , active := true }

def sampleCharterRow : CharterRow :=
  { charterId := "00000000-0000-7000-8000-000000000101"
  , scopeType := "project"
  , scopeId := "00000000-0000-7000-8000-000000000001"
  , projectSlug := "alpha"
  , repoUrl := "git@forge.example:org/alpha.git"
  , version := 1
  , steward := none
  , budget := some ⟨1000000000000, 604800⟩
  , autonomy := ⟨[.landInProject, .spend]⟩ }

example : sampleProjectRow.wellFormed = true := by decide
example : sampleGoalRow.wellFormed = true := by decide
example : sampleCharterRow.wellFormed = true := by decide

-- Canonical JSON round-trip witnesses:
example : ProjectRow.ofJson sampleProjectRow.toJson = .ok sampleProjectRow := by decide
example : GoalRow.ofJson sampleGoalRow.toJson = .ok sampleGoalRow := by decide
example : CharterRow.ofJson sampleCharterRow.toJson = .ok sampleCharterRow := by decide

-- Fail-closed witnesses:
example : ProjectRow.ofJson (Json.mkObj [("project_id", Json.str "p1")]) =
    .error (.missing "slug") := by decide
example : CharterRow.ofJson (Json.mkObj [
    ("charter_id", Json.str "c1"),
    ("scope_type", Json.str "invalid"),
    ("scope_id", Json.str "s1"),
    ("project_slug", Json.str "alpha"),
    ("repo_url", Json.str "u"),
    ("version", (1 : Json))]) = .error (.invalidScopeType "invalid") := by decide

-- DB-to-Charter projection witness (uses sortBy / mergeSort, so proved via simp):
example : (toCharter sampleProjectRow sampleCharterRow [sampleGoalRow]).toOption.map (·.project) = some "alpha" := by
  simp [toCharter, sampleProjectRow, sampleCharterRow, sampleGoalRow, sortBy, Charter.firstDup,
    Except.toOption]

-- Program refusal witnesses:
example : (runCharters (tracePorts (.error (.unreachable "down")) (.ok []) (.ok [])) true).run [] =
    (3, [.queryProjects, .errLine "lung-queue: queue unreachable: down"]) :=
  charters_unreachable (.unreachable "down") true

example : (runImport (tracePorts (.ok []) (.ok []) (.ok []) none) "missing-dir").run [] =
    (2, [.listDir "missing-dir", .errLine "lung-queue: charters import: cannot read directory missing-dir"]) :=
  import_missing_dir "missing-dir"

end LungSpec.CharterDb
