import LeanJson.Compat
import LungSpec.PlanState
import LungSpec.ProjectAdmission
import LungSpec.QueueCli
import LungSpec.RegisterView
import LungSpec.ProviderConfig
/-! # LungSpec.ProjectInit: `lung-queue project-init FILE` enforcing `ProjectAdmission`

Pure specification for new project creation:
1. Decodes a project initialization JSON document into a `ProjectDraft` (plus `slug` and `name`).
2. Runs `LungSpec.ProjectAdmission.admitProject` (Problem Statement -> Goals -> Initiatives -> Acyclic Causal Links).
   Refuses any incomplete, unlinked, or cyclic draft with a typed `AdmissionRefusal` before touching Postgres.
3. Emits transactional, idempotent SQL (`begin; ... commit;`) from the proved `AdmittedProject` only,
   upserting `lung.projects`, `lung.goals`, and `lung.initiatives`.
4. Renders the admitted orientation JSON on stdout (`renderAdmittedJson`).

Uses `LeanJson.Compat` (never `Lean.Data.Json`). Generic: no project, host, person, or vendor is named. -/
namespace LungSpec.ProjectInit
open LeanJson.Compat
open LungSpec.PlanState
open LungSpec.ProjectAdmission
open LungSpec.RegisterView (sqlQuote deterministicUuid optStr strOr natOr)

/-- Decoded project metadata paired with its `ProjectDraft` and optional repo URL / provider profile. -/
structure InitDraft where
  slug : String
  name : String
  repoUrl : String
  draft : ProjectDraft
  providerDoc : Option LungSpec.ProviderConfig.ImportDoc := none
  deriving DecidableEq, Repr

/-- Validated project initialization result carrying a proof-bearing `AdmittedProject`. -/
structure AdmittedInit where
  slug : String
  name : String
  repoUrl : String
  admitted : AdmittedProject
  providerDoc : Option LungSpec.ProviderConfig.ImportDoc := none

/-- Human-readable message for an `AdmissionRefusal`. -/
def refusalMessage : AdmissionRefusal → String
  | .emptyProblemStatement => "empty problem_statement"
  | .noGoals => "project must have at least one goal"
  | .invalidGoal gid => s!"invalid goal {gid}: slug, title, and metric must be non-empty"
  | .goalProjectMismatch gid pid => s!"goal {gid} project_id mismatch: {pid}"
  | .orphanInitiative iid gid => s!"orphan initiative {iid}: unknown goal {gid}"
  | .initiativeProjectMismatch iid pid => s!"initiative {iid} project_id mismatch: {pid}"
  | .selfCausalLink nid => s!"self causal link on {nid}"
  | .causalCycle l => s!"causal cycle involving {l.fromId} -> {l.toId}"

private def decodeGoal (defaultPid : String) (idx : Nat) (j : Json) : Except String Goal := do
  let slug ← j.getObjValAs? String "slug"
  let title ← j.getObjValAs? String "title"
  let metric := strOr j "metric" ""
  let projectId := strOr j "project_id" defaultPid
  let goalId := match optStr j "goal_id" with
    | some gid => if nonEmptyText gid then gid else deterministicUuid s!"goal:{projectId}:{slug}"
    | none =>
      let key := if nonEmptyText slug then slug else s!"idx-{idx}"
      deterministicUuid s!"goal:{projectId}:{key}"
  let target : Option Nat := match j.getObjVal? "target" with
    | .ok .null | .error _ => none
    | .ok v => (v.getNat?).toOption
  let priority := natOr j "priority" idx
  let horizon := strOr j "horizon" ""
  pure { goalId, projectId, slug, title, metric, target, priority, horizon }

private def decodeInitiative (defaultPid : String) (goals : List Goal) (idx : Nat) (j : Json) : Except String Initiative := do
  let slug ← j.getObjValAs? String "slug"
  let title ← j.getObjValAs? String "title"
  let projectId := strOr j "project_id" defaultPid
  let initiativeId := match optStr j "initiative_id" with
    | some iid => if nonEmptyText iid then iid else deterministicUuid s!"init:{projectId}:{slug}"
    | none =>
      let key := if nonEmptyText slug then slug else s!"idx-{idx}"
      deterministicUuid s!"init:{projectId}:{key}"
  let goalId := match optStr j "goal_id" with
    | some gid => gid
    | none => match optStr j "goal_slug" with
      | some gs => match goals.find? (fun g => g.slug == gs) with
        | some g => g.goalId
        | none => gs
      | none => ""
  let priority := natOr j "priority" idx
  pure {
    initiativeId
    projectId
    goalId
    slug
    title
    status := .proposed
    nextStep := .planItems
    waitingOnKind := .none
    waitingOnRef := ""
    waitingAskId := none
    evidence := []
    priority
    version := 1
  }

/-- Decode a project-init JSON document into an `InitDraft`. -/
def decodeDraft (raw : String) : Except String InitDraft := do
  let j ← Json.parse raw
  let slug ← j.getObjValAs? String "slug"
  if !nonEmptyText slug then throw "empty project slug"
  let name := match optStr j "name" with
    | some n => if nonEmptyText n then n else slug
    | none => slug
  let projectId := match optStr j "project_id" with
    | some pid => if nonEmptyText pid then pid else deterministicUuid s!"project:{slug}"
    | none => deterministicUuid s!"project:{slug}"
  let repoUrl := (strOr j "repo_url" "").trimAscii.toString
  if repoUrl != "" && repoUrl.toList.any Char.isWhitespace then
    throw "repo_url must not contain whitespace"
  let problemStatement := strOr j "problem_statement" ""
  let gArr ← match j.getObjVal? "goals" with
    | .ok (.arr a) => pure a.toList
    | .ok _ => throw "goals must be a JSON array"
    | .error _ => pure []
  let goals ← (gArr.zipIdx 0).mapM fun (gj, idx) => decodeGoal projectId idx gj
  let iArr ← match j.getObjVal? "initiatives" with
    | .ok (.arr a) => pure a.toList
    | .ok _ => throw "initiatives must be a JSON array"
    | .error _ => pure []
  let initiatives ← (iArr.zipIdx 0).mapM fun (ij, idx) => decodeInitiative projectId goals idx ij
  let cArr ← match j.getObjVal? "causal_links" with
    | .ok (.arr a) => pure a.toList
    | .ok _ => throw "causal_links must be a JSON array"
    | .error _ => pure []
  let causalLinks ← cArr.mapM CausalLink.ofJson
  let providerDoc ← match j.getObjVal? "provider_profile" with
    | .error _ | .ok .null => pure none
    | .ok pjson =>
      let docJson := Json.mkObj [("version", (1 : Nat)), ("projects", Json.mkObj [(slug, pjson)])]
      let doc ← LungSpec.ProviderConfig.decodeImportJson docJson
      pure (some doc)
  pure { slug, name, repoUrl, draft := { projectId, problemStatement, goals, initiatives, causalLinks }, providerDoc }

/-- Decode JSON and enforce `LungSpec.ProjectAdmission.admitProject` (fail-closed). -/
def admitProjectJson (raw : String) : Except String AdmittedInit := do
  let idraft ← decodeDraft raw
  match admitProject idraft.draft with
  | .error r => throw (refusalMessage r)
  | .ok admitted => pure { slug := idraft.slug, name := idraft.name, repoUrl := idraft.repoUrl, admitted, providerDoc := idraft.providerDoc }

private def optNatSql : Option Nat → String
  | none => "null"
  | some n => toString n

/-- Generate transactional, idempotent SQL from a proof-bearing `AdmittedProject`.
Only an `AdmittedProject` can produce SQL here. -/
def initProjectSql (slug name repoUrl : String) (p : AdmittedProject)
    (providerDoc : Option LungSpec.ProviderConfig.ImportDoc := none) : String :=
  let pid := sqlQuote p.projectId
  let causalJson := (Json.arr (p.orientation.causalLinks.map CausalLink.toJson).toArray).compress
  let projStmt :=
    s!"insert into lung.projects (project_id, slug, name, repo_url, problem_statement, causal_links, status) values ({pid}, {sqlQuote slug}, {sqlQuote name}, {sqlQuote repoUrl}, {sqlQuote p.orientation.problemStatement}, {sqlQuote causalJson}::jsonb, 'active') on conflict (slug) do update set name = excluded.name, repo_url = excluded.repo_url, problem_statement = excluded.problem_statement, causal_links = excluded.causal_links, status = 'active', updated_at = now();"
  let goalStmts := p.orientation.goals.map fun g =>
    s!"insert into lung.goals (goal_id, project_id, slug, title, metric, target, priority, horizon) values ({sqlQuote g.goalId}, {pid}, {sqlQuote g.slug}, {sqlQuote g.title}, {sqlQuote g.metric}, {optNatSql g.target}, {g.priority}, {sqlQuote g.horizon}) on conflict (project_id, slug) do update set title = excluded.title, metric = excluded.metric, target = excluded.target, priority = excluded.priority, horizon = excluded.horizon, updated_at = now();"
  let initStmts := p.orientation.initiatives.map fun i =>
    s!"insert into lung.initiatives (initiative_id, project_id, goal_id, slug, title, summary, status, next_step, priority) values ({sqlQuote i.initiativeId}, {pid}, {sqlQuote i.goalId}, {sqlQuote i.slug}, {sqlQuote i.title}, '', 'proposed', 'plan_items', {i.priority}) on conflict (project_id, slug) do update set goal_id = excluded.goal_id, title = excluded.title, priority = excluded.priority, updated_at = now();"
  let provStmts := match providerDoc with
    | none => []
    | some doc => LungSpec.ProviderConfig.importStmts doc "project-init"
  "\n".intercalate (["begin;", projStmt] ++ goalStmts ++ initStmts ++ provStmts ++ ["commit;"])

/-- Render canonical JSON confirmation for an admitted project. -/
def renderAdmittedJson (slug name repoUrl : String) (p : AdmittedProject)
    (hasProviderProfile : Bool := false) : String :=
  (Json.mkObj
    [ ("ok", Json.bool true)
    , ("project_id", Json.str p.projectId)
    , ("slug", Json.str slug)
    , ("name", Json.str name)
    , ("repo_url", Json.str repoUrl)
    , ("has_provider_profile", Json.bool hasProviderProfile)
    , ("orientation", p.orientation.toJson) ]).compress

/-! ## Pure program over ports -/

/-- Ports for `lung-queue project-init FILE`. -/
structure Ports (m : Type → Type) where
  readFile : String → m (Option String)
  execSql  : String → m (Except QueueCli.Err String)
  out      : String → m Unit
  errLine  : String → m Unit

/-- `lung-queue project-init FILE`: read JSON, enforce `ProjectAdmission.admitProject`,
commit transactionally to Postgres, and print canonical orientation JSON. -/
def runProjectInit {m : Type → Type} [Monad m] (p : Ports m) (filePath : String) : m Nat := do
  match ← p.readFile filePath with
  | none =>
    p.errLine s!"lung-queue: project-init: cannot read {filePath}"
    pure QueueCli.exitRefused
  | some raw =>
    match admitProjectJson raw with
    | .error msg =>
      p.errLine s!"lung-queue: project-init: {msg}"
      pure QueueCli.exitRefused
    | .ok ai =>
      match ← p.execSql (initProjectSql ai.slug ai.name ai.repoUrl ai.admitted ai.providerDoc) with
      | .error e =>
        p.errLine e.message
        pure e.exit
      | .ok _ =>
        p.out (renderAdmittedJson ai.slug ai.name ai.repoUrl ai.admitted ai.providerDoc.isSome)
        pure QueueCli.exitOk

/-! ## Theorems and non-vacuity witnesses -/

inductive Seen where
  | readFile (path : String)
  | execSql (sql : String)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (fileText : Option String) (execRes : Except QueueCli.Err String := .ok "") :
    Ports (StateM (List Seen)) where
  readFile path := do modify (· ++ [.readFile path]); pure fileText
  execSql sql := do modify (· ++ [.execSql sql]); pure execRes
  out t := do modify (· ++ [.out t])
  errLine t := do modify (· ++ [.errLine t])

/-- Missing file exits 2 and never touches the database. -/
theorem projectInit_missing_file (path : String) :
    (runProjectInit (tracePorts none) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: project-init: cannot read {path}"]) := by
  simp [runProjectInit, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Any draft rejected by `admitProjectJson` exits 2 and never touches the database. -/
theorem projectInit_invalid_never_touches_db (path raw msg : String)
    (hbad : admitProjectJson raw = .error msg) :
    (runProjectInit (tracePorts (some raw)) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: project-init: {msg}"]) := by
  simp [runProjectInit, tracePorts, hbad, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Unreachable database fails closed with `e.exit` and prints nothing to stdout. -/
theorem projectInit_unreachable_fails_closed (path raw : String) (ai : AdmittedInit) (e : QueueCli.Err)
    (hok : admitProjectJson raw = .ok ai) :
    (runProjectInit (tracePorts (some raw) (.error e)) path).run [] =
      (e.exit, [.readFile path, .execSql (initProjectSql ai.slug ai.name ai.repoUrl ai.admitted ai.providerDoc), .errLine e.message]) := by
  simp [runProjectInit, tracePorts, hok, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Valid admitted project commits SQL once and prints canonical orientation JSON with exit 0. -/
theorem projectInit_valid_admits_and_commits (path raw : String) (ai : AdmittedInit)
    (hok : admitProjectJson raw = .ok ai) :
    (runProjectInit (tracePorts (some raw) (.ok "")) path).run [] =
      (QueueCli.exitOk,
        [.readFile path,
         .execSql (initProjectSql ai.slug ai.name ai.repoUrl ai.admitted ai.providerDoc),
         .out (renderAdmittedJson ai.slug ai.name ai.repoUrl ai.admitted ai.providerDoc.isSome)]) := by
  simp [runProjectInit, tracePorts, hok, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-! ## Non-vacuity witnesses -/

private def wValidJson : String :=
  "{\"slug\":\"proj-1\",\"name\":\"Project One\",\"repo_url\":\"git@forge.example:org/proj-1.git\",\"problem_statement\":\"Eliminate message loss\",\"goals\":[{\"slug\":\"reliability\",\"title\":\"Zero drops\",\"metric\":\"drop_rate\",\"priority\":1}],\"initiatives\":[{\"slug\":\"durable-queue\",\"goal_slug\":\"reliability\",\"title\":\"Durable queue\"}],\"causal_links\":[{\"from_id\":\"durable-queue\",\"to_id\":\"reliability\",\"kind\":\"unlocks\"}]}"

private def wValidWithProviderJson : String :=
  "{\"slug\":\"proj-1\",\"name\":\"Project One\",\"repo_url\":\"git@forge.example:org/proj-1.git\",\"problem_statement\":\"Eliminate message loss\",\"goals\":[{\"slug\":\"reliability\",\"title\":\"Zero drops\",\"metric\":\"drop_rate\",\"priority\":1}],\"initiatives\":[{\"slug\":\"durable-queue\",\"goal_slug\":\"reliability\",\"title\":\"Durable queue\"}],\"provider_profile\":{\"providers\":[{\"ref\":\"api-1\",\"kind\":\"api-adapter\",\"credential\":{\"source\":\"scope\",\"ref\":\"proj-1-api\"},\"allowance\":{\"id\":\"proj-1-usd\",\"unit\":\"credits\",\"grant\":{\"unlimited\":true},\"period\":\"none\",\"source\":\"counted\",\"overage\":\"refused\",\"check\":[\"claim\"]}}],\"models\":{\"fast\":[{\"providerRef\":\"api-1\",\"model\":\"m-1\"}],\"everyday\":[{\"providerRef\":\"api-1\",\"model\":\"m-1\"}],\"frontier\":[{\"providerRef\":\"api-1\",\"model\":\"m-1\"}],\"routeDefault\":\"everyday\"},\"limits\":{\"fusePico\":100,\"wallSeconds\":60}}}"

private def wEmptyProbJson : String :=
  "{\"slug\":\"proj-1\",\"problem_statement\":\"   \",\"goals\":[{\"slug\":\"reliability\",\"title\":\"Zero drops\",\"metric\":\"drop_rate\"}]}"

private def wNoGoalsJson : String :=
  "{\"slug\":\"proj-1\",\"problem_statement\":\"Eliminate message loss\",\"goals\":[]}"

private def wOrphanInitJson : String :=
  "{\"slug\":\"proj-1\",\"problem_statement\":\"Eliminate message loss\",\"goals\":[{\"slug\":\"reliability\",\"title\":\"Zero drops\",\"metric\":\"drop_rate\"}],\"initiatives\":[{\"slug\":\"i1\",\"goal_slug\":\"missing\",\"title\":\"Orphan\"}]}"

private def wCycleJson : String :=
  "{\"slug\":\"proj-1\",\"problem_statement\":\"Eliminate message loss\",\"goals\":[{\"slug\":\"reliability\",\"title\":\"Zero drops\",\"metric\":\"drop_rate\"}],\"causal_links\":[{\"from_id\":\"a\",\"to_id\":\"b\",\"kind\":\"unlocks\"},{\"from_id\":\"b\",\"to_id\":\"a\",\"kind\":\"rests_on\"}]}"

example : (admitProjectJson wValidJson).isOk = true := by native_decide
example : (admitProjectJson wValidWithProviderJson).isOk = true := by native_decide
private def errOf {α : Type} : Except String α → Option String
  | .error msg => some msg
  | .ok _ => none

example : errOf (admitProjectJson wEmptyProbJson) = some "empty problem_statement" := by native_decide
example : errOf (admitProjectJson wNoGoalsJson) = some "project must have at least one goal" := by native_decide
example : (admitProjectJson wOrphanInitJson).isOk = false := by native_decide
example : (admitProjectJson wCycleJson).isOk = false := by native_decide

end LungSpec.ProjectInit
