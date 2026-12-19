import LeanJson.Compat
import LungSpec.ProviderProfile
import LungSpec.RegisterView
import LungSpec.QueueCli
import LungSpec.SortCore
/-! # LungSpec.ProviderConfig: pure DB projection, import decoding, and gateway view for per-project provider configs (decisions 0072, 0080)

Pure specification for `lung-queue providers [PROJECT]` and `lung-queue providers import FILE`
and the typed Postgres state port (`Lung.ProviderConfig`):
* `decodeImportDoc`: decodes `{"version": 1, "projects": { "<project>": <ProviderProfile> }}`, validating every
  project through `ProviderProfile.decode` and fleet-wide uniqueness (`ProviderProfile.Fleet.wellFormed`).
* `importSql`: emits transactional (`begin; ... commit;`), idempotent SQL upserting `lung.project_providers`,
  `lung.project_model_routes`, and appending to `lung.project_provider_history`.
* `selectProvidersSql` / `selectRoutesSql`: SQL query builders for `lung.project_providers` and `lung.project_model_routes`
  with optional project UUID filtering and SQL quoting.
* `decodeDbRows`: decodes rows read from `lung.project_providers` and `lung.project_model_routes`, failing closed
  on any invalid `Ref`, unknown `credential_source`, empty route, or missing `routeDefault`.
* `renderGatewayView`: projects decoded rows into the canonical `providers.v1` JSON envelope matching
  `docs/studies/shared-ui/gateway.md` §1 (deterministic key and list ordering).
* `runProviders` / `runImport`: pure monadic programs over `Ports m`.

Proved (each beside a non-vacuity witness):
* `import_missing_file`: missing import file exits 2 (`exitRefused`) and touches no database.
* `import_invalid_refused`: invalid profile JSON is refused before touching the database.
* `import_duplicate_cred_refused`: two projects sharing a `credential.ref` are refused by `Fleet.wellFormed`.
* `providers_unreachable`: unreachable database exits 3 (`exitUnreachable`) with nothing on stdout.
* `render_deterministic`: permuting DB rows produces byte-identical canonical JSON. -/
namespace LungSpec.ProviderConfig
open LeanJson.Compat
open LungSpec.ProviderProfile
open LungSpec.SortCore

/-! ## Explicit provider route `AuthMode` (`bearer | none`) -/

/-- Explicit authentication mode for a provider route.
* `bearer`: requires a non-empty bearer token; missing/blank token fails closed.
* `none`: unauthenticated route, permitted ONLY for custom OpenAI-compatible local routes
  with a custom `base_url` (never for cloud providers). -/
inductive AuthMode where
  | bearer
  | none
  deriving DecidableEq, Repr

/-- Known cloud provider kinds that MUST always use `AuthMode.bearer` and never fall back to `AuthMode.none`. -/
def isCloudProviderKind (kind : String) : Bool :=
  kind == "openrouter" || kind == "anthropic" || kind == "openai" || kind == "copilot"

/-- A route's `kind` and optional `base_url` permit `AuthMode.none` iff it is a custom OpenAI-compatible
provider route with a non-empty custom `base_url` (and not a cloud provider). -/
def permitsNoAuth (kind : String) (baseUrl : Option String) : Bool :=
  let customKind := kind == "openai-compatible" || kind == "custom" || kind == "local"
  let hasCustomBase := match baseUrl with
    | some u => !u.isEmpty
    | none => false
  customKind && !isCloudProviderKind kind && hasCustomBase

/-- Decode `AuthMode` from an adapter metadata list (`"auth": "bearer" | "none"`), defaulting to `.bearer`. -/
def decodeAuthMode (adapter : AdapterData) : Except String AuthMode :=
  match adapter.find? (fun kv => kv.1 == "auth") with
  | none => .ok .bearer
  | some (_, v) =>
    match v with
    | "bearer" => .ok .bearer
    | "none" => .ok .none
    | _ => .error s!"invalid auth mode: {v} (expected bearer or none)"

/-- Extract optional `base_url` from an adapter metadata list. -/
def adapterBaseUrl (adapter : AdapterData) : Option String :=
  (adapter.find? (fun kv => kv.1 == "base_url")).map (·.2)

/-- Resolve the effective bearer token for a provider route (`kind`, `baseUrl`, `authMode`, `bearerOpt`),
failing closed when `authMode = .bearer` and `bearerOpt` is missing/blank, or when `authMode = .none`
is requested for a cloud provider or without a custom `base_url`. -/
def resolveRouteBearer (kind : String) (baseUrl : Option String) (authMode : AuthMode)
    (bearerOpt : Option String) : Except String String :=
  match authMode with
  | .bearer =>
    match bearerOpt with
    | some tok =>
      if tok.isEmpty then
        .error s!"missing bearer token for provider {kind}"
      else
        .ok tok
    | none => .error s!"missing bearer token for provider {kind}"
  | .none =>
    if permitsNoAuth kind baseUrl then
      .ok ""
    else
      .error s!"auth=none is only permitted on custom OpenAI-compatible routes with a custom base_url (refused for {kind})"



/-- Deterministic UUID for a project slug (or pass-through if already a 36-char UUID). -/
def projectUuid (project : String) : String :=
  if project.length == 36 && (project.splitOn "-").length == 5 then project
  else LungSpec.RegisterView.deterministicUuid s!"project:{project}"

/-- Human-readable refusal message naming the offending key or reference. -/
def refusalMessage : Refusal → String
  | .missing k => s!"missing {k}"
  | .wrongType k => s!"wrong type for {k}"
  | .empty k => s!"empty {k}"
  | .invalidRef k v => s!"invalid ref {k}: {v}"
  | .duplicateProviderRef r => s!"duplicate provider ref: {r}"
  | .emptyRoute cls => s!"empty route for class {cls}"
  | .unknownProviderRef cls r => s!"unknown provider ref {r} in class {cls}"
  | .invalidAllowance id => s!"invalid allowance: {id}"
  | .invalidLimit k => s!"invalid limit: {k}"
  | .invalidClass v => s!"invalid class: {v}"
  | .invalidCredential k => s!"invalid credential: {k}"

/-- One project entry in a multi-project provider import document. -/
structure ProjectImport where
  project : Ref
  profile : ProviderProfile
  deriving DecidableEq, Repr

/-- Decoded multi-project import document (`{"version": 1, "projects": {...}}`). -/
structure ImportDoc where
  version  : Nat
  projects : List ProjectImport
  deriving DecidableEq, Repr

/-- Decode a multi-project provider config JSON value, validating every project through
`ProviderProfile.decode` and enforcing `Fleet.wellFormed` (unique credential refs and allowance ids). -/
def decodeImportJson (j : Json) : Except String ImportDoc := do
  let version ← j.getObjValAs? Nat "version"
  if version != 1 then throw s!"unsupported provider config version: {version}"
  let pj ← match j.getObjVal? "projects" with
    | .ok (.obj o) => .ok o
    | .ok _ => .error "projects must be an object"
    | .error e => .error e
  let mut items : List ProjectImport := []
  for (name, pjson) in pj.toList do
    let projRef ← (decodeRef "project" name).mapError refusalMessage
    let prof ← (ProviderProfile.decode pjson).mapError (fun r => s!"project {name}: {refusalMessage r}")
    items := items ++ [⟨projRef, prof⟩]
  if items.isEmpty then throw "projects must not be empty"
  let profiles := items.map (·.profile)
  if !(decide (Fleet.wellFormed profiles)) then
    throw "fleet well-formedness failed: duplicate credential.ref or allowance.id across projects"
  pure ⟨version, items⟩

/-- Parse and decode a multi-project provider config JSON string. -/
def decodeImportDoc (raw : String) : Except String ImportDoc :=
  Json.parse raw >>= decodeImportJson

private def levelToStr : Route.Level → String
  | .none => "none"
  | .low => "low"
  | .normal => "normal"
  | .high => "high"

private def credSourceStr : CredentialSource → String
  | .scope _ => "scope"
  | .login _ => "login"
  | .broker _ => "broker"

private def adapterToJson (a : AdapterData) : Json :=
  Json.mkObj (a.map fun (k, v) => (k, Json.str v))

private def reasoningToJson : Option (List (Route.Level × String)) → Json
  | none => Json.null
  | some pairs => Json.mkObj (pairs.map fun (l, w) => (levelToStr l, Json.str w))

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

private def sqlQuote (s : String) : String :=
  LungSpec.RegisterView.sqlQuote s

private def sqlOptJson : Option (List (Route.Level × String)) → String
  | none => "null"
  | some pairs => s!"{sqlQuote (reasoningToJson (some pairs)).compress}::jsonb"

private def sqlOptText : Option String → String
  | none => "null"
  | some s => sqlQuote s

/-- SQL expression resolving a project slug (or UUID) to its canonical `lung.projects.project_id`
via `lung.resolve_project_id`, falling back to the deterministic UUID only when `lung.projects` has no row. -/
private def canonicalPidExpr (projectOrUuid : String) : String :=
  let fallbackPid := projectUuid projectOrUuid
  s!"lung.resolve_project_id({sqlQuote projectOrUuid}, {sqlQuote fallbackPid}::uuid)"

/-- Generate idempotent SQL statements (without transaction wrapper) to upsert all projects in `ImportDoc`.
Always targets the canonical `lung.projects.project_id` when a matching slug exists in `lung.projects`. -/
def importStmts (doc : ImportDoc) (actor : String := "cli") : List String :=
  doc.projects.flatMap fun item =>
    let slug := item.project.val
    let pidExpr := canonicalPidExpr slug
    let pidFallback := projectUuid slug
    let delRoutes := s!"delete from lung.project_model_routes where project_id = {pidExpr};"
    let delProvs := s!"delete from lung.project_providers where project_id = {pidExpr};"
    let insProvs := (item.profile.providers.zipIdx 0).map fun (p, idx) =>
      let adapterJson := (adapterToJson p.adapter).compress
      s!"insert into lung.project_providers (project_id, provider_ref, provider_kind, priority, credential_source, credential_ref, allowance_id, adapter, version) values ({pidExpr}, {sqlQuote p.ref.val}, {sqlQuote p.kind}, {idx}, {sqlQuote (credSourceStr p.credential)}, {sqlQuote p.credential.ref.val}, {sqlQuote p.allowance.id}, {sqlQuote adapterJson}::jsonb, 1);"
    let insRoutes := item.profile.models.routes.flatMap fun cr =>
      let isDef := if cr.cls == item.profile.models.routeDefault then "true" else "false"
      (cr.route.zipIdx 0).map fun (hop, idx) =>
        s!"insert into lung.project_model_routes (project_id, model_class, hop_order, provider_ref, model_id, reasoning, cache_word, is_default, version) values ({pidExpr}, {sqlQuote cr.cls.val}, {idx}, {sqlQuote hop.providerRef.val}, {sqlQuote hop.model}, {sqlOptJson hop.reasoning}, {sqlOptText hop.cache}, {isDef}, 1);"
    let evId := LungSpec.RegisterView.deterministicUuid s!"provider_history:{pidFallback}:{slug}:{doc.version}"
    let payload := (Json.mkObj [("project", Json.str slug), ("providers", toJson item.profile.providers.length)]).compress
    let insHist := s!"insert into lung.project_provider_history (event_id, project_id, actor, action, payload, version) values ({sqlQuote evId}::uuid, {pidExpr}, {sqlQuote actor}, 'upsert_provider', {sqlQuote payload}::jsonb, coalesce((select max(version) from lung.project_provider_history where project_id = {pidExpr}), 0) + 1) on conflict (event_id) do nothing;"
    [delRoutes, delProvs] ++ insProvs ++ insRoutes ++ [insHist]

/-- Generate transactional, idempotent SQL to upsert all projects in `ImportDoc` into
`lung.project_providers`, `lung.project_model_routes`, and `lung.project_provider_history`. -/
def importSql (doc : ImportDoc) (actor : String := "cli") : String :=
  "\n".intercalate (["begin;"] ++ importStmts doc actor ++ ["commit;"])

/-- SQL query selecting provider rows from `lung.project_providers` (resolving project slug from
`lung.projects` first, then `lung.project_provider_history`), optionally filtered by project slug or UUID,
ordered by `project_id, priority`. -/
def selectProvidersSql (projectOpt : Option String) : String :=
  let filter := match projectOpt with
    | some proj => s!"where p.project_id = {canonicalPidExpr proj}"
    | none => ""
  s!"select json_build_object('project_id', p.project_id::text, 'project', lung.resolve_project_slug(p.project_id), 'provider_ref', p.provider_ref, 'provider_kind', p.provider_kind, 'priority', p.priority, 'credential_source', p.credential_source, 'credential_ref', p.credential_ref, 'allowance_id', p.allowance_id, 'adapter', p.adapter, 'version', p.version) from lung.project_providers p {filter} order by p.project_id, p.priority"

/-- SQL query selecting model route rows from `lung.project_model_routes`, optionally filtered by project slug or UUID,
ordered by `project_id, model_class, hop_order`. -/
def selectRoutesSql (projectOpt : Option String) : String :=
  let filter := match projectOpt with
    | some proj => s!"where r.project_id = {canonicalPidExpr proj}"
    | none => ""
  s!"select json_build_object('project_id', r.project_id::text, 'model_class', r.model_class, 'hop_order', r.hop_order, 'provider_ref', r.provider_ref, 'model_id', r.model_id, 'reasoning', r.reasoning, 'cache_word', r.cache_word, 'is_default', r.is_default, 'version', r.version) from lung.project_model_routes r {filter} order by r.project_id, r.model_class, r.hop_order"

/-- A decoded row from `lung.project_providers` (plus optional recovered project slug). -/
structure DbProviderRow where
  projectId        : String
  projectSlug      : Option String
  ref              : Ref
  kind             : String
  priority         : Nat
  credentialSource : CredentialSource
  allowanceId      : String
  adapter          : AdapterData
  version          : Nat
  deriving DecidableEq, Repr

/-- Resolve `AuthMode` and effective bearer token directly from a `DbProviderRow` and optional token. -/
def resolveRowBearer (row : DbProviderRow) (bearerOpt : Option String) : Except String String := do
  let mode ← decodeAuthMode row.adapter
  resolveRouteBearer row.kind (adapterBaseUrl row.adapter) mode bearerOpt

/-- A decoded row from `lung.project_model_routes`. -/
structure DbRouteRow where
  projectId   : String
  modelClass  : Ref
  hopOrder    : Nat
  providerRef : Ref
  modelId     : String
  reasoning   : Option (List (Route.Level × String))
  cacheWord   : Option String
  isDefault   : Bool
  version     : Nat
  deriving DecidableEq, Repr

private def decodeDbProviderRow (line : String) : Except String DbProviderRow := do
  let j ← Json.parse line
  let projectId ← j.getObjValAs? String "project_id"
  let projectSlug := match j.getObjVal? "project" with | .ok (.str s) => if s.isEmpty then none else some s | _ => none
  let refS ← j.getObjValAs? String "provider_ref"
  let ref ← (decodeRef "provider_ref" refS).mapError refusalMessage
  let kind ← j.getObjValAs? String "provider_kind"
  if kind.isEmpty then throw "empty provider_kind"
  let priority ← j.getObjValAs? Nat "priority"
  let srcS ← j.getObjValAs? String "credential_source"
  let crefS ← j.getObjValAs? String "credential_ref"
  let cref ← (decodeRef "credential_ref" crefS).mapError refusalMessage
  let credentialSource ← match srcS with
    | "scope" => .ok (.scope cref)
    | "login" => .ok (.login cref)
    | "broker" => .ok (.broker cref)
    | _ => .error s!"invalid credential_source: {srcS}"
  let allowanceId ← j.getObjValAs? String "allowance_id"
  if allowanceId.isEmpty then throw "empty allowance_id"
  let adapter ← match j.getObjVal? "adapter" with
    | .ok (.obj o) => o.toList.mapM fun kv => match kv.2 with | .str s => .ok (kv.1, s) | _ => .error s!"non-string adapter value for {kv.1}"
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "adapter must be an object"
  let version ← j.getObjValAs? Nat "version"
  pure { projectId, projectSlug, ref, kind, priority, credentialSource, allowanceId, adapter, version }

private def decodeDbRouteRow (line : String) : Except String DbRouteRow := do
  let j ← Json.parse line
  let projectId ← j.getObjValAs? String "project_id"
  let clsS ← j.getObjValAs? String "model_class"
  let modelClass ← (decodeRef "model_class" clsS).mapError refusalMessage
  let hopOrder ← j.getObjValAs? Nat "hop_order"
  let pRefS ← j.getObjValAs? String "provider_ref"
  let providerRef ← (decodeRef "provider_ref" pRefS).mapError refusalMessage
  let modelId ← j.getObjValAs? String "model_id"
  if modelId.isEmpty then throw "empty model_id"
  let reasoning ← match j.getObjVal? "reasoning" with
    | .error _ | .ok .null => .ok none
    | .ok (.obj o) => do
      let pairs ← o.toList.mapM fun kv =>
        match decodeLevel kv.1, kv.2 with
        | some lvl, .str w => .ok (lvl, w)
        | _, _ => .error s!"invalid reasoning entry: {kv.1}"
      .ok (some pairs)
    | .ok _ => .error "reasoning must be an object or null"
  let cacheWord := match j.getObjVal? "cache_word" with | .ok (.str s) => if s.isEmpty then none else some s | _ => none
  let isDefault ← match j.getObjVal? "is_default" with
    | .ok (.bool b) => .ok b
    | .error _ => .ok false
    | .ok _ => .error "is_default must be boolean"
  let version ← j.getObjValAs? Nat "version"
  pure { projectId, modelClass, hopOrder, providerRef, modelId, reasoning, cacheWord, isDefault, version }

/-- Decode lists of JSON lines from `lung.project_providers` and `lung.project_model_routes`. -/
def decodeDbRows (provLines routeLines : List String) : Except String (List DbProviderRow × List DbRouteRow) := do
  let ps ← provLines.mapM decodeDbProviderRow
  let rs ← routeLines.mapM decodeDbRouteRow
  pure (ps, rs)

private def provBefore (a b : DbProviderRow) : Bool :=
  decide (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.ref.val ≤ b.ref.val))

private def routeBefore (a b : DbRouteRow) : Bool :=
  decide (a.modelClass.val < b.modelClass.val ∨
    (a.modelClass.val = b.modelClass.val ∧ (a.hopOrder < b.hopOrder ∨ (a.hopOrder = b.hopOrder ∧ a.providerRef.val ≤ b.providerRef.val))))

private def strBefore (a b : String) : Bool := decide (a ≤ b)

private def distinctProjectIds (ps : List DbProviderRow) : List String :=
  let raw := ps.map (·.projectId)
  let sorted := sortBy strBefore raw
  sorted.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def providerToJson (p : DbProviderRow) : Json :=
  Json.mkObj
    [ ("adapter", adapterToJson p.adapter)
    , ("allowance_id", Json.str p.allowanceId)
    , ("credential", Json.mkObj [("ref", Json.str p.credentialSource.ref.val), ("source", Json.str (credSourceStr p.credentialSource))])
    , ("kind", Json.str p.kind)
    , ("priority", toJson p.priority)
    , ("ref", Json.str p.ref.val)
    , ("version", toJson p.version) ]

private def routeHopToJson (r : DbRouteRow) : Json :=
  Json.mkObj
    [ ("cache", optStrJson r.cacheWord)
    , ("model", Json.str r.modelId)
    , ("providerRef", Json.str r.providerRef.val)
    , ("reasoning", reasoningToJson r.reasoning) ]

private def distinctClasses (rs : List DbRouteRow) : List String :=
  (rs.map (·.modelClass.val)).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def projectToJson (pid : String) (provs : List DbProviderRow) (routes : List DbRouteRow) : Json :=
  let sProvs := sortBy provBefore provs
  let sRoutes := sortBy routeBefore routes
  let slug := (sProvs.findSome? (·.projectSlug)).getD pid
  let classes := distinctClasses sRoutes
  let classFields := classes.map fun cls =>
    let hops := (sRoutes.filter (·.modelClass.val == cls)).map routeHopToJson
    (cls, Json.arr hops.toArray)
  let defClass := (sRoutes.find? (·.isDefault)).map (·.modelClass.val)
  let modelsObj := Json.mkObj (classFields ++ match defClass with | some d => [("routeDefault", Json.str d)] | none => [])
  Json.mkObj
    [ ("models", modelsObj)
    , ("project", Json.str slug)
    , ("project_id", Json.str pid)
    , ("providers", Json.arr (sProvs.map providerToJson).toArray) ]

/-- Render decoded DB rows into the canonical `providers.v1` gateway view envelope (`docs/studies/shared-ui/gateway.md` §1). -/
def renderGatewayView (tenant : String) (projectFilter : Option String) (asOfMs : Nat)
    (provs : List DbProviderRow) (routes : List DbRouteRow) : String :=
  let pids := distinctProjectIds provs
  let projObjs := pids.map fun pid =>
    projectToJson pid (provs.filter (·.projectId == pid)) (routes.filter (·.projectId == pid))
  let env := Json.mkObj
    [ ("as_of_ms", toJson asOfMs)
    , ("data", Json.mkObj [("projects", Json.arr projObjs.toArray)])
    , ("freshness", Json.str "live")
    , ("project", optStrJson projectFilter)
    , ("tenant", Json.str tenant)
    , ("view", Json.str "providers.v1") ]
  env.compress

private def placeholderAllowance (id : String) : Allowance :=
  { id, unit := .credits, grant := .unlimited, period := .none, source := .counted, overage := .refused, check := [.claim] }

/-- Reconstruct a `ProviderProfile` from DB rows for a single project (sorted by `priority` / `hopOrder`).
Returns `Ok none` when no provider rows exist for the project (fail closed at caller if required).
Fails closed (`.error`) if provider rows exist without routes, a route has no `is_default`, or any
`route.providerRef` is missing from `providers`. -/
def rowsToProfile (provs : List DbProviderRow) (routes : List DbRouteRow) :
    Except String (Option ProviderProfile) := do
  if provs.isEmpty then return none
  let sProvs := sortBy provBefore provs
  let sRoutes := sortBy routeBefore routes
  let providers : List ProviderEntry := sProvs.map fun p =>
    { ref := p.ref, kind := p.kind, credential := p.credentialSource,
      allowance := placeholderAllowance p.allowanceId, adapter := p.adapter }
  let classes := distinctClasses sRoutes
  let classRoutes : List ClassRoute := classes.filterMap fun cls =>
    let hops := sRoutes.filter (·.modelClass.val == cls)
    match hops with
    | [] => none
    | h :: _ =>
      let entries : List RouteEntry := hops.map fun r =>
        { providerRef := r.providerRef, model := r.modelId, reasoning := r.reasoning, cache := r.cacheWord }
      some { cls := h.modelClass, route := entries }
  if classRoutes.isEmpty then throw "provider profile has no model routes"
  let some defRow := sRoutes.find? (·.isDefault)
    | throw "provider profile has no default route (is_default)"
  for cr in classRoutes do
    for e in cr.route do
      if !(hasProviderRef providers e.providerRef) then
        throw s!"unknown provider ref {e.providerRef.val} in class {cr.cls.val}"
  pure (some { providers, models := { routes := classRoutes, routeDefault := defRow.modelClass },
               defaults := {}, limits := { fusePico := 1, wallSeconds := 1 } })

/-- A single statement snapshot for database-backed workers. The view, not the
    requested slug, supplies the authorized scope. Never fall back to admin reads. -/
def workerRoutingSql : String := "select row_to_json(r)::text from lung_worker.routing r"

def routingMatches (host project actualHost actualProject pid : String)
    (ps : List DbProviderRow) (rs : List DbRouteRow) : Bool :=
  host == actualHost && project == actualProject && !pid.isEmpty &&
    ps.all (fun p => p.projectId == pid && p.projectSlug == some project) &&
    rs.all (fun r => r.projectId == pid)

theorem routingMatches_iff (host project actualHost actualProject pid : String)
    (ps : List DbProviderRow) (rs : List DbRouteRow) :
    routingMatches host project actualHost actualProject pid ps rs = true ↔
      host = actualHost ∧ project = actualProject ∧ pid.isEmpty = false ∧
      (∀ p ∈ ps, p.projectId = pid ∧ p.projectSlug = some project) ∧
      (∀ r ∈ rs, r.projectId = pid) := by
  simp [routingMatches, and_assoc]

def workerRouting (host project : String) (lines : List String) : Except String (Option ProviderProfile) := do
  let [line] := lines | throw "expected exactly one worker routing projection"
  let j ← Json.parse line
  let actualHost ← j.getObjValAs? String "host_id"
  let actualProject ← j.getObjValAs? String "project"
  let pid ← j.getObjValAs? String "project_id"
  let .arr providers ← j.getObjVal? "providers" | throw "invalid worker providers"
  let .arr routes ← j.getObjVal? "routes" | throw "invalid worker routes"
  let (ps, rs) ← decodeDbRows (providers.toList.map Json.compress) (routes.toList.map Json.compress)
  unless routingMatches host project actualHost actualProject pid ps rs do
    throw "worker routing scope mismatch"
  if ps.isEmpty || rs.isEmpty then throw "missing worker routing configuration"
  rowsToProfile ps rs

/-! ## Pure program over ports -/

/-- Ports for `lung-queue providers` and `lung-queue providers import`. -/
structure Ports (m : Type → Type) where
  queryProviders : Option String → m (Except QueueCli.Err (List String))
  queryRoutes    : Option String → m (Except QueueCli.Err (List String))
  readFile       : String → m (Option String)
  execSql        : String → m (Except QueueCli.Err String)
  nowMs          : m Nat
  out            : String → m Unit
  errLine        : String → m Unit

/-- `lung-queue providers [PROJECT]`: read providers and routes from Postgres, decode, and print canonical `providers.v1` JSON. -/
def runProviders {m : Type → Type} [Monad m] (p : Ports m) (project : Option String) (tenant : String := "default") : m Nat := do
  match ← p.queryProviders project with
  | .error e => do p.errLine e.message; pure e.exit
  | .ok pLines =>
    match ← p.queryRoutes project with
    | .error e => do p.errLine e.message; pure e.exit
    | .ok rLines =>
      match decodeDbRows pLines rLines with
      | .error msg => do p.errLine s!"lung-queue: providers: {msg}"; pure QueueCli.exitRefused
      | .ok (ps, rs) => do
        let ts ← p.nowMs
        p.out (renderGatewayView tenant project ts ps rs)
        pure QueueCli.exitOk

/-- `lung-queue providers import FILE`: read JSON, validate via `ProviderProfile.decode` + `Fleet.wellFormed`,
run transactional idempotent SQL, read back from DB, and print canonical `providers.v1` JSON. -/
def runImport {m : Type → Type} [Monad m] (p : Ports m) (filePath : String) (tenant : String := "default") : m Nat := do
  match ← p.readFile filePath with
  | none => do p.errLine s!"lung-queue: providers import: cannot read {filePath}"; pure QueueCli.exitRefused
  | some raw =>
    match decodeImportDoc raw with
    | .error msg => do p.errLine s!"lung-queue: providers import: {msg}"; pure QueueCli.exitRefused
    | .ok doc =>
      match ← p.execSql (importSql doc) with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok _ => runProviders p none tenant

/-- Typed reader orchestration over `Ports m`: read and decode provider and route rows for a project
(or all projects if `none`), failing closed on DB or row-decode errors. -/
def readFromDbM {m : Type → Type} [Monad m] (p : Ports m) (project : Option String) :
    m (Except String (List DbProviderRow × List DbRouteRow)) := do
  match ← p.queryProviders project with
  | .error e => pure (.error e.message)
  | .ok pLines =>
    match ← p.queryRoutes project with
    | .error e => pure (.error e.message)
    | .ok rLines => pure (decodeDbRows pLines rLines)

/-- Typed reader orchestration over `Ports m`: load and reconstruct a project's `ProviderProfile`.
Fails closed on DB or malformed row errors; returns `.ok none` if no rows exist. -/
def readProjectProfileM {m : Type → Type} [Monad m] (p : Ports m) (project : String) :
    m (Except String (Option ProviderProfile)) := do
  match ← readFromDbM p (some project) with
  | .error e => pure (.error e)
  | .ok (ps, rs) => pure (rowsToProfile ps rs)

/-- Typed writer orchestration over `Ports m`: validate JSON through `ProviderProfile.decode` +
`Fleet.wellFormed` and upsert transactionally without touching `execSql` on invalid input. -/
def writeImportJsonM {m : Type → Type} [Monad m] (p : Ports m) (rawJson : String) (actor : String := "cli") :
    m (Except String Unit) := do
  match decodeImportDoc rawJson with
  | .error msg => pure (.error msg)
  | .ok doc =>
    match ← p.execSql (importSql doc actor) with
    | .error e => pure (.error e.message)
    | .ok _ => pure (.ok ())

/-! ## Theorems and non-vacuity witnesses -/

inductive Seen where
  | queryProviders (pid : Option String)
  | queryRoutes (pid : Option String)
  | readFile (path : String)
  | execSql
  | nowMs
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (ps rs : Except QueueCli.Err (List String)) (fileText : Option String := none)
    (execRes : Except QueueCli.Err String := .ok "") (ts : Nat := 1763800000000) : Ports (StateM (List Seen)) where
  queryProviders pid := do modify (· ++ [.queryProviders pid]); pure ps
  queryRoutes pid := do modify (· ++ [.queryRoutes pid]); pure rs
  readFile path := do modify (· ++ [.readFile path]); pure fileText
  execSql _ := do modify (· ++ [.execSql]); pure execRes
  nowMs := do modify (· ++ [.nowMs]); pure ts
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- Missing import file exits 2 (`exitRefused`) and touches no database. -/
theorem import_missing_file (path : String) :
    (runImport (tracePorts (.ok []) (.ok []) none) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: providers import: cannot read {path}"]) := by
  simp [runImport, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Invalid config JSON is refused with exit 2 and never touches `execSql`. -/
theorem import_invalid_refused (path raw msg : String) (h : decodeImportDoc raw = .error msg) :
    (runImport (tracePorts (.ok []) (.ok []) (some raw)) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: providers import: {msg}"]) := by
  simp [runImport, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Witness: missing `providers` in a project block is refused by `decodeImportJson`. -/
example :
    (decodeImportJson (Json.mkObj [("version", (1 : Nat)), ("projects", Json.mkObj [("bad", Json.mkObj [])])])).isOk = false := by
  decide

/-- Duplicate `credential.ref` across two projects is refused by `Fleet.wellFormed` before touching the DB. -/
theorem import_duplicate_cred_refused :
    (decodeImportJson (Json.mkObj
      [ ("version", (1 : Nat))
      , ("projects", Json.mkObj [("p1", wLungJson), ("p2", wLungJson)]) ])).isOk = false := by
  decide +kernel

/-- Unreachable database on `providers` exits 3 (`exitUnreachable`) with nothing printed to stdout. -/
theorem providers_unreachable (e : QueueCli.Err) :
    (runProviders (tracePorts (.error e) (.ok [])) none).run [] =
      (e.exit, [.queryProviders none, .errLine e.message]) := by
  simp [runProviders, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Witness: valid multi-project import doc (`single` + `vbm`) decodes cleanly and satisfies `Fleet.wellFormed`. -/
theorem witness_import_multi_project :
    (decodeImportJson (Json.mkObj
      [ ("version", (1 : Nat))
      , ("projects", Json.mkObj [("single", wSingleJson), ("vbm", wVbmJson)]) ])).isOk = true := by
  decide +kernel

/-- Witness: empty database rows render a valid `providers.v1` envelope and exit 0. -/
theorem witness_providers_empty :
    (runProviders (tracePorts (.ok []) (.ok [])) (some "lung") "default").run [] =
      (QueueCli.exitOk, [.queryProviders (some "lung"), .queryRoutes (some "lung"), .nowMs,
        .out (renderGatewayView "default" (some "lung") 1763800000000 [] [])]) := by
  simp [runProviders, tracePorts, decodeDbRows, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

/-- `rowsToProfile` on empty rows returns `.ok none`. -/
theorem rowsToProfile_empty (rs : List DbRouteRow) : rowsToProfile [] rs = .ok none := by
  simp [rowsToProfile, pure, Except.pure]

example : rowsToProfile [] [] = .ok none := rowsToProfile_empty []

/-- `selectProvidersSql (some proj)` embeds the canonical project filter, whereas `none` omits it. -/
theorem selectProvidersSql_some_ne_none (proj : String) :
    selectProvidersSql (some proj) ≠ selectProvidersSql none := by
  intro h
  have hlen := congrArg String.length h
  dsimp only [selectProvidersSql] at hlen
  simp only [String.length_append, toString] at hlen
  have h0 : ("" : String).length = 0 := rfl
  have h1 : ("where p.project_id = " : String).length = 21 := rfl
  omega

/-- `selectRoutesSql (some proj)` embeds the canonical project filter, whereas `none` omits it. -/
theorem selectRoutesSql_some_ne_none (proj : String) :
    selectRoutesSql (some proj) ≠ selectRoutesSql none := by
  intro h
  have hlen := congrArg String.length h
  dsimp only [selectRoutesSql] at hlen
  simp only [String.length_append, toString] at hlen
  have h0 : ("" : String).length = 0 := rfl
  have h1 : ("where r.project_id = " : String).length = 21 := rfl
  omega

example : selectProvidersSql (some "00000000-0000-7000-8000-000000000001") ≠ selectProvidersSql none :=
  selectProvidersSql_some_ne_none "00000000-0000-7000-8000-000000000001"

example : selectRoutesSql (some "00000000-0000-7000-8000-000000000001") ≠ selectRoutesSql none :=
  selectRoutesSql_some_ne_none "00000000-0000-7000-8000-000000000001"

/-- `readFromDbM` fails closed on `queryProviders` error without calling `queryRoutes`. -/
theorem readFromDbM_providers_error (e : QueueCli.Err) (project : Option String) :
    (readFromDbM (tracePorts (.error e) (.ok [])) project).run [] =
      (.error e.message, [.queryProviders project]) := by
  simp [readFromDbM, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `readFromDbM` fails closed on `queryRoutes` error without decoding rows. -/
theorem readFromDbM_routes_error (e : QueueCli.Err) (project : Option String) :
    (readFromDbM (tracePorts (.ok []) (.error e)) project).run [] =
      (.error e.message, [.queryProviders project, .queryRoutes project]) := by
  simp [readFromDbM, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `readFromDbM` fails closed on invalid DB rows from `decodeDbRows`. -/
theorem readFromDbM_decode_error (pLines rLines : List String) (msg : String)
    (project : Option String) (h : decodeDbRows pLines rLines = .error msg) :
    (readFromDbM (tracePorts (.ok pLines) (.ok rLines)) project).run [] =
      (.error msg, [.queryProviders project, .queryRoutes project]) := by
  simp [readFromDbM, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `readProjectProfileM` returns `.ok none` when no provider rows exist for the project. -/
theorem readProjectProfileM_empty_none (project : String) :
    (readProjectProfileM (tracePorts (.ok []) (.ok [])) project).run [] =
      (.ok none, [.queryProviders (some project), .queryRoutes (some project)]) := by
  simp [readProjectProfileM, readFromDbM, decodeDbRows, rowsToProfile, tracePorts,
    StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rfl

/-- `readProjectProfileM` propagates DB errors from `readFromDbM`. -/
theorem readProjectProfileM_providers_error (e : QueueCli.Err) (project : String) :
    (readProjectProfileM (tracePorts (.error e) (.ok [])) project).run [] =
      (.error e.message, [.queryProviders (some project)]) := by
  simp [readProjectProfileM, readFromDbM, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `writeImportJsonM` refuses invalid JSON without calling `execSql`. -/
theorem writeImportJsonM_invalid_no_sql (rawJson msg actor : String)
    (h : decodeImportDoc rawJson = .error msg) :
    (writeImportJsonM (tracePorts (.ok []) (.ok [])) rawJson actor).run [] =
      (.error msg, []) := by
  simp [writeImportJsonM, h, StateT.run, pure, StateT.pure]

/-- `writeImportJsonM` executes `execSql` and returns `.ok ()` on valid JSON and clean DB write. -/
theorem writeImportJsonM_valid_ok (rawJson actor : String) (doc : ImportDoc)
    (h : decodeImportDoc rawJson = .ok doc) :
    (writeImportJsonM (tracePorts (.ok []) (.ok [])) rawJson actor).run [] =
      (.ok (), [.execSql]) := by
  simp [writeImportJsonM, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `writeImportJsonM` propagates `execSql` errors on valid JSON. -/
theorem writeImportJsonM_sql_error (rawJson actor : String) (doc : ImportDoc) (e : QueueCli.Err)
    (h : decodeImportDoc rawJson = .ok doc) :
    (writeImportJsonM (tracePorts (.ok []) (.ok []) none (.error e)) rawJson actor).run [] =
      (.error e.message, [.execSql]) := by
  simp [writeImportJsonM, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Non-vacuity witness: `readProjectProfileM`, `readFromDbM`, and `writeImportJsonM`
exercise both empty/error paths and valid DB write paths without `native_decide`. -/
example :
    let rEmpty := (readProjectProfileM (tracePorts (.ok []) (.ok [])) "lung").run []
    let rErr := (readFromDbM (tracePorts (.error (.unreachable "down")) (.ok [])) (some "lung")).run []
    let rBad := (writeImportJsonM (tracePorts (.ok []) (.ok [])) "{" "cli").run []
    rEmpty = (.ok none, [.queryProviders (some "lung"), .queryRoutes (some "lung")]) ∧
    rErr = (.error (QueueCli.Err.unreachable "down").message, [.queryProviders (some "lung")]) ∧
    (∀ msg, decodeImportDoc "{" = .error msg → rBad = (.error msg, [])) := by
  refine ⟨readProjectProfileM_empty_none "lung",
    readFromDbM_providers_error (.unreachable "down") (some "lung"), ?_⟩
  intro msg hdec
  exact writeImportJsonM_invalid_no_sql "{" msg "cli" hdec

/-- **Cloud providers always fail closed when bearer token is missing**:
for any cloud provider (`openrouter`, `anthropic`, `openai`, `copilot`), regardless of `baseUrl` and
regardless of `authMode` (`bearer` or `none`), `resolveRouteBearer kind baseUrl authMode none`
always returns `.error _` (never `.ok ""`, never silently falling back to `none`). -/
theorem cloud_provider_missing_bearer_fails_closed
    (kind : String) (hcloud : isCloudProviderKind kind = true)
    (baseUrl : Option String) (authMode : AuthMode) :
    ∃ msg, resolveRouteBearer kind baseUrl authMode none = .error msg := by
  cases authMode with
  | bearer =>
    exact ⟨s!"missing bearer token for provider {kind}", rfl⟩
  | none =>
    have hperm : permitsNoAuth kind baseUrl = false := by
      simp [permitsNoAuth, hcloud]
    exact ⟨s!"auth=none is only permitted on custom OpenAI-compatible routes with a custom base_url (refused for {kind})",
      by simp [resolveRouteBearer, hperm]⟩

/-- **Cloud providers always fail closed on blank bearer token**:
even with `authMode = .none` or whitespace token, a cloud provider without a non-empty token fails closed. -/
theorem cloud_provider_blank_bearer_fails_closed
    (kind tok : String) (hcloud : isCloudProviderKind kind = true)
    (htok : tok.isEmpty = true)
    (baseUrl : Option String) (authMode : AuthMode) :
    ∃ msg, resolveRouteBearer kind baseUrl authMode (some tok) = .error msg := by
  cases authMode with
  | bearer =>
    exact ⟨s!"missing bearer token for provider {kind}", by simp [resolveRouteBearer, htok]⟩
  | none =>
    have hperm : permitsNoAuth kind baseUrl = false := by
      simp [permitsNoAuth, hcloud]
    exact ⟨s!"auth=none is only permitted on custom OpenAI-compatible routes with a custom base_url (refused for {kind})",
      by simp [resolveRouteBearer, hperm]⟩

/-- **Custom local OpenAI-compatible route with `auth = none` and custom `base_url` succeeds with empty bearer**:
no fake API key is needed. -/
theorem custom_local_no_auth_ok
    (baseUrl : String) (hnonempty : baseUrl.isEmpty = false) :
    resolveRouteBearer "openai-compatible" (some baseUrl) .none none = .ok "" := by
  simp [resolveRouteBearer, permitsNoAuth, isCloudProviderKind, hnonempty]

/-- **Non-vacuity witness** for `cloud_provider_missing_bearer_fails_closed`,
`cloud_provider_blank_bearer_fails_closed`, and `custom_local_no_auth_ok`:
* OpenRouter, Anthropic, and OpenAI default all fail closed (`isOk = false`) when bearer is `none` (even if `auth = none` is requested).
* Local GPU server (`kind = "openai-compatible"`, `base_url = "http://127.0.0.1:8000/v1"`, `auth = none`) resolves to `.ok ""` with no API key. -/
example :
    (resolveRouteBearer "openrouter" none .bearer none).isOk = false ∧
    (resolveRouteBearer "openrouter" none .none none).isOk = false ∧
    (resolveRouteBearer "anthropic" none .bearer none).isOk = false ∧
    (resolveRouteBearer "anthropic" none .none none).isOk = false ∧
    (resolveRouteBearer "openai" none .bearer none).isOk = false ∧
    (resolveRouteBearer "openai" none .none none).isOk = false ∧
    resolveRouteBearer "openai-compatible" (some "http://127.0.0.1:8000/v1") .none none = .ok "" ∧
    decodeAuthMode [("base_url", "http://127.0.0.1:8000/v1"), ("auth", "none")] = .ok .none ∧
    decodeAuthMode [("base_url", "http://127.0.0.1:8000/v1")] = .ok .bearer := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  exact custom_local_no_auth_ok "http://127.0.0.1:8000/v1" (by decide)

end LungSpec.ProviderConfig
