import LeanJson.Compat
import LungSpec.Tenant

/-! # `Lung.TenantPort`: thin tenant isolation adapter over `LungSpec.Tenant` (I-15 S1, **unwired**)

Thin I/O boundary over `LungSpec.Tenant` enforcing fail-closed cross-tenant isolation, memory/scope
attachment checks, and event tenant stamping:
* **Policy & subject decode (`parsePolicy`, `loadPolicyWith`, `decodeSubject`, `subjectFromEnvWith`)**:
  parses directional trust edges (`read`, `send`) and tenant subjects from JSON or environment
  variables, failing closed on malformed payloads, unknown kinds/rights, or empty tenant names.
* **Spec-enforced authorization (`authorize`, `checkAttach`)**: delegates directly to
  `LungSpec.Tenant.allowed` and `LungSpec.Tenant.attachOk`—no cross-tenant `write`, no transitive
  trust, no reverse-direction trust, and untenanted subjects refused all resource rights and any
  tenanted scope.
* **Event stamping (`stampEvent`, `stampEventJson`)**: stamps every emitted event with
  `LungSpec.Tenant.eventTenant`, overriding any caller-supplied `"tenant"` field.
* **`selfTest`**: offline conformance suite (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: no machine, network address, project, forge, or person is named. -/

namespace Lung.TenantPort

open LeanJson.Compat
open LungSpec.Tenant

/-- Typed boundary error for tenant policy loading, subject decoding, and isolation checks. -/
inductive Error where
  | io (msg : String)
  | jsonParse (msg : String)
  | missing (field : String)
  | wrongType (field : String)
  | emptyTenant (field : String)
  | unknownKind (value : String)
  | unknownRight (value : String)
  | unknownSubjectKind (value : String)
  | accessDenied (subject : Subject) (owner : Tenant) (right : Right)
  | foreignScope (subject : Subject) (scopeTenants : List Tenant)
  deriving DecidableEq, Repr

private def subjectLabel : Subject → String
  | .tenanted t => s!"tenanted({t})"
  | .untenanted => "untenanted"

private def rightLabel : Right → String
  | .read => "read"
  | .write => "write"
  | .send => "send"

/-- Human-readable message for `Lung.TenantPort.Error`. -/
def Error.message : Error → String
  | .io msg => s!"io error: {msg}"
  | .jsonParse msg => s!"json parse error: {msg}"
  | .missing field => s!"missing required field: {field}"
  | .wrongType field => s!"wrong type for field: {field}"
  | .emptyTenant field => s!"empty tenant name in field: {field}"
  | .unknownKind v => s!"unknown trust edge kind: {v}"
  | .unknownRight v => s!"unknown right: {v}"
  | .unknownSubjectKind v => s!"unknown subject kind: {v}"
  | .accessDenied s owner r =>
    s!"tenant access denied: subject {subjectLabel s} cannot {rightLabel r} resource of tenant {owner}"
  | .foreignScope s scopes =>
    s!"tenant scope attachment denied: subject {subjectLabel s} cannot attach to scopes {repr scopes}"

/-- Injectable file-reader seam (`path -> IO (Except Error String)`). -/
abbrev FileReader := System.FilePath → IO (Except Error String)

/-- Default file reader backed by `IO.FS.readFile`. -/
def ioFileReader : FileReader := fun path => do
  try
    let txt ← IO.FS.readFile path
    pure (.ok txt)
  catch e =>
    pure (.error (.io (toString e)))

/-- Injectable environment-variable reader seam (`name -> IO (Option String)`). -/
abbrev EnvReader := String → IO (Option String)

/-- Default environment reader backed by `IO.getEnv`. -/
def ioEnvReader : EnvReader := fun k => IO.getEnv k

private def requireNonEmptyTenant (field raw : String) : Except Error Tenant :=
  let t := raw.trimAscii.toString
  if t.isEmpty then .error (.emptyTenant field) else .ok t

private def reqString (j : Json) (field : String) : Except Error String :=
  match j.getObjVal? field with
  | .error _ => .error (.missing field)
  | .ok v =>
    match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error (.wrongType field)

/-- Decode a `LungSpec.Tenant.Kind` from its wire string (`"read"` or `"send"`). -/
def decodeKind : String → Except Error Kind
  | "read" => .ok .read
  | "send" => .ok .send
  | other => .error (.unknownKind other)

/-- Decode a `LungSpec.Tenant.Right` from its wire string (`"read"`, `"write"`, or `"send"`). -/
def decodeRight : String → Except Error Right
  | "read" => .ok .read
  | "write" => .ok .write
  | "send" => .ok .send
  | other => .error (.unknownRight other)

/-- Decode a directional `LungSpec.Tenant.Edge` from JSON (`{"from", "to", "kind"}`). -/
def decodeEdge (j : Json) : Except Error Edge := do
  let fromRaw ← reqString j "from"
  let fromT ← requireNonEmptyTenant "edge.from" fromRaw
  let toRaw ← reqString j "to"
  let toT ← requireNonEmptyTenant "edge.to" toRaw
  let kindStr ← reqString j "kind"
  let kind ← decodeKind kindStr
  pure { «from» := fromT, to := toT, kind }

/-- Decode a `LungSpec.Tenant.Policy` from JSON (`{"edges": [...]}`). -/
def decodePolicy (j : Json) : Except Error Policy := do
  let edgesVal ← match j.getObjVal? "edges" with
    | .ok v => .ok v
    | .error _ => .error (.missing "edges")
  let arr ← match edgesVal.getArr? with
    | .ok a => .ok a
    | .error _ => .error (.wrongType "edges")
  let edges ← arr.toList.mapM decodeEdge
  pure { edges }

/-- Parse and decode a `LungSpec.Tenant.Policy` from raw JSON text, failing closed on any fault. -/
def parsePolicy (raw : String) : Except Error Policy := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  decodePolicy j

/-- Load and decode a `LungSpec.Tenant.Policy` from `path` using `reader`. -/
def loadPolicyWith (reader : FileReader) (path : System.FilePath) : IO (Except Error Policy) := do
  match ← reader path with
  | .error e => pure (.error e)
  | .ok raw => pure (parsePolicy raw)

/-- Load and decode a `LungSpec.Tenant.Policy` from `path` on disk. -/
def loadPolicy (path : System.FilePath) : IO (Except Error Policy) :=
  loadPolicyWith ioFileReader path

/-- Decode a `LungSpec.Tenant.Subject` from JSON:
`{"kind": "untenanted"}` or `{"kind": "tenanted", "tenant": "<non-empty>"}`. -/
def decodeSubject (j : Json) : Except Error Subject := do
  let kind ← reqString j "kind"
  match kind with
  | "untenanted" => .ok .untenanted
  | "tenanted" =>
    let raw ← reqString j "tenant"
    let t ← requireNonEmptyTenant "subject.tenant" raw
    .ok (.tenanted t)
  | other => .error (.unknownSubjectKind other)

/-- Resolve a `LungSpec.Tenant.Subject` from `varName` via `getEnv`.
Unset maps to `.untenanted` (fail-closed); an explicitly empty string is refused. -/
def subjectFromEnvWith (getEnv : EnvReader) (varName : String := "LUNG_TENANT") :
    IO (Except Error Subject) := do
  match ← getEnv varName with
  | none => pure (.ok .untenanted)
  | some raw =>
    match requireNonEmptyTenant varName raw with
    | .ok t => pure (.ok (.tenanted t))
    | .error e => pure (.error e)

/-- Resolve a `LungSpec.Tenant.Subject` from the process environment. -/
def subjectFromEnv (varName : String := "LUNG_TENANT") : IO (Except Error Subject) :=
  subjectFromEnvWith ioEnvReader varName

/-- Enforce `LungSpec.Tenant.allowed` fail-closed. -/
def authorize (p : Policy) (s : Subject) (owner : Tenant) (r : Right) : Except Error Unit :=
  if LungSpec.Tenant.allowed p s owner r then .ok ()
  else .error (.accessDenied s owner r)

/-- Enforce `LungSpec.Tenant.attachOk` fail-closed. -/
def checkAttach (s : Subject) (scopeTenants : List Tenant) : Except Error Unit :=
  if LungSpec.Tenant.attachOk s scopeTenants then .ok ()
  else .error (.foreignScope s scopeTenants)

/-- Stamp an event's tenant via `LungSpec.Tenant.eventTenant`. -/
def stampEvent (s : Subject) : Option Tenant :=
  LungSpec.Tenant.eventTenant s

/-- Build an event JSON object with `"tenant"` stamped from `LungSpec.Tenant.eventTenant s`,
overriding any caller-supplied `"tenant"` field. -/
def stampEventJson (s : Subject) (fields : List (String × Json)) : Json :=
  let tenantVal : Json := match stampEvent s with
    | some t => Json.str t
    | none => Json.null
  let cleaned := fields.filter (fun kv => kv.1 != "tenant")
  Json.mkObj (("tenant", tenantVal) :: cleaned)

/-- Bound tenant guard pairing a validated `Policy` with an instance `Subject`. -/
structure Guard where
  policy : Policy
  subject : Subject
  deriving DecidableEq, Repr

/-- Check whether the guarded subject may exercise `r` on `owner`'s resource. -/
def Guard.authorize (g : Guard) (owner : Tenant) (r : Right) : Except Error Unit :=
  Lung.TenantPort.authorize g.policy g.subject owner r

/-- Check whether the guarded subject may attach to scopes of `scopeTenants`. -/
def Guard.checkAttach (g : Guard) (scopeTenants : List Tenant) : Except Error Unit :=
  Lung.TenantPort.checkAttach g.subject scopeTenants

/-- The tenant stamped on every event emitted under this guard. -/
def Guard.eventTenant (g : Guard) : Option Tenant :=
  stampEvent g.subject

/-- Stamp an event JSON object under this guard. -/
def Guard.stampEventJson (g : Guard) (fields : List (String × Json)) : Json :=
  Lung.TenantPort.stampEventJson g.subject fields

/-- Offline conformance suite for `Lung.TenantPort`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[tenant-port] {m}"
    badR.modify (· + 1)

  -- 1. Policy loading & fail-closed validation
  let policyJson := (Json.mkObj [
    ("edges", Json.arr #[
      Json.mkObj [("from", Json.str "acme"), ("to", Json.str "beta"), ("kind", Json.str "read")],
      Json.mkObj [("from", Json.str "beta"), ("to", Json.str "gamma"), ("kind", Json.str "read")],
      Json.mkObj [("from", Json.str "acme"), ("to", Json.str "gamma"), ("kind", Json.str "send")]
    ])
  ]).compress
  let mockReader : FileReader := fun path =>
    if path.toString == "policy.json" then pure (.ok policyJson)
    else pure (.error (.io s!"not found: {path}"))

  let pol ← match ← loadPolicyWith mockReader "policy.json" with
    | .ok p => pure p
    | .error e => note s!"loadPolicyWith failed: {e.message}"; pure ⟨[]⟩

  match ← loadPolicyWith mockReader "missing.json" with
  | .error (.io _) => pure ()
  | other => note s!"expected .io error on missing policy, got {repr other}"

  match parsePolicy "{bad json" with
  | .error (.jsonParse _) => pure ()
  | other => note s!"expected .jsonParse error, got {repr other}"

  match parsePolicy (Json.mkObj [("edges", Json.arr #[
      Json.mkObj [("from", Json.str "acme"), ("to", Json.str "beta"), ("kind", Json.str "write")]
    ])]).compress with
  | .error (.unknownKind "write") => pure ()
  | other => note s!"expected .unknownKind write, got {repr other}"

  match parsePolicy (Json.mkObj [("edges", Json.arr #[
      Json.mkObj [("from", Json.str "  "), ("to", Json.str "beta"), ("kind", Json.str "read")]
    ])]).compress with
  | .error (.emptyTenant "edge.from") => pure ()
  | other => note s!"expected .emptyTenant edge.from, got {repr other}"

  -- 2. Subject decoding & env resolution
  match decodeSubject (Json.mkObj [("kind", Json.str "untenanted")]) with
  | .ok .untenanted => pure ()
  | other => note s!"expected .untenanted, got {repr other}"

  match decodeSubject (Json.mkObj [("kind", Json.str "tenanted"), ("tenant", Json.str "acme")]) with
  | .ok (.tenanted "acme") => pure ()
  | other => note s!"expected .tenanted acme, got {repr other}"

  match decodeSubject (Json.mkObj [("kind", Json.str "tenanted"), ("tenant", Json.str "")]) with
  | .error (.emptyTenant "subject.tenant") => pure ()
  | other => note s!"expected .emptyTenant subject.tenant, got {repr other}"

  let envUnset : EnvReader := fun _ => pure none
  match ← subjectFromEnvWith envUnset with
  | .ok .untenanted => pure ()
  | other => note s!"expected .untenanted on unset env, got {repr other}"

  let envEmpty : EnvReader := fun _ => pure (some "   ")
  match ← subjectFromEnvWith envEmpty with
  | .error (.emptyTenant "LUNG_TENANT") => pure ()
  | other => note s!"expected .emptyTenant on whitespace env, got {repr other}"

  let envAcme : EnvReader := fun k => pure (if k == "LUNG_TENANT" then some "acme" else none)
  match ← subjectFromEnvWith envAcme with
  | .ok (.tenanted "acme") => pure ()
  | other => note s!"expected .tenanted acme from env, got {repr other}"

  -- 3. Authorization laws via Guard.authorize -> LungSpec.Tenant.allowed
  let gUntenanted : Guard := { policy := pol, subject := .untenanted }
  for r in [Right.read, Right.write, Right.send] do
    match gUntenanted.authorize "acme" r with
    | .error (.accessDenied .untenanted "acme" _) => pure ()
    | other => note s!"expected untenanted denied for {repr r}, got {repr other}"

  let gAcme : Guard := { policy := pol, subject := .tenanted "acme" }
  for r in [Right.read, Right.write, Right.send] do
    match gAcme.authorize "acme" r with
    | .ok () => pure ()
    | .error e => note s!"same-tenant should be allowed {repr r}: {e.message}"

  let gBeta : Guard := { policy := pol, subject := .tenanted "beta" }
  -- acme -> beta (read) allows beta to read acme
  match gBeta.authorize "acme" .read with
  | .ok () => pure ()
  | .error e => note s!"beta read acme should be allowed: {e.message}"
  -- directional: acme cannot read beta
  match gAcme.authorize "beta" .read with
  | .error (.accessDenied (.tenanted "acme") "beta" .read) => pure ()
  | other => note s!"expected directional denial for acme reading beta, got {repr other}"
  -- cross-tenant write is always denied
  match gBeta.authorize "acme" .write with
  | .error (.accessDenied (.tenanted "beta") "acme" .write) => pure ()
  | other => note s!"expected cross-tenant write denial, got {repr other}"
  -- send edge grants send, not read; non-transitive (acme -> beta -> gamma does not let gamma read acme)
  let gGamma : Guard := { policy := pol, subject := .tenanted "gamma" }
  match gGamma.authorize "acme" .send with
  | .ok () => pure ()
  | .error e => note s!"gamma send acme should be allowed: {e.message}"
  match gGamma.authorize "acme" .read with
  | .error (.accessDenied (.tenanted "gamma") "acme" .read) => pure ()
  | other => note s!"expected non-transitive read denial for gamma on acme, got {repr other}"

  -- 4. Scope attachment laws via Guard.checkAttach -> LungSpec.Tenant.attachOk
  match gAcme.checkAttach ["acme", "acme"] with
  | .ok () => pure ()
  | .error e => note s!"own-tenant attach should succeed: {e.message}"
  match gAcme.checkAttach [] with
  | .ok () => pure ()
  | .error e => note s!"empty scope list for tenanted should succeed: {e.message}"
  match gAcme.checkAttach ["acme", "beta"] with
  | .error (.foreignScope (.tenanted "acme") ["acme", "beta"]) => pure ()
  | other => note s!"expected foreignScope denial for acme on [acme, beta], got {repr other}"
  match gUntenanted.checkAttach [] with
  | .ok () => pure ()
  | .error e => note s!"untenanted empty scope attach should succeed: {e.message}"
  match gUntenanted.checkAttach ["acme"] with
  | .error (.foreignScope .untenanted ["acme"]) => pure ()
  | other => note s!"expected foreignScope denial for untenanted on [acme], got {repr other}"

  -- 5. Event tenant stamping overrides any caller-supplied tenant field
  unless gAcme.eventTenant == some "acme" do
    note s!"expected eventTenant some acme, got {repr gAcme.eventTenant}"
  unless gUntenanted.eventTenant == none do
    note s!"expected eventTenant none, got {repr gUntenanted.eventTenant}"

  let stampedAcme := gAcme.stampEventJson [("tenant", Json.str "spoofed"), ("kind", Json.str "turn")]
  match stampedAcme.getObjValAs? String "tenant" with
  | .ok "acme" => pure ()
  | _ => note s!"expected stamped tenant acme, got {stampedAcme.compress}"
  match stampedAcme.getObjValAs? String "kind" with
  | .ok "turn" => pure ()
  | _ => note s!"expected preserved kind turn, got {stampedAcme.compress}"

  let stampedUntenanted := gUntenanted.stampEventJson [("tenant", Json.str "spoofed"), ("kind", Json.str "build")]
  match stampedUntenanted.getObjVal? "tenant" with
  | .ok .null => pure ()
  | .ok j => note s!"expected null tenant for untenanted event, got {j.compress}"
  | .error e => note s!"expected null tenant for untenanted event, got error {e}"

  let bad ← badR.get
  if bad == 0 then IO.println "tenant-port conformance: ok"; return 0 else return 1

end Lung.TenantPort
