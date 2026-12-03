import LeanJson.Compat
import LungSpec.BroadcastConfig
import Lung.Http

/-! # `Lung.BroadcastClient`: thin HTTP I/O port over `LungSpec.BroadcastConfig` (I-15 S0/S6, **unwired**)

Thin I/O boundary over `LungSpec.BroadcastConfig` and `Lung.httpRequest` (`substrate/http.c`) for
idempotent OpenRouter Broadcast destination registration (`GET` / `POST /api/v1/observability/destinations`):
* **Fail-closed pre-flight (`validateConfig`)**: validates `BroadcastConfig` via
  `LungSpec.BroadcastConfig.validateConfig` before resolving any secret or touching `Transport`.
* **Secret isolation & redaction**: resolves `cfg.managementKeyRef` via an injectable `SecretResolver`
  seam (defaulting to `envSecretResolver`), passes it only in `Authorization: Bearer <key>`, and
  redacts it via `LungSpec.BroadcastConfig.redactSecret` from any transport error message.
* **Idempotent match-before-create (`registerWith`)**: lists existing destinations via `GET`,
  delegates planning to `LungSpec.BroadcastConfig.planRegistration`, returns `.alreadyRegistered`
  with zero `POST` calls when an active match exists, fails closed on `.configConflict` /
  `.ambiguousMatch`, and `POST`s `toCreatePayloadText` only when absent.
* **`selfTest`**: offline conformance suite over mock `Transport` and `SecretResolver` seams
  (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: names no machine, network address, project, vendor, cloud
account, or person. -/

namespace Lung.BroadcastClient

open LeanJson.Compat
open LungSpec.BroadcastConfig

/-- HTTP transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`). -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Injectable secret-reference resolver (`ref -> IO (Except String String)`). -/
abbrev SecretResolver := String → IO (Except String String)

/-- Default secret resolver reading the named environment variable, failing closed if unset or empty. -/
def envSecretResolver : SecretResolver := fun ref => do
  if ref.trimAscii.toString.isEmpty then
    pure (.error "empty secret reference")
  else
    match ← IO.getEnv ref with
    | none => pure (.error s!"unset secret reference: {ref}")
    | some v =>
      if v.trimAscii.toString.isEmpty then
        pure (.error s!"empty secret reference: {ref}")
      else
        pure (.ok v)

/-- Adapter configuration for Broadcast HTTP calls (all data; zero secrets). -/
structure AdapterConfig where
  timeoutMs : UInt32 := 15000
  deriving DecidableEq, Repr

/-- Typed boundary error for Broadcast destination listing and registration. -/
inductive Error where
  | refusal (r : Refusal)
  | secretUnavailable (ref detail : String)
  | httpFailed (detail : String)
  | jsonParse (detail : String)
  | decodeError (detail : String)
  deriving DecidableEq, Repr

/-- Human-readable message for `LungSpec.BroadcastConfig.Refusal`. -/
def refusalMessage : Refusal → String
  | .emptyField f => s!"empty required field: {f}"
  | .inlineSecretForbidden f => s!"inline secret forbidden in field: {f}"
  | .invalidEndpoint f d => s!"invalid endpoint in {f}: {d}"
  | .invalidSamplingRate r => s!"invalid sampling rate permille: {r} (expected 1..1000)"
  | .tlsRequired => "tls=true is required for clickhouse destination"
  | .ambiguousMatch name n => s!"ambiguous match for destination `{name}` ({n} active matches)"
  | .configConflict name => s!"conflicting active destination already exists for `{name}`"

/-- Human-readable message for `Lung.BroadcastClient.Error`. -/
def Error.message : Error → String
  | .refusal r => refusalMessage r
  | .secretUnavailable ref detail => s!"secret `{ref}` unavailable: {detail}"
  | .httpFailed detail => s!"http error: {detail}"
  | .jsonParse detail => s!"json parse error: {detail}"
  | .decodeError detail => s!"json decode error: {detail}"

/-- Outcome of idempotent Broadcast destination registration. -/
inductive RegisterOutcome where
  | alreadyRegistered (destination : ExistingDestination)
  | created (destination : ExistingDestination)
  deriving DecidableEq, Repr

private def trimRightSlash (s : String) : String :=
  let rec strip : List Char → List Char
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip s.trimAscii.toString.toList.reverse).reverse

/-- Canonical Broadcast destinations endpoint URL derived from `apiEndpoint`. -/
def destinationsUrl (apiEndpoint : String) : String :=
  s!"{trimRightSlash apiEndpoint}/observability/destinations"

private def authHeaders (mgmtKey workspaceId : String) : String :=
  s!"Authorization: Bearer {mgmtKey}\nX-Workspace-Id: {workspaceId}"

private def reqStr (j : Json) (field : String) : Except Error String :=
  match j.getObjVal? field with
  | .error _ => .error (.decodeError s!"missing field `{field}`")
  | .ok v =>
    match v.getStr? with
    | .ok s =>
      if s.trimAscii.toString.isEmpty then
        .error (.decodeError s!"empty field `{field}`")
      else
        .ok s
    | .error _ => .error (.decodeError s!"expected string for field `{field}`")

private def optBool (j : Json) (field : String) (defaultVal : Bool) : Except Error Bool :=
  match j.getObjVal? field with
  | .error _ => .ok defaultVal
  | .ok .null => .ok defaultVal
  | .ok v =>
    match v.getBool? with
    | .ok b => .ok b
    | .error _ => .error (.decodeError s!"expected bool for field `{field}`")

private def decodeTargetKey (kind : DestinationKind) (cfgJ : Json) :
    Except Error (String × String × String) := do
  let ep ← reqStr cfgJ "endpoint"
  match kind with
  | .clickhouse =>
    let db ← reqStr cfgJ "database"
    let tbl ← reqStr cfgJ "table"
    pure (ep, db, tbl)
  | .s3 =>
    let bkt ← reqStr cfgJ "bucket"
    let pfx ← match cfgJ.getObjVal? "prefix" with
      | .ok _ => reqStr cfgJ "prefix"
      | .error _ => reqStr cfgJ "prefix_path"
    pure (ep, bkt, pfx)
  | .otlp =>
    pure (ep, "", "")

/-- Decode one `ExistingDestination` object from OpenRouter Broadcast JSON. -/
def decodeExistingDestination (j : Json) : Except Error ExistingDestination := do
  let id ← reqStr j "id"
  let name ← reqStr j "name"
  let kindStr ← match j.getObjVal? "type" with
    | .ok _ => reqStr j "type"
    | .error _ => reqStr j "kind"
  let kind ← match DestinationKind.ofString? kindStr with
    | some k => .ok k
    | none => .error (.decodeError s!"unknown destination type `{kindStr}`")
  let cfgJ ← match j.getObjVal? "config" with
    | .ok v => .ok v
    | .error _ => .error (.decodeError "missing field `config`")
  let targetKey ← decodeTargetKey kind cfgJ
  let active ← optBool j "active" true
  pure { id, name, kind, targetKey, active }

private def unwrapArray (j : Json) : Except Error (Array Json) :=
  match j.getArr? with
  | .ok arr => .ok arr
  | .error _ =>
    match j.getObjVal? "data" with
    | .ok d =>
      match d.getArr? with
      | .ok arr => .ok arr
      | .error _ => .error (.decodeError "expected JSON array in `data`")
    | .error _ => .error (.decodeError "expected JSON array or `{data: [...]}`")

/-- Parse and decode the `GET /observability/destinations` response body. -/
def decodeExistingList (raw : String) : Except Error (List ExistingDestination) := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  let arr ← unwrapArray j
  arr.toList.mapM decodeExistingDestination

/-- Parse and decode the `POST /observability/destinations` response body. -/
def decodeCreatedDestination (cfg : BroadcastConfig) (raw : String) :
    Except Error ExistingDestination := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.jsonParse e)
  let obj := match j.getObjVal? "data" with
    | .ok d => d
    | .error _ => j
  match decodeExistingDestination obj with
  | .ok d => .ok d
  | .error _ =>
    let id ← reqStr obj "id"
    let name := match reqStr obj "name" with | .ok n => n | .error _ => cfg.name
    let active ← optBool obj "active" true
    pure { id, name, kind := cfg.target.kind, targetKey := cfg.target.targetKey, active }

private def fetchDestinations (tr : Transport) (acfg : AdapterConfig) (validCfg : BroadcastConfig)
    (mgmtKey : String) : IO (Except Error (List ExistingDestination)) := do
  let url := destinationsUrl validCfg.apiEndpoint
  let hdrs := authHeaders mgmtKey validCfg.workspaceId
  try
    let resp ← tr "GET" url hdrs "application/json" "" acfg.timeoutMs
    pure (decodeExistingList resp)
  catch e =>
    pure (.error (.httpFailed (redactSecret mgmtKey (toString e))))

/-- Validate `cfg` fail-closed, resolve `managementKeyRef`, and list existing Broadcast destinations. -/
def listDestinationsWith (tr : Transport) (resolve : SecretResolver) (acfg : AdapterConfig)
    (cfg : BroadcastConfig) : IO (Except Error (List ExistingDestination)) := do
  match validateConfig cfg with
  | .error r => pure (.error (.refusal r))
  | .ok validCfg =>
    match ← resolve validCfg.managementKeyRef with
    | .error detail => pure (.error (.secretUnavailable validCfg.managementKeyRef detail))
    | .ok mgmtKey => fetchDestinations tr acfg validCfg mgmtKey

/-- Validate `cfg` fail-closed, check existing destinations, and idempotently register via
`POST /observability/destinations` only when no matching active destination exists. -/
def registerWith (tr : Transport) (resolve : SecretResolver) (acfg : AdapterConfig)
    (cfg : BroadcastConfig) : IO (Except Error RegisterOutcome) := do
  match validateConfig cfg with
  | .error r => pure (.error (.refusal r))
  | .ok validCfg =>
    match ← resolve validCfg.managementKeyRef with
    | .error detail => pure (.error (.secretUnavailable validCfg.managementKeyRef detail))
    | .ok mgmtKey =>
      match ← fetchDestinations tr acfg validCfg mgmtKey with
      | .error e => pure (.error e)
      | .ok existing =>
        match planRegistration validCfg existing with
        | .error r => pure (.error (.refusal r))
        | .ok (.alreadyRegistered d) => pure (.ok (.alreadyRegistered d))
        | .ok (.create payload) =>
          let url := destinationsUrl validCfg.apiEndpoint
          let hdrs := authHeaders mgmtKey validCfg.workspaceId
          try
            let resp ← tr "POST" url hdrs "application/json" payload acfg.timeoutMs
            pure ((decodeCreatedDestination validCfg resp).map .created)
          catch e =>
            pure (.error (.httpFailed (redactSecret mgmtKey (toString e))))

/-- List existing Broadcast destinations over the real HTTP/TLS substrate (`Lung.httpRequest`)
and `envSecretResolver`. -/
def listDestinations (cfg : BroadcastConfig) (acfg : AdapterConfig := {}) :
    IO (Except Error (List ExistingDestination)) :=
  listDestinationsWith httpTransport envSecretResolver acfg cfg

/-- Idempotently register a Broadcast destination over the real HTTP/TLS substrate
(`Lung.httpRequest`) and `envSecretResolver`. -/
def register (cfg : BroadcastConfig) (acfg : AdapterConfig := {}) :
    IO (Except Error RegisterOutcome) :=
  registerWith httpTransport envSecretResolver acfg cfg

private def hasSub (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private structure MockState where
  destinationsJson : String := "[]"
  getCount         : Nat := 0
  postCount        : Nat := 0
  lastUrl          : String := ""
  lastHeaders      : String := ""
  lastPayload      : String := ""
  failWith         : Option String := none
  createdResponse  : String := ""

/-- Offline conformance suite for `Lung.BroadcastClient` over mock `Transport` and `SecretResolver`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[broadcast-client] {m}"
    badR.modify (· + 1)

  let chCfg : BroadcastConfig :=
    { name                 := "factory-traces-ch"
    , apiEndpoint          := "https://localhost:8080/api/v1/"
    , workspaceId          := "ws-factory"
    , managementKeyRef     := "OR_MGMT_KEY"
    , target               := .clickhouse
        (endpoint  := "https://localhost:8443")
        (database  := "default")
        (table     := "OPENROUTER_TRACES")
        (user      := "broadcast_writer")
        (secretRef := "CH_BROADCAST_SECRET")
        (tls       := true)
    , keyFilter            := none
    , samplingRatePermille := 1000
    , privacyMode          := .full }

  let resolveCallsR ← IO.mkRef (0 : Nat)
  let secretVal := "mgmt-secret-token-xyz"
  let mockResolve : SecretResolver := fun ref => do
    resolveCallsR.modify (· + 1)
    if ref == "OR_MGMT_KEY" then pure (.ok secretVal)
    else pure (.error "unset")

  let stR ← IO.mkRef ({} : MockState)
  let mockTr : Transport := fun method url headers ctype body _tmo => do
    let st ← stR.get
    if let some err := st.failWith then
      throw (IO.userError err)
    unless hasSub headers s!"Authorization: Bearer {secretVal}" do
      throw (IO.userError "lung:http401:-1:missing bearer")
    unless hasSub headers s!"X-Workspace-Id: {chCfg.workspaceId}" do
      throw (IO.userError "lung:http400:-1:missing workspace header")
    match method with
    | "GET" =>
      stR.modify fun s => { s with getCount := s.getCount + 1, lastUrl := url, lastHeaders := headers }
      pure st.destinationsJson
    | "POST" =>
      unless ctype == "application/json" do
        throw (IO.userError s!"expected application/json, got {ctype}")
      stR.modify fun s =>
        { s with postCount := s.postCount + 1, lastUrl := url, lastHeaders := headers, lastPayload := body }
      pure st.createdResponse
    | other => throw (IO.userError s!"unexpected method {other}")

  let acfg : AdapterConfig := { timeoutMs := 5000 }

  -- 1. Pre-flight validation fails closed without touching SecretResolver or Transport
  match ← registerWith mockTr mockResolve acfg { chCfg with managementKeyRef := "sk-" ++ "inline-secret" } with
  | .error (.refusal (.inlineSecretForbidden "managementKeyRef")) => pure ()
  | other => note s!"inline managementKeyRef expected refusal, got {repr other}"

  match ← registerWith mockTr mockResolve acfg
      { chCfg with target := .clickhouse "https://localhost:8443" "default" "OPENROUTER_TRACES" "u" "CH_PW" false } with
  | .error (.refusal .tlsRequired) => pure ()
  | other => note s!"tls=false expected tlsRequired, got {repr other}"

  if (← resolveCallsR.get) != 0 || (← stR.get).getCount != 0 then
    note "pre-flight refusal touched resolver or transport"

  -- 2. Missing secret fails closed without touching Transport
  match ← registerWith mockTr mockResolve acfg { chCfg with managementKeyRef := "MISSING_REF" } with
  | .error (.secretUnavailable "MISSING_REF" _) => pure ()
  | other => note s!"missing secret expected secretUnavailable, got {repr other}"
  if (← stR.get).getCount != 0 then
    note "missing secret touched transport"

  -- 3. Fresh registration issues GET then POST with deterministic payload (no raw secret in payload)
  let chItemJson :=
    "{\"id\":\"dest-ch-1\",\"name\":\"factory-traces-ch\",\"type\":\"clickhouse\",\"active\":true," ++
    "\"config\":{\"endpoint\":\"https://localhost:8443\",\"database\":\"default\",\"table\":\"OPENROUTER_TRACES\"}}"
  stR.modify fun s => { s with destinationsJson := "{\"data\":[]}", createdResponse := chItemJson }
  match ← registerWith mockTr mockResolve acfg chCfg with
  | .ok (.created d) =>
    unless d.id == "dest-ch-1" && d.name == "factory-traces-ch" && d.kind == .clickhouse do
      note s!"created destination mismatch: {repr d}"
  | other => note s!"fresh registration failed: {repr other}"

  let st3 ← stR.get
  if st3.getCount != 1 || st3.postCount != 1 then
    note s!"expected 1 GET and 1 POST, got get={st3.getCount} post={st3.postCount}"
  unless st3.lastUrl == "https://localhost:8080/api/v1/observability/destinations" do
    note s!"unexpected URL: {st3.lastUrl}"
  unless st3.lastPayload == toCreatePayloadText chCfg do
    note s!"payload mismatch: {st3.lastPayload}"
  if hasSub st3.lastPayload secretVal then
    note "raw management secret leaked into POST payload"

  -- 4. Idempotent re-registration: matching active destination skips POST
  stR.modify fun s => { s with destinationsJson := s!"\{\"data\":[{chItemJson}]}" }
  match ← registerWith mockTr mockResolve acfg chCfg with
  | .ok (.alreadyRegistered d) =>
    unless d.id == "dest-ch-1" do note s!"alreadyRegistered id mismatch: {d.id}"
  | other => note s!"idempotent registration expected alreadyRegistered, got {repr other}"
  if (← stR.get).postCount != 1 then
    note s!"idempotent registration must not POST; postCount={(← stR.get).postCount}"

  -- 5. Conflict refusal: active destination with same name and different targetKey refuses without POST
  let conflictJson :=
    "{\"id\":\"dest-ch-other\",\"name\":\"factory-traces-ch\",\"type\":\"clickhouse\",\"active\":true," ++
    "\"config\":{\"endpoint\":\"https://localhost:8443\",\"database\":\"other_db\",\"table\":\"OPENROUTER_TRACES\"}}"
  stR.modify fun s => { s with destinationsJson := s!"[{conflictJson}]" }
  match ← registerWith mockTr mockResolve acfg chCfg with
  | .error (.refusal (.configConflict "factory-traces-ch")) => pure ()
  | other => note s!"conflict expected configConflict, got {repr other}"
  if (← stR.get).postCount != 1 then
    note "conflict refusal must not POST"

  -- 6. Ambiguous match refusal
  stR.modify fun s => { s with destinationsJson := s!"[{chItemJson},{chItemJson}]" }
  match ← registerWith mockTr mockResolve acfg chCfg with
  | .error (.refusal (.ambiguousMatch "factory-traces-ch" 2)) => pure ()
  | other => note s!"ambiguous match expected ambiguousMatch 2, got {repr other}"

  -- 7. Secret redaction on HTTP error
  stR.modify fun s => { s with failWith := some s!"lung:http500:-1:upstream rejected key {secretVal}" }
  match ← registerWith mockTr mockResolve acfg chCfg with
  | .error (.httpFailed msg) =>
    if hasSub msg secretVal then
      note s!"raw secret leaked in httpFailed message: {msg}"
    unless hasSub msg "<redacted>" do
      note s!"expected <redacted> marker in httpFailed message: {msg}"
  | other => note s!"expected httpFailed on transport error, got {repr other}"

  -- 8. Malformed JSON fails closed
  stR.modify fun s => { s with failWith := none, destinationsJson := "{not-json" }
  match ← listDestinationsWith mockTr mockResolve acfg chCfg with
  | .error (.jsonParse _) => pure ()
  | other => note s!"malformed JSON expected jsonParse, got {repr other}"

  -- 9. S3 destination decode + registration roundtrip
  let s3Cfg : BroadcastConfig :=
    { name                 := "factory-traces-r2"
    , apiEndpoint          := "https://localhost:8080/api/v1"
    , workspaceId          := "ws-factory"
    , managementKeyRef     := "OR_MGMT_KEY"
    , target               := .s3 "https://localhost:9000" "lung-evidence" "openrouter-traces/" "auto" "R2_AK" "R2_SK" }
  let s3ItemJson :=
    "{\"id\":\"dest-s3-1\",\"name\":\"factory-traces-r2\",\"type\":\"s3\",\"active\":true," ++
    "\"config\":{\"endpoint\":\"https://localhost:9000\",\"bucket\":\"lung-evidence\",\"prefix\":\"openrouter-traces/\"}}"
  stR.modify fun s => { s with destinationsJson := "[]", createdResponse := s3ItemJson }
  match ← registerWith mockTr mockResolve acfg s3Cfg with
  | .ok (.created d) =>
    unless d.kind == .s3 && d.targetKey == ("https://localhost:9000", "lung-evidence", "openrouter-traces/") do
      note s!"s3 destination decode mismatch: {repr d}"
  | other => note s!"s3 registration failed: {repr other}"

  let bad ← badR.get
  if bad == 0 then
    IO.println "[broadcast-client] ok (9/9)"
    pure 0
  else
    pure 1

end Lung.BroadcastClient
