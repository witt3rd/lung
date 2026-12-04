import LeanJson.Compat
import LungSpec.JsonRead

/-! # LungSpec.CloudProbe: S0 read-only cloud provisioning probes (I-15 S0, **unwired**)

Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).
Companion to `docs/studies/cloud-parity/slices.md` (§1 S0, §3) and `docs/studies/cloud-parity/onboarding.md`.

Specifies the 5 S0 read-only provisioning probes and their fail-closed configuration contract:
* **Five S0 targets (`ProbeTarget`)**:
  1. `postgres` (managed Postgres `psql` connect + `pgmq` availability, TLS required)
  2. `clickhouse` (ClickHouse `SELECT 1` read-only health check)
  3. `r2` (object-store `HEAD` check on bucket/prefix)
  4. `openrouter` (model-provider workspace read-only check)
  5. `githubApp` (forge App JWT dry-sign / installation read-only check)
* **Fail-closed configuration validation (`validateConfig`)**:
  All required fields must be non-empty, HTTP(S) endpoints must carry an `http://` or `https://`
  scheme, Postgres `sslMode` must enforce TLS (`require`, `verify-ca`, or `verify-full`), and
  secret-reference fields must never hold inline secret literals (`looksLikeInlineSecret`).
* **Read-only readiness summary (`allReady`, `summarize`)**:
  `allReady` is `true` if and only if every one of the 5 `allTargets` has a passing (`status = .ok`),
  strictly read-only (`readOnly = true`) result and no result is failed, skipped, or non-read-only.

Generic: no machine, network address, project, forge, cloud vendor, or person is named. -/

namespace LungSpec.CloudProbe

open LeanJson.Compat

/-! ## Targets, Errors, and Configuration -/

/-- The five S0 read-only provisioning probe targets. -/
inductive ProbeTarget where
  | postgres
  | clickhouse
  | r2
  | openrouter
  | githubApp
  deriving DecidableEq, Repr

/-- Canonical ordered list of all five S0 probe targets. -/
def allTargets : List ProbeTarget :=
  [.postgres, .clickhouse, .r2, .openrouter, .githubApp]

/-- Canonical string name of a `ProbeTarget`. -/
def ProbeTarget.toString : ProbeTarget → String
  | .postgres   => "postgres"
  | .clickhouse => "clickhouse"
  | .r2         => "r2"
  | .openrouter => "openrouter"
  | .githubApp  => "github_app"

/-- Check whether a string looks like an inline PEM private key or token literal. -/
def looksLikeInlineSecret (s : String) : Bool :=
  s.startsWith "-----BEGIN " ||
  s.startsWith "ghp_" ||
  s.startsWith "ghs_" ||
  s.startsWith "github_pat_" ||
  s.startsWith "sk-" ||
  s.startsWith "cfk_" ||
  s.startsWith "glpat-" ||
  s.startsWith "postgres://" ||
  s.startsWith "postgresql://"

/-- Check whether an HTTP endpoint carries an explicit `https://` or `http://` scheme. -/
def isHttpEndpoint (s : String) : Bool :=
  s.startsWith "https://" || s.startsWith "http://"

/-- Check whether a Postgres `sslMode` enforces TLS. -/
def isTlsSslMode (s : String) : Bool :=
  s == "require" || s == "verify-ca" || s == "verify-full"

/-- Typed fail-closed refusals for S0 probe configuration validation. -/
inductive ProbeRefusal where
  | emptyField (target : ProbeTarget) (field : String)
  | inlineSecretForbidden (target : ProbeTarget) (field : String)
  | invalidEndpoint (target : ProbeTarget) (detail : String)
  | invalidSslMode (mode : String)
  | probeExecutionError (target : ProbeTarget) (detail : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Postgres S0 read-only probe configuration (holds a secret-store reference, never an inline DSN password). -/
structure PostgresProbeConfig where
  dsnRef      : String
  sslMode     : String := "require"
  requirePgmq : Bool := true
  deriving DecidableEq, Repr

/-- ClickHouse S0 read-only probe configuration (`SELECT 1`). -/
structure ClickHouseProbeConfig where
  endpoint  : String
  user      : String
  secretRef : String
  database  : String
  deriving DecidableEq, Repr

/-- Object-store (R2 / S3-compatible) S0 read-only probe configuration (`HEAD`). -/
structure R2ProbeConfig where
  endpoint     : String
  bucket       : String
  accessKeyRef : String
  secretKeyRef : String
  deriving DecidableEq, Repr

/-- Model provider (OpenRouter) workspace S0 read-only probe configuration. -/
structure OpenRouterProbeConfig where
  endpoint         : String
  workspaceId      : String
  managementKeyRef : String
  deriving DecidableEq, Repr

/-- Forge App S0 read-only probe configuration (JWT dry-sign / installation check). -/
structure GitHubAppProbeConfig where
  apiEndpoint    : String
  appId          : String
  installationId : String
  pemSecretRef   : String
  repository     : String
  deriving DecidableEq, Repr

/-- Complete S0 read-only provisioning probe configuration covering all five targets. -/
structure CloudProbeConfig where
  postgres   : PostgresProbeConfig
  clickhouse : ClickHouseProbeConfig
  r2         : R2ProbeConfig
  openrouter : OpenRouterProbeConfig
  githubApp  : GitHubAppProbeConfig
  deriving DecidableEq, Repr

/-! ## Fail-Closed Validation -/

/-- Validate a non-empty secret-reference field, refusing inline secret literals. -/
def validateSecretRef (target : ProbeTarget) (field val : String) : Except ProbeRefusal Unit :=
  if val.isEmpty then
    .error (.emptyField target field)
  else if looksLikeInlineSecret val then
    .error (.inlineSecretForbidden target field)
  else
    .ok ()

/-- Validate Postgres S0 probe configuration. -/
def validatePostgres (c : PostgresProbeConfig) : Except ProbeRefusal PostgresProbeConfig := do
  validateSecretRef .postgres "dsnRef" c.dsnRef
  if c.sslMode.isEmpty then
    .error (.emptyField .postgres "sslMode")
  else if !isTlsSslMode c.sslMode then
    .error (.invalidSslMode c.sslMode)
  else
    .ok c

/-- Validate ClickHouse S0 probe configuration. -/
def validateClickHouse (c : ClickHouseProbeConfig) : Except ProbeRefusal ClickHouseProbeConfig := do
  if c.endpoint.isEmpty then
    .error (.emptyField .clickhouse "endpoint")
  else if !isHttpEndpoint c.endpoint then
    .error (.invalidEndpoint .clickhouse "endpoint must use http:// or https://")
  else if c.user.isEmpty then
    .error (.emptyField .clickhouse "user")
  else if c.database.isEmpty then
    .error (.emptyField .clickhouse "database")
  else
    validateSecretRef .clickhouse "secretRef" c.secretRef
    .ok c

/-- Validate R2 / object-store S0 probe configuration. -/
def validateR2 (c : R2ProbeConfig) : Except ProbeRefusal R2ProbeConfig := do
  if c.endpoint.isEmpty then
    .error (.emptyField .r2 "endpoint")
  else if !isHttpEndpoint c.endpoint then
    .error (.invalidEndpoint .r2 "endpoint must use http:// or https://")
  else if c.bucket.isEmpty then
    .error (.emptyField .r2 "bucket")
  else
    validateSecretRef .r2 "accessKeyRef" c.accessKeyRef
    validateSecretRef .r2 "secretKeyRef" c.secretKeyRef
    .ok c

/-- Validate OpenRouter S0 probe configuration. -/
def validateOpenRouter (c : OpenRouterProbeConfig) : Except ProbeRefusal OpenRouterProbeConfig := do
  if c.endpoint.isEmpty then
    .error (.emptyField .openrouter "endpoint")
  else if !isHttpEndpoint c.endpoint then
    .error (.invalidEndpoint .openrouter "endpoint must use http:// or https://")
  else if c.workspaceId.isEmpty then
    .error (.emptyField .openrouter "workspaceId")
  else
    validateSecretRef .openrouter "managementKeyRef" c.managementKeyRef
    .ok c

/-- Validate GitHub App S0 probe configuration. -/
def validateGitHubApp (c : GitHubAppProbeConfig) : Except ProbeRefusal GitHubAppProbeConfig := do
  if c.apiEndpoint.isEmpty then
    .error (.emptyField .githubApp "apiEndpoint")
  else if !isHttpEndpoint c.apiEndpoint then
    .error (.invalidEndpoint .githubApp "apiEndpoint must use http:// or https://")
  else if c.appId.isEmpty then
    .error (.emptyField .githubApp "appId")
  else if c.installationId.isEmpty then
    .error (.emptyField .githubApp "installationId")
  else if c.repository.isEmpty then
    .error (.emptyField .githubApp "repository")
  else
    validateSecretRef .githubApp "pemSecretRef" c.pemSecretRef
    .ok c

/-- Validate all five S0 probe configurations fail-closed. -/
def validateConfig (cfg : CloudProbeConfig) : Except ProbeRefusal CloudProbeConfig := do
  let _ ← validatePostgres cfg.postgres
  let _ ← validateClickHouse cfg.clickhouse
  let _ ← validateR2 cfg.r2
  let _ ← validateOpenRouter cfg.openrouter
  let _ ← validateGitHubApp cfg.githubApp
  .ok cfg

/-! ## Probe Results, Readiness Summary, and Port Contract -/

/-- Outcome status of a single read-only provisioning probe. -/
inductive ProbeStatus where
  | ok
  | failed (reason : String)
  | skipped (reason : String)
  deriving DecidableEq, Repr

/-- Result of executing one S0 read-only provisioning probe. -/
structure ProbeResult where
  target   : ProbeTarget
  readOnly : Bool := true
  status   : ProbeStatus
  detail   : String := ""
  deriving DecidableEq, Repr

/-- Aggregated S0 readiness summary across probe results. -/
structure ProbeSummary where
  results   : List ProbeResult
  ready     : Bool
  okCount   : Nat
  failCount : Nat
  deriving DecidableEq, Repr

/-- Fail-closed readiness predicate: every one of the 5 `allTargets` must have a passing,
strictly read-only result, and no result may be failed, skipped, or non-read-only. -/
def allReady (results : List ProbeResult) : Bool :=
  allTargets.all (fun t => results.any (fun r => r.target == t && r.status == .ok && r.readOnly)) &&
  results.all (fun r => r.status == .ok && r.readOnly)

/-- Summarize a list of probe results into a `ProbeSummary`. -/
def summarize (results : List ProbeResult) : ProbeSummary :=
  let okCount := results.foldl (fun n r => if r.status == .ok && r.readOnly then n + 1 else n) 0
  let failCount := results.length - okCount
  { results   := results
  , ready     := allReady results
  , okCount   := okCount
  , failCount := failCount }

/-- Abstract port contract for executing S0 read-only provisioning probes. -/
structure CloudProbePort (m : Type → Type) where
  probeTarget : CloudProbeConfig → ProbeTarget → m (Except ProbeRefusal ProbeResult)
  probeAll    : CloudProbeConfig → m (Except ProbeRefusal ProbeSummary)

/-! ## Human-Readable Renderers -/

/-- Render a `ProbeRefusal` as a human-readable operator message. -/
def ProbeRefusal.message : ProbeRefusal → String
  | .emptyField target field =>
    "invalid " ++ target.toString ++ " config: empty field '" ++ field ++ "'"
  | .inlineSecretForbidden target field =>
    "refused " ++ target.toString ++ " config: inline secret forbidden in '" ++ field ++ "' (must be a secret reference)"
  | .invalidEndpoint target detail =>
    "invalid " ++ target.toString ++ " endpoint: " ++ detail
  | .invalidSslMode mode =>
    "invalid postgres ssl_mode '" ++ mode ++ "' (must be require, verify-ca, or verify-full)"
  | .probeExecutionError target detail =>
    target.toString ++ " probe error: " ++ detail

/-- Render a `ProbeStatus` as a human-readable status label. -/
def ProbeStatus.label : ProbeStatus → String
  | .ok             => "ok"
  | .failed reason  => "failed (" ++ reason ++ ")"
  | .skipped reason => "skipped (" ++ reason ++ ")"

/-! ## Pure Probe Helpers, Postgres Rules, and Target Dispatch -/

/-- Trim leading/trailing whitespace and trailing `/` characters from an endpoint URL. -/
def trimSlash (s : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip s.trimAscii.toString.toList.reverse).reverse

/-- Redact a non-empty secret value from error text so it never leaks into a `ProbeResult`. -/
def redactSecret (secret s : String) : String :=
  if secret.isEmpty then s else s.replace secret "<redacted>"

/-- Construct a failed, strictly read-only `ProbeResult`. -/
def mkFailed (target : ProbeTarget) (reason : String) (detail : String := "") : ProbeResult :=
  { target := target, readOnly := true, status := .failed reason, detail := detail }

/-- Construct a passing, strictly read-only `ProbeResult`. -/
def mkOk (target : ProbeTarget) (detail : String) : ProbeResult :=
  { target := target, readOnly := true, status := .ok, detail := detail }

/-- Read-only SQL query executed by the Postgres S0 probe. -/
def postgresProbeSql (requirePgmq : Bool) : String :=
  if requirePgmq then "SELECT 1 FROM pg_extension WHERE extname = 'pgmq';"
  else "SELECT 1;"

/-- CLI arguments passed to `psql` for the read-only Postgres S0 probe. -/
def postgresPsqlArgs (dsn : String) (requirePgmq : Bool) : Array String :=
  #[ "-X", "-q", "-t", "-A", "-v", "ON_ERROR_STOP=1"
   , "-d", dsn, "-c", postgresProbeSql requirePgmq ]

/-- Pure Postgres `psql` output decision: redacts `dsn` from stderr on non-zero exit and
fails closed when `requirePgmq = true` with empty stdout. -/
def decidePostgresOutput (requirePgmq : Bool) (dsn : String)
    (exitCode : Nat) (stdout stderr : String) : ProbeResult :=
  if exitCode != 0 then
    let errTxt := redactSecret dsn stderr.trimAscii.toString
    let reason :=
      if errTxt.isEmpty then s!"psql exited {exitCode}"
      else s!"psql exited {exitCode}: {errTxt}"
    mkFailed .postgres reason
  else if requirePgmq && stdout.trimAscii.toString.isEmpty then
    mkFailed .postgres "pgmq extension not installed"
  else
    mkOk .postgres (if requirePgmq then "pgmq ok" else "select 1 ok")

/-- Validate the requested target's configuration fail-closed and dispatch to the target handler. -/
def dispatchTarget {m : Type → Type} [Monad m]
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) : ProbeTarget → m (Except ProbeRefusal ProbeResult)
  | .postgres =>
    match validatePostgres cfg.postgres with
    | .error r => pure (.error r)
    | .ok c => do pure (.ok (← runPg c))
  | .clickhouse =>
    match validateClickHouse cfg.clickhouse with
    | .error r => pure (.error r)
    | .ok c => do pure (.ok (← runCh c))
  | .r2 =>
    match validateR2 cfg.r2 with
    | .error r => pure (.error r)
    | .ok c => do pure (.ok (← runR2 c))
  | .openrouter =>
    match validateOpenRouter cfg.openrouter with
    | .error r => pure (.error r)
    | .ok c => do pure (.ok (← runOr c))
  | .githubApp =>
    match validateGitHubApp cfg.githubApp with
    | .error r => pure (.error r)
    | .ok c => do pure (.ok (← runGh c))

/-! ## Pure HTTP Probe Request Construction and JSON Response Checks -/

/-- Pure HTTP request specification for an S0 read-only HTTP probe. -/
structure HttpProbeRequest where
  method      : String
  url         : String
  headers     : String
  contentType : String
  body        : String
  deriving DecidableEq, Repr

/-- Construct the read-only ClickHouse S0 HTTP `POST` `SELECT 1` request. -/
def clickHouseRequest (c : ClickHouseProbeConfig) (secret : String) : HttpProbeRequest :=
  { method      := "POST"
  , url         := s!"{trimSlash c.endpoint}/?database={c.database}"
  , headers     := s!"X-ClickHouse-User: {c.user}\nX-ClickHouse-Key: {secret}"
  , contentType := "text/plain"
  , body        := "SELECT 1" }

/-- Construct the read-only R2 / object-store S0 HTTP `GET` bucket listing request (`max-keys=1`). -/
def r2Request (c : R2ProbeConfig) (accessKey secretKey : String) : HttpProbeRequest :=
  { method      := "GET"
  , url         := s!"{trimSlash c.endpoint}/{c.bucket}?list-type=2&max-keys=1"
  , headers     := s!"Authorization: Bearer {secretKey}\nX-Access-Key-Id: {accessKey}"
  , contentType := ""
  , body        := "" }

/-- Construct the read-only OpenRouter workspace S0 HTTP `GET /keys` request. -/
def openRouterRequest (c : OpenRouterProbeConfig) (mgmtKey : String) : HttpProbeRequest :=
  { method      := "GET"
  , url         := s!"{trimSlash c.endpoint}/keys"
  , headers     := s!"Authorization: Bearer {mgmtKey}\nX-Workspace-Id: {c.workspaceId}"
  , contentType := "application/json"
  , body        := "" }

/-- Construct the read-only GitHub App S0 HTTP `GET /app/installations/{id}` request. -/
def githubAppRequest (c : GitHubAppProbeConfig) : HttpProbeRequest :=
  { method      := "GET"
  , url         := s!"{trimSlash c.apiEndpoint}/app/installations/{c.installationId}"
  , headers     := "Accept: application/vnd.github+json\nUser-Agent: lung-cloud-probe"
  , contentType := "application/json"
  , body        := "" }

/-- Parse an HTTP probe response as JSON and construct the strictly read-only `ProbeResult`
(failing closed with `"invalid JSON response"` when `Json.parse` rejects `raw`). -/
def parseJsonProbeResponse (target : ProbeTarget) (okDetail raw : String) : ProbeResult :=
  match Json.parse raw with
  | .ok _    => mkOk target okDetail
  | .error _ => mkFailed target "invalid JSON response"

/-- Dispatch an already-validated `CloudProbeConfig` to the requested target handler. -/
def dispatchValidated {m : Type → Type}
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) : ProbeTarget → m ProbeResult
  | .postgres   => runPg cfg.postgres
  | .clickhouse => runCh cfg.clickhouse
  | .r2         => runR2 cfg.r2
  | .openrouter => runOr cfg.openrouter
  | .githubApp  => runGh cfg.githubApp

/-! ## JSON Codecs -/

/-- Encode a `PostgresProbeConfig` as JSON. -/
def PostgresProbeConfig.toJson (c : PostgresProbeConfig) : Json :=
  Json.mkObj
    [ ("dsn_ref", Json.str c.dsnRef)
    , ("ssl_mode", Json.str c.sslMode)
    , ("require_pgmq", Json.bool c.requirePgmq) ]

/-- Encode a `ClickHouseProbeConfig` as JSON. -/
def ClickHouseProbeConfig.toJson (c : ClickHouseProbeConfig) : Json :=
  Json.mkObj
    [ ("endpoint", Json.str c.endpoint)
    , ("user", Json.str c.user)
    , ("secret_ref", Json.str c.secretRef)
    , ("database", Json.str c.database) ]

/-- Encode an `R2ProbeConfig` as JSON. -/
def R2ProbeConfig.toJson (c : R2ProbeConfig) : Json :=
  Json.mkObj
    [ ("endpoint", Json.str c.endpoint)
    , ("bucket", Json.str c.bucket)
    , ("access_key_ref", Json.str c.accessKeyRef)
    , ("secret_key_ref", Json.str c.secretKeyRef) ]

/-- Encode an `OpenRouterProbeConfig` as JSON. -/
def OpenRouterProbeConfig.toJson (c : OpenRouterProbeConfig) : Json :=
  Json.mkObj
    [ ("endpoint", Json.str c.endpoint)
    , ("workspace_id", Json.str c.workspaceId)
    , ("management_key_ref", Json.str c.managementKeyRef) ]

/-- Encode a `GitHubAppProbeConfig` as JSON. -/
def GitHubAppProbeConfig.toJson (c : GitHubAppProbeConfig) : Json :=
  Json.mkObj
    [ ("api_endpoint", Json.str c.apiEndpoint)
    , ("app_id", Json.str c.appId)
    , ("installation_id", Json.str c.installationId)
    , ("pem_secret_ref", Json.str c.pemSecretRef)
    , ("repository", Json.str c.repository) ]

/-- Encode a `CloudProbeConfig` as JSON. -/
def CloudProbeConfig.toJson (c : CloudProbeConfig) : Json :=
  Json.mkObj
    [ ("postgres", c.postgres.toJson)
    , ("clickhouse", c.clickhouse.toJson)
    , ("r2", c.r2.toJson)
    , ("openrouter", c.openrouter.toJson)
    , ("github_app", c.githubApp.toJson) ]

private def reqObj (obj : Json) (key : String) : Except String Json :=
  match obj.getObjVal? key with
  | .ok v => .ok v
  | .error _ => .error s!"missing object field '{key}'"

private def reqStr (obj : Json) (key : String) : Except String String :=
  match obj.getObjVal? key with
  | .ok (.str s) => .ok s
  | _ => .error s!"missing or invalid string field '{key}'"

private def optStr (obj : Json) (key : String) (default : String) : Except String String :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"invalid string field '{key}'"

private def optBool (obj : Json) (key : String) (default : Bool) : Except String Bool :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"invalid boolean field '{key}'"

/-- Decode a `CloudProbeConfig` from JSON with fail-closed required fields and documented defaults
(`ssl_mode := "require"`, `require_pgmq := true`). -/
def decodeConfig (j : Json) : Except String CloudProbeConfig := do
  let pgJ ← reqObj j "postgres"
  let chJ ← reqObj j "clickhouse"
  let r2J ← reqObj j "r2"
  let orJ ← reqObj j "openrouter"
  let ghJ ← reqObj j "github_app"
  let postgres : PostgresProbeConfig :=
    { dsnRef := ← reqStr pgJ "dsn_ref"
    , sslMode := ← optStr pgJ "ssl_mode" "require"
    , requirePgmq := ← optBool pgJ "require_pgmq" true }
  let clickhouse : ClickHouseProbeConfig :=
    { endpoint := ← reqStr chJ "endpoint"
    , user := ← reqStr chJ "user"
    , secretRef := ← reqStr chJ "secret_ref"
    , database := ← reqStr chJ "database" }
  let r2 : R2ProbeConfig :=
    { endpoint := ← reqStr r2J "endpoint"
    , bucket := ← reqStr r2J "bucket"
    , accessKeyRef := ← reqStr r2J "access_key_ref"
    , secretKeyRef := ← reqStr r2J "secret_key_ref" }
  let openrouter : OpenRouterProbeConfig :=
    { endpoint := ← reqStr orJ "endpoint"
    , workspaceId := ← reqStr orJ "workspace_id"
    , managementKeyRef := ← reqStr orJ "management_key_ref" }
  let githubApp : GitHubAppProbeConfig :=
    { apiEndpoint := ← reqStr ghJ "api_endpoint"
    , appId := ← reqStr ghJ "app_id"
    , installationId := ← reqStr ghJ "installation_id"
    , pemSecretRef := ← reqStr ghJ "pem_secret_ref"
    , repository := ← reqStr ghJ "repository" }
  .ok { postgres, clickhouse, r2, openrouter, githubApp }

/-- Encode a `ProbeTarget` as JSON. -/
def ProbeTarget.toJson (t : ProbeTarget) : Json :=
  Json.str t.toString

/-- Encode a `ProbeStatus` as JSON. -/
def ProbeStatus.toJson : ProbeStatus → Json
  | .ok           => Json.mkObj [("kind", Json.str "ok")]
  | .failed msg   => Json.mkObj [("kind", Json.str "failed"), ("reason", Json.str msg)]
  | .skipped msg  => Json.mkObj [("kind", Json.str "skipped"), ("reason", Json.str msg)]

/-- Encode a `ProbeResult` as JSON. -/
def ProbeResult.toJson (r : ProbeResult) : Json :=
  Json.mkObj
    [ ("target", r.target.toJson)
    , ("read_only", Json.bool r.readOnly)
    , ("status", r.status.toJson)
    , ("detail", Json.str r.detail) ]

/-- Encode a `ProbeSummary` as JSON. -/
def ProbeSummary.toJson (s : ProbeSummary) : Json :=
  Json.mkObj
    [ ("ready", Json.bool s.ready)
    , ("ok_count", (s.okCount : Json))
    , ("fail_count", (s.failCount : Json))
    , ("results", Json.arr (s.results.map ProbeResult.toJson).toArray) ]

/-! ## Theorems -/

/-- `allTargets` enumerates exactly the 5 distinct S0 targets. -/
theorem allTargets_spec : allTargets.length = 5 ∧ allTargets.Nodup := by
  decide +kernel

/-- `validateSecretRef` refuses any inline secret literal with `.inlineSecretForbidden` (when non-empty). -/
theorem validateSecretRef_refuses_inline (t : ProbeTarget) (f v : String)
    (hne : v.isEmpty = false) (hsec : looksLikeInlineSecret v = true) :
    validateSecretRef t f v = .error (.inlineSecretForbidden t f) := by
  simp [validateSecretRef, hne, hsec]

/-- `validateSecretRef` never returns `.ok` on an inline secret literal. -/
theorem validateSecretRef_never_ok_inline (t : ProbeTarget) (f v : String)
    (hsec : looksLikeInlineSecret v = true) :
    validateSecretRef t f v ≠ .ok () := by
  intro h
  unfold validateSecretRef at h
  split at h
  · cases h
  · simp at h

/-- `validateSecretRef` never returns `.ok` on an empty string. -/
theorem validateSecretRef_never_ok_empty (t : ProbeTarget) (f v : String)
    (hemp : v.isEmpty = true) :
    validateSecretRef t f v ≠ .ok () := by
  intro h
  simp [validateSecretRef, hemp] at h

private theorem validatePostgres_ok_inv {c c' : PostgresProbeConfig}
    (h : validatePostgres c = .ok c') :
    c' = c ∧
    c.dsnRef.isEmpty = false ∧
    looksLikeInlineSecret c.dsnRef = false ∧
    isTlsSslMode c.sslMode = true := by
  unfold validatePostgres at h
  cases h1 : validateSecretRef .postgres "dsnRef" c.dsnRef with
  | error e => simp [h1, bind, Except.bind] at h
  | ok u =>
    simp only [h1, bind, Except.bind] at h
    unfold validateSecretRef at h1
    repeat (split at h1 <;> try cases h1)
    rename_i hne hsec
    repeat (split at h <;> try cases h)
    rename_i hssl_ne htls
    simp only [Bool.not_eq_true, Bool.not_eq_false'] at hne hsec hssl_ne htls
    exact ⟨rfl, hne, hsec, htls⟩

private theorem validateClickHouse_ok_inv {c c' : ClickHouseProbeConfig}
    (h : validateClickHouse c = .ok c') :
    c' = c ∧
    c.endpoint.isEmpty = false ∧
    isHttpEndpoint c.endpoint = true ∧
    c.user.isEmpty = false ∧
    c.database.isEmpty = false ∧
    c.secretRef.isEmpty = false ∧
    looksLikeInlineSecret c.secretRef = false := by
  unfold validateClickHouse at h
  repeat (split at h <;> try cases h)
  rename_i he1 he2 hu hd
  cases hsec : validateSecretRef .clickhouse "secretRef" c.secretRef with
  | error e => simp [hsec, bind, Except.bind] at h
  | ok u =>
    simp only [hsec, bind, Except.bind] at h
    cases h
    unfold validateSecretRef at hsec
    repeat (split at hsec <;> try cases hsec)
    rename_i hne hl
    simp only [Bool.not_eq_true, Bool.not_eq_false'] at he1 he2 hu hd hne hl
    exact ⟨rfl, he1, he2, hu, hd, hne, hl⟩

private theorem validateR2_ok_inv {c c' : R2ProbeConfig}
    (h : validateR2 c = .ok c') :
    c' = c ∧
    c.endpoint.isEmpty = false ∧
    isHttpEndpoint c.endpoint = true ∧
    c.bucket.isEmpty = false ∧
    c.accessKeyRef.isEmpty = false ∧
    looksLikeInlineSecret c.accessKeyRef = false ∧
    c.secretKeyRef.isEmpty = false ∧
    looksLikeInlineSecret c.secretKeyRef = false := by
  unfold validateR2 at h
  repeat (split at h <;> try cases h)
  rename_i he1 he2 hb
  cases ha : validateSecretRef .r2 "accessKeyRef" c.accessKeyRef with
  | error e => simp [ha, bind, Except.bind] at h
  | ok u =>
    simp only [ha, bind, Except.bind] at h
    cases hs : validateSecretRef .r2 "secretKeyRef" c.secretKeyRef with
    | error e => simp [hs] at h
    | ok u2 =>
      simp only [hs] at h
      cases h
      unfold validateSecretRef at ha hs
      repeat (split at ha <;> try cases ha)
      repeat (split at hs <;> try cases hs)
      rename_i hane hal hsne hsl
      simp only [Bool.not_eq_true, Bool.not_eq_false'] at he1 he2 hb hane hal hsne hsl
      exact ⟨rfl, he1, he2, hb, hane, hal, hsne, hsl⟩

private theorem validateOpenRouter_ok_inv {c c' : OpenRouterProbeConfig}
    (h : validateOpenRouter c = .ok c') :
    c' = c ∧
    c.endpoint.isEmpty = false ∧
    isHttpEndpoint c.endpoint = true ∧
    c.workspaceId.isEmpty = false ∧
    c.managementKeyRef.isEmpty = false ∧
    looksLikeInlineSecret c.managementKeyRef = false := by
  unfold validateOpenRouter at h
  repeat (split at h <;> try cases h)
  rename_i he1 he2 hw
  cases hm : validateSecretRef .openrouter "managementKeyRef" c.managementKeyRef with
  | error e => simp [hm, bind, Except.bind] at h
  | ok u =>
    simp only [hm, bind, Except.bind] at h
    cases h
    unfold validateSecretRef at hm
    repeat (split at hm <;> try cases hm)
    rename_i hne hl
    simp only [Bool.not_eq_true, Bool.not_eq_false'] at he1 he2 hw hne hl
    exact ⟨rfl, he1, he2, hw, hne, hl⟩

private theorem validateGitHubApp_ok_inv {c c' : GitHubAppProbeConfig}
    (h : validateGitHubApp c = .ok c') :
    c' = c ∧
    c.apiEndpoint.isEmpty = false ∧
    isHttpEndpoint c.apiEndpoint = true ∧
    c.appId.isEmpty = false ∧
    c.installationId.isEmpty = false ∧
    c.repository.isEmpty = false ∧
    c.pemSecretRef.isEmpty = false ∧
    looksLikeInlineSecret c.pemSecretRef = false := by
  unfold validateGitHubApp at h
  repeat (split at h <;> try cases h)
  rename_i he1 he2 ha hi hr
  cases hp : validateSecretRef .githubApp "pemSecretRef" c.pemSecretRef with
  | error e => simp [hp, bind, Except.bind] at h
  | ok u =>
    simp only [hp, bind, Except.bind] at h
    cases h
    unfold validateSecretRef at hp
    repeat (split at hp <;> try cases hp)
    rename_i hne hl
    simp only [Bool.not_eq_true, Bool.not_eq_false'] at he1 he2 ha hi hr hne hl
    exact ⟨rfl, he1, he2, ha, hi, hr, hne, hl⟩

/-- **Fail-closed inline-secret guard**: if any secret-reference field in `CloudProbeConfig` holds an
inline secret literal, `validateConfig` never accepts the configuration. -/
theorem validateConfig_refuses_inline_secret (cfg : CloudProbeConfig)
    (hbad :
      looksLikeInlineSecret cfg.postgres.dsnRef = true ∨
      looksLikeInlineSecret cfg.clickhouse.secretRef = true ∨
      looksLikeInlineSecret cfg.r2.accessKeyRef = true ∨
      looksLikeInlineSecret cfg.r2.secretKeyRef = true ∨
      looksLikeInlineSecret cfg.openrouter.managementKeyRef = true ∨
      looksLikeInlineSecret cfg.githubApp.pemSecretRef = true) :
    ∀ c, validateConfig cfg ≠ .ok c := by
  intro c hok
  unfold validateConfig at hok
  cases hpg : validatePostgres cfg.postgres with
  | error e => simp [hpg, bind, Except.bind] at hok
  | ok pg =>
    simp only [hpg, bind, Except.bind] at hok
    cases hch : validateClickHouse cfg.clickhouse with
    | error e => simp [hch] at hok
    | ok ch =>
      simp only [hch] at hok
      cases hr2 : validateR2 cfg.r2 with
      | error e => simp [hr2] at hok
      | ok r2 =>
        simp only [hr2] at hok
        cases hor : validateOpenRouter cfg.openrouter with
        | error e => simp [hor] at hok
        | ok or_ =>
          simp only [hor] at hok
          cases hgh : validateGitHubApp cfg.githubApp with
          | error e => simp [hgh] at hok
          | ok gh =>
            obtain ⟨_, _, hpg_s, _⟩ := validatePostgres_ok_inv hpg
            obtain ⟨_, _, _, _, _, _, hch_s⟩ := validateClickHouse_ok_inv hch
            obtain ⟨_, _, _, _, _, hr2a_s, _, hr2s_s⟩ := validateR2_ok_inv hr2
            obtain ⟨_, _, _, _, _, hor_s⟩ := validateOpenRouter_ok_inv hor
            obtain ⟨_, _, _, _, _, _, _, hgh_s⟩ := validateGitHubApp_ok_inv hgh
            rcases hbad with h | h | h | h | h | h
            · rw [h] at hpg_s; cases hpg_s
            · rw [h] at hch_s; cases hch_s
            · rw [h] at hr2a_s; cases hr2a_s
            · rw [h] at hr2s_s; cases hr2s_s
            · rw [h] at hor_s; cases hor_s
            · rw [h] at hgh_s; cases hgh_s

/-- **All-targets completeness (`allReady_requires_all_five_targets`)**: when `allReady results = true`,
every one of the 5 `allTargets` has a passing, strictly read-only result in `results`. -/
theorem allReady_requires_all_five_targets (results : List ProbeResult)
    (h : allReady results = true) :
    ∀ t ∈ allTargets, ∃ r ∈ results, r.target = t ∧ r.status = .ok ∧ r.readOnly = true := by
  intro t ht
  simp only [allReady, Bool.and_eq_true, List.all_eq_true] at h
  have hall := h.1 t ht
  simp only [List.any_eq_true] at hall
  obtain ⟨r, hr, hpred⟩ := hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨r, hr, hpred.1.1, hpred.1.2, hpred.2⟩

/-- **Fail-closed on any failure/skip**: if any result has `status ≠ .ok`, `allReady` is `false`. -/
theorem allReady_false_on_non_ok (results : List ProbeResult) (r : ProbeResult)
    (hr : r ∈ results) (hbad : r.status ≠ .ok) :
    allReady results = false := by
  by_cases h : allReady results = true
  · exfalso
    simp only [allReady, Bool.and_eq_true, List.all_eq_true] at h
    have hmem := h.2 r hr
    simp only [beq_iff_eq] at hmem
    exact hbad hmem.1
  · simp_all

/-- **Read-only enforcement**: if any result has `readOnly = false`, `allReady` is `false`. -/
theorem allReady_false_on_non_readonly (results : List ProbeResult) (r : ProbeResult)
    (hr : r ∈ results) (hro : r.readOnly = false) :
    allReady results = false := by
  by_cases h : allReady results = true
  · exfalso
    simp only [allReady, Bool.and_eq_true, List.all_eq_true] at h
    have hmem := h.2 r hr
    simp only [beq_iff_eq] at hmem
    rw [hro] at hmem
    cases hmem.2
  · simp_all

/-- **`summarize.ready` agrees with `allReady`**. -/
theorem summarize_ready_eq_allReady (results : List ProbeResult) :
    (summarize results).ready = allReady results := rfl

/-! ## Non-Vacuity Witnesses -/

private def sampleConfig : CloudProbeConfig :=
  { postgres :=
      { dsnRef := "secrets-store:pg-read-dsn"
      , sslMode := "require"
      , requirePgmq := true }
  , clickhouse :=
      { endpoint := "https://localhost:8443"
      , user := "probe_reader"
      , secretRef := "secrets-store:ch-probe-pass"
      , database := "default" }
  , r2 :=
      { endpoint := "https://localhost:9000"
      , bucket := "lung-evidence"
      , accessKeyRef := "secrets-store:r2-access-key"
      , secretKeyRef := "secrets-store:r2-secret-key" }
  , openrouter :=
      { endpoint := "https://localhost:8080/api/v1"
      , workspaceId := "ws-001"
      , managementKeyRef := "secrets-store:or-mgmt-key" }
  , githubApp :=
      { apiEndpoint := "https://localhost:8444"
      , appId := "app-100"
      , installationId := "inst-200"
      , pemSecretRef := "secrets-store:forge-app-pem"
      , repository := "org/repo-a" } }

private def sampleOkResults : List ProbeResult :=
  [ { target := .postgres,   readOnly := true, status := .ok, detail := "pgmq ok" }
  , { target := .clickhouse, readOnly := true, status := .ok, detail := "SELECT 1 ok" }
  , { target := .r2,         readOnly := true, status := .ok, detail := "HEAD ok" }
  , { target := .openrouter, readOnly := true, status := .ok, detail := "workspace ok" }
  , { target := .githubApp,  readOnly := true, status := .ok, detail := "jwt dry-sign ok" } ]

-- Witness: valid S0 configuration passes validateConfig.
example : validateConfig sampleConfig = .ok sampleConfig := by decide +kernel

-- Witness: inline PEM in githubApp.pemSecretRef is refused with inlineSecretForbidden.
example :
    validateConfig { sampleConfig with
      githubApp := { sampleConfig.githubApp with pemSecretRef := "-----BEGIN RSA PRIVATE KEY-----" } } =
      .error (.inlineSecretForbidden .githubApp "pemSecretRef") := by decide +kernel

-- Witness: inline Postgres URL in dsnRef is refused with inlineSecretForbidden.
example :
    validateConfig { sampleConfig with
      postgres := { sampleConfig.postgres with dsnRef := "postgres://user:pass@host/db" } } =
      .error (.inlineSecretForbidden .postgres "dsnRef") := by decide +kernel

-- Witness: insecure Postgres sslMode is refused.
example :
    validateConfig { sampleConfig with
      postgres := { sampleConfig.postgres with sslMode := "disable" } } =
      .error (.invalidSslMode "disable") := by decide +kernel

-- Witness: all 5 read-only probes passing yields ready = true, okCount = 5, failCount = 0.
example :
    summarize sampleOkResults =
      { results := sampleOkResults, ready := true, okCount := 5, failCount := 0 } := by decide +kernel

-- Witness: one failed probe yields ready = false, okCount = 4, failCount = 1.
example :
    let partialFail :=
      { target := .clickhouse, readOnly := true, status := .failed "timeout", detail := "504" } ::
        sampleOkResults.filter (fun r => r.target != .clickhouse)
    (summarize partialFail).ready = false ∧
    (summarize partialFail).okCount = 4 ∧
    (summarize partialFail).failCount = 1 := by decide +kernel

-- Witness: missing any of the 5 targets (e.g. githubApp omitted) yields ready = false.
example :
    allReady (sampleOkResults.filter (fun r => r.target != .githubApp)) = false := by decide +kernel

-- Witness: a non-read-only probe result yields ready = false.
example :
    allReady ({ target := .r2, readOnly := false, status := .ok, detail := "write!" } ::
      sampleOkResults.filter (fun r => r.target != .r2)) = false := by decide +kernel

/-! ## Decoder and Renderer Theorems & Witnesses -/

private theorem reqObj_of {j : Json} {k : String} {v : Json}
    (h : j.getObjVal? k = .ok v) : reqObj j k = .ok v := by
  simp [reqObj, h]

private theorem reqStr_of {j : Json} {k s : String}
    (h : j.getObjVal? k = .ok (.str s)) : reqStr j k = .ok s := by
  simp [reqStr, h]

private theorem optStr_of {j : Json} {k s d : String}
    (h : j.getObjVal? k = .ok (.str s)) : optStr j k d = .ok s := by
  simp [optStr, h]

private theorem optBool_of {j : Json} {k : String} {b d : Bool}
    (h : j.getObjVal? k = .ok (.bool b)) : optBool j k d = .ok b := by
  simp [optBool, h]

/-- **JSON round-trip**: `decodeConfig` inverts `CloudProbeConfig.toJson` for every configuration. -/
theorem decodeConfig_toJson (cfg : CloudProbeConfig) :
    decodeConfig cfg.toJson = .ok cfg := by
  have hpg : reqObj cfg.toJson "postgres" = .ok cfg.postgres.toJson :=
    reqObj_of (LungSpec.Records.mkObj_get _ ["postgres", "clickhouse", "r2", "openrouter", "github_app"]
      rfl (by decide) (by simp))
  have hch : reqObj cfg.toJson "clickhouse" = .ok cfg.clickhouse.toJson :=
    reqObj_of (LungSpec.Records.mkObj_get _ ["postgres", "clickhouse", "r2", "openrouter", "github_app"]
      rfl (by decide) (by simp))
  have hr2 : reqObj cfg.toJson "r2" = .ok cfg.r2.toJson :=
    reqObj_of (LungSpec.Records.mkObj_get _ ["postgres", "clickhouse", "r2", "openrouter", "github_app"]
      rfl (by decide) (by simp))
  have hor : reqObj cfg.toJson "openrouter" = .ok cfg.openrouter.toJson :=
    reqObj_of (LungSpec.Records.mkObj_get _ ["postgres", "clickhouse", "r2", "openrouter", "github_app"]
      rfl (by decide) (by simp))
  have hgh : reqObj cfg.toJson "github_app" = .ok cfg.githubApp.toJson :=
    reqObj_of (LungSpec.Records.mkObj_get _ ["postgres", "clickhouse", "r2", "openrouter", "github_app"]
      rfl (by decide) (by simp))
  have pg1 : reqStr cfg.postgres.toJson "dsn_ref" = .ok cfg.postgres.dsnRef :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["dsn_ref", "ssl_mode", "require_pgmq"]
      rfl (by decide) (by simp))
  have pg2 : optStr cfg.postgres.toJson "ssl_mode" "require" = .ok cfg.postgres.sslMode :=
    optStr_of (LungSpec.Records.mkObj_get _ ["dsn_ref", "ssl_mode", "require_pgmq"]
      rfl (by decide) (by simp))
  have pg3 : optBool cfg.postgres.toJson "require_pgmq" true = .ok cfg.postgres.requirePgmq :=
    optBool_of (LungSpec.Records.mkObj_get _ ["dsn_ref", "ssl_mode", "require_pgmq"]
      rfl (by decide) (by simp))
  have ch1 : reqStr cfg.clickhouse.toJson "endpoint" = .ok cfg.clickhouse.endpoint :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "user", "secret_ref", "database"]
      rfl (by decide) (by simp))
  have ch2 : reqStr cfg.clickhouse.toJson "user" = .ok cfg.clickhouse.user :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "user", "secret_ref", "database"]
      rfl (by decide) (by simp))
  have ch3 : reqStr cfg.clickhouse.toJson "secret_ref" = .ok cfg.clickhouse.secretRef :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "user", "secret_ref", "database"]
      rfl (by decide) (by simp))
  have ch4 : reqStr cfg.clickhouse.toJson "database" = .ok cfg.clickhouse.database :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "user", "secret_ref", "database"]
      rfl (by decide) (by simp))
  have r21 : reqStr cfg.r2.toJson "endpoint" = .ok cfg.r2.endpoint :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "access_key_ref", "secret_key_ref"]
      rfl (by decide) (by simp))
  have r22 : reqStr cfg.r2.toJson "bucket" = .ok cfg.r2.bucket :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "access_key_ref", "secret_key_ref"]
      rfl (by decide) (by simp))
  have r23 : reqStr cfg.r2.toJson "access_key_ref" = .ok cfg.r2.accessKeyRef :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "access_key_ref", "secret_key_ref"]
      rfl (by decide) (by simp))
  have r24 : reqStr cfg.r2.toJson "secret_key_ref" = .ok cfg.r2.secretKeyRef :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "access_key_ref", "secret_key_ref"]
      rfl (by decide) (by simp))
  have or1 : reqStr cfg.openrouter.toJson "endpoint" = .ok cfg.openrouter.endpoint :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "workspace_id", "management_key_ref"]
      rfl (by decide) (by simp))
  have or2 : reqStr cfg.openrouter.toJson "workspace_id" = .ok cfg.openrouter.workspaceId :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "workspace_id", "management_key_ref"]
      rfl (by decide) (by simp))
  have or3 : reqStr cfg.openrouter.toJson "management_key_ref" = .ok cfg.openrouter.managementKeyRef :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "workspace_id", "management_key_ref"]
      rfl (by decide) (by simp))
  have gh1 : reqStr cfg.githubApp.toJson "api_endpoint" = .ok cfg.githubApp.apiEndpoint :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["api_endpoint", "app_id", "installation_id", "pem_secret_ref", "repository"]
      rfl (by decide) (by simp))
  have gh2 : reqStr cfg.githubApp.toJson "app_id" = .ok cfg.githubApp.appId :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["api_endpoint", "app_id", "installation_id", "pem_secret_ref", "repository"]
      rfl (by decide) (by simp))
  have gh3 : reqStr cfg.githubApp.toJson "installation_id" = .ok cfg.githubApp.installationId :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["api_endpoint", "app_id", "installation_id", "pem_secret_ref", "repository"]
      rfl (by decide) (by simp))
  have gh4 : reqStr cfg.githubApp.toJson "pem_secret_ref" = .ok cfg.githubApp.pemSecretRef :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["api_endpoint", "app_id", "installation_id", "pem_secret_ref", "repository"]
      rfl (by decide) (by simp))
  have gh5 : reqStr cfg.githubApp.toJson "repository" = .ok cfg.githubApp.repository :=
    reqStr_of (LungSpec.Records.mkObj_get _ ["api_endpoint", "app_id", "installation_id", "pem_secret_ref", "repository"]
      rfl (by decide) (by simp))
  simp [decodeConfig, hpg, hch, hr2, hor, hgh, pg1, pg2, pg3, ch1, ch2, ch3, ch4,
    r21, r22, r23, r24, or1, or2, or3, gh1, gh2, gh3, gh4, gh5, bind, Except.bind]


/-- **Fail-closed on missing target section**: if any of the 5 required target keys is absent from
`j`, `decodeConfig j` never succeeds. -/
theorem decodeConfig_refuses_missing_section (j : Json)
    (hmiss :
      (∃ e, j.getObjVal? "postgres" = .error e) ∨
      (∃ e, j.getObjVal? "clickhouse" = .error e) ∨
      (∃ e, j.getObjVal? "r2" = .error e) ∨
      (∃ e, j.getObjVal? "openrouter" = .error e) ∨
      (∃ e, j.getObjVal? "github_app" = .error e)) :
    ∀ cfg, decodeConfig j ≠ .ok cfg := by
  intro cfg hok
  unfold decodeConfig at hok
  rcases hmiss with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · simp [reqObj, h, bind, Except.bind] at hok
  · cases hpg : j.getObjVal? "postgres" <;> simp [reqObj, hpg, h, bind, Except.bind] at hok
  · cases hpg : j.getObjVal? "postgres" <;> cases hch : j.getObjVal? "clickhouse" <;>
      simp [reqObj, hpg, hch, h, bind, Except.bind] at hok
  · cases hpg : j.getObjVal? "postgres" <;> cases hch : j.getObjVal? "clickhouse" <;>
      cases hr2 : j.getObjVal? "r2" <;>
      simp [reqObj, hpg, hch, hr2, h, bind, Except.bind] at hok
  · cases hpg : j.getObjVal? "postgres" <;> cases hch : j.getObjVal? "clickhouse" <;>
      cases hr2 : j.getObjVal? "r2" <;> cases hor : j.getObjVal? "openrouter" <;>
      simp [reqObj, hpg, hch, hr2, hor, h, bind, Except.bind] at hok

/-- **Fail-closed on non-object JSON**: `decodeConfig` refuses any non-object JSON value. -/
theorem decodeConfig_refuses_non_object (j : Json) (hno : ∀ m, j ≠ .obj m) :
    ∀ cfg, decodeConfig j ≠ .ok cfg := by
  apply decodeConfig_refuses_missing_section
  left
  refine ⟨"object expected", ?_⟩
  cases j with
  | obj m => exact absurd rfl (hno m)
  | null => rfl
  | bool _ => rfl
  | num _ => rfl
  | str _ => rfl
  | arr _ => rfl

/-- `ProbeRefusal.message` always produces a non-empty operator diagnostic. -/
theorem probeRefusal_message_nonempty (r : ProbeRefusal) : r.message ≠ "" := by
  intro h
  have hlen : r.message.length = 0 := by rw [h]; rfl
  cases r <;> simp [ProbeRefusal.message] at hlen

/-- `ProbeStatus.label` returns `"ok"` if and only if the status is `.ok`. -/
theorem probeStatus_label_ok_iff (s : ProbeStatus) : s.label = "ok" ↔ s = .ok := by
  constructor
  · intro h
    cases s with
    | ok => rfl
    | failed r =>
      have hlen : (ProbeStatus.failed r).label.length = 2 := by rw [h]; rfl
      have h8 : ("failed (" : String).length = 8 := rfl
      simp [ProbeStatus.label, String.length_append, h8] at hlen
      omega
    | skipped r =>
      have hlen : (ProbeStatus.skipped r).label.length = 2 := by rw [h]; rfl
      have h9 : ("skipped (" : String).length = 9 := rfl
      simp [ProbeStatus.label, String.length_append, h9] at hlen
      omega
  · intro h
    rw [h]
    rfl

-- Witness: decodeConfig inverts sampleConfig.toJson.
example : decodeConfig sampleConfig.toJson = .ok sampleConfig := by decide +kernel

-- Witness: decodeConfig applies documented Postgres defaults when ssl_mode and require_pgmq are omitted.
example :
    let minimalJson := Json.mkObj
      [ ("postgres", Json.mkObj [("dsn_ref", Json.str "secrets-store:pg-read-dsn")])
      , ("clickhouse", sampleConfig.clickhouse.toJson)
      , ("r2", sampleConfig.r2.toJson)
      , ("openrouter", sampleConfig.openrouter.toJson)
      , ("github_app", sampleConfig.githubApp.toJson) ]
    decodeConfig minimalJson = .ok sampleConfig := by decide +kernel

-- Witness: decodeConfig refuses missing target section.
example :
    let missingGh := Json.mkObj
      [ ("postgres", sampleConfig.postgres.toJson)
      , ("clickhouse", sampleConfig.clickhouse.toJson)
      , ("r2", sampleConfig.r2.toJson)
      , ("openrouter", sampleConfig.openrouter.toJson) ]
    decodeConfig missingGh = .error "missing object field 'github_app'" := by decide +kernel

-- Witness: decodeConfig refuses invalid boolean field.
example :
    let badBool := Json.mkObj
      [ ("postgres", Json.mkObj
          [ ("dsn_ref", Json.str "secrets-store:pg-read-dsn")
          , ("require_pgmq", Json.str "yes") ])
      , ("clickhouse", sampleConfig.clickhouse.toJson)
      , ("r2", sampleConfig.r2.toJson)
      , ("openrouter", sampleConfig.openrouter.toJson)
      , ("github_app", sampleConfig.githubApp.toJson) ]
    decodeConfig badBool = .error "invalid boolean field 'require_pgmq'" := by decide +kernel

-- Witness: ProbeRefusal.message formats inlineSecretForbidden clearly.
example :
    (ProbeRefusal.inlineSecretForbidden .githubApp "pemSecretRef").message =
      "refused github_app config: inline secret forbidden in 'pemSecretRef' (must be a secret reference)" := by
  decide +kernel

-- Witness: ProbeStatus.label formats ok, failed, and skipped.
example :
    ProbeStatus.ok.label = "ok" ∧
    (ProbeStatus.failed "timeout").label = "failed (timeout)" ∧
    (ProbeStatus.skipped "disabled").label = "skipped (disabled)" := by
  decide +kernel

/-! ## Pure Probe Helper, Postgres Rule, and Dispatch Theorems & Witnesses -/

/-- `trimSlash` strips trailing `'/'` characters via `trimSlash.strip`. -/
theorem trimSlash_strip_slash (cs : List Char) :
    trimSlash.strip ('/' :: cs) = trimSlash.strip cs := rfl

/-- `trimSlash` on a string without leading/trailing whitespace and no trailing `'/'`
is `String.ofList (trimSlash.strip s.trimAscii.toString.toList.reverse).reverse`. -/
theorem trimSlash_def (s : String) :
    trimSlash s = String.ofList (trimSlash.strip s.trimAscii.toString.toList.reverse).reverse := rfl

/-- `redactSecret` with an empty secret leaves the input text unchanged. -/
theorem redactSecret_empty (s : String) :
    redactSecret "" s = s := rfl

/-- `redactSecret` with a non-empty secret delegates to `String.replace`. -/
theorem redactSecret_nonempty (secret s : String) (hne : secret.isEmpty = false) :
    redactSecret secret s = s.replace secret "<redacted>" := by
  simp [redactSecret, hne]

/-- `mkFailed` always produces a strictly read-only `.failed` result for `target`. -/
theorem mkFailed_spec (target : ProbeTarget) (reason detail : String) :
    (mkFailed target reason detail).target = target ∧
    (mkFailed target reason detail).readOnly = true ∧
    (mkFailed target reason detail).status = .failed reason := ⟨rfl, rfl, rfl⟩

/-- `mkOk` always produces a strictly read-only `.ok` result for `target`. -/
theorem mkOk_spec (target : ProbeTarget) (detail : String) :
    (mkOk target detail).target = target ∧
    (mkOk target detail).readOnly = true ∧
    (mkOk target detail).status = .ok := ⟨rfl, rfl, rfl⟩

/-- `postgresProbeSql` selects the `pg_extension` query iff `requirePgmq = true`. -/
theorem postgresProbeSql_cases :
    postgresProbeSql true = "SELECT 1 FROM pg_extension WHERE extname = 'pgmq';" ∧
    postgresProbeSql false = "SELECT 1;" := ⟨rfl, rfl⟩

/-- `decidePostgresOutput` always returns a strictly read-only `.postgres` result. -/
theorem decidePostgresOutput_readOnly (requirePgmq : Bool) (dsn : String)
    (exitCode : Nat) (stdout stderr : String) :
    (decidePostgresOutput requirePgmq dsn exitCode stdout stderr).target = .postgres ∧
    (decidePostgresOutput requirePgmq dsn exitCode stdout stderr).readOnly = true := by
  unfold decidePostgresOutput
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- `decidePostgresOutput` fails closed on any non-zero exit code. -/
theorem decidePostgresOutput_nonzero_fails (requirePgmq : Bool) (dsn : String)
    (exitCode : Nat) (stdout stderr : String) (hnz : exitCode ≠ 0) :
    ∃ reason, (decidePostgresOutput requirePgmq dsn exitCode stdout stderr).status = .failed reason := by
  have hne : (exitCode != 0) = true := by simp [hnz]
  simp only [decidePostgresOutput, hne, ↓reduceIte, mkFailed]
  exact ⟨_, rfl⟩

/-- `decidePostgresOutput` fails closed when `requirePgmq = true`, exit code is 0, and stdout is empty after trimming. -/
theorem decidePostgresOutput_pgmq_empty_fails (dsn stdout stderr : String)
    (hemp : stdout.trimAscii.isEmpty = true) :
    decidePostgresOutput true dsn 0 stdout stderr =
      mkFailed .postgres "pgmq extension not installed" := by
  simp [decidePostgresOutput, hemp]

/-- `decidePostgresOutput` succeeds when exit code is 0 and `requirePgmq = false`. -/
theorem decidePostgresOutput_ok_no_pgmq (dsn stdout stderr : String) :
    decidePostgresOutput false dsn 0 stdout stderr = mkOk .postgres "select 1 ok" := by
  simp [decidePostgresOutput]

/-- `dispatchTarget` fails closed with `.error r` when Postgres config validation refuses. -/
theorem dispatchTarget_postgres_refuses {m : Type → Type} [Monad m]
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) (r : ProbeRefusal)
    (hbad : validatePostgres cfg.postgres = .error r) :
    dispatchTarget runPg runCh runR2 runOr runGh cfg .postgres = pure (.error r) := by
  simp [dispatchTarget, hbad]

/-- `dispatchTarget` fails closed with `.error r` when ClickHouse config validation refuses. -/
theorem dispatchTarget_clickhouse_refuses {m : Type → Type} [Monad m]
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) (r : ProbeRefusal)
    (hbad : validateClickHouse cfg.clickhouse = .error r) :
    dispatchTarget runPg runCh runR2 runOr runGh cfg .clickhouse = pure (.error r) := by
  simp [dispatchTarget, hbad]

/-- `dispatchTarget` fails closed with `.error r` when R2 config validation refuses. -/
theorem dispatchTarget_r2_refuses {m : Type → Type} [Monad m]
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) (r : ProbeRefusal)
    (hbad : validateR2 cfg.r2 = .error r) :
    dispatchTarget runPg runCh runR2 runOr runGh cfg .r2 = pure (.error r) := by
  simp [dispatchTarget, hbad]

/-- `dispatchTarget` fails closed with `.error r` when OpenRouter config validation refuses. -/
theorem dispatchTarget_openrouter_refuses {m : Type → Type} [Monad m]
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) (r : ProbeRefusal)
    (hbad : validateOpenRouter cfg.openrouter = .error r) :
    dispatchTarget runPg runCh runR2 runOr runGh cfg .openrouter = pure (.error r) := by
  simp [dispatchTarget, hbad]

/-- `dispatchTarget` fails closed with `.error r` when GitHub App config validation refuses. -/
theorem dispatchTarget_githubApp_refuses {m : Type → Type} [Monad m]
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) (r : ProbeRefusal)
    (hbad : validateGitHubApp cfg.githubApp = .error r) :
    dispatchTarget runPg runCh runR2 runOr runGh cfg .githubApp = pure (.error r) := by
  simp [dispatchTarget, hbad]

/-- `dispatchValidated` routes each `ProbeTarget` to its exact handler. -/
theorem dispatchValidated_routes {m : Type → Type}
    (runPg : PostgresProbeConfig → m ProbeResult)
    (runCh : ClickHouseProbeConfig → m ProbeResult)
    (runR2 : R2ProbeConfig → m ProbeResult)
    (runOr : OpenRouterProbeConfig → m ProbeResult)
    (runGh : GitHubAppProbeConfig → m ProbeResult)
    (cfg : CloudProbeConfig) :
    dispatchValidated runPg runCh runR2 runOr runGh cfg .postgres = runPg cfg.postgres ∧
    dispatchValidated runPg runCh runR2 runOr runGh cfg .clickhouse = runCh cfg.clickhouse ∧
    dispatchValidated runPg runCh runR2 runOr runGh cfg .r2 = runR2 cfg.r2 ∧
    dispatchValidated runPg runCh runR2 runOr runGh cfg .openrouter = runOr cfg.openrouter ∧
    dispatchValidated runPg runCh runR2 runOr runGh cfg .githubApp = runGh cfg.githubApp :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Non-vacuity witnesses for trimSlash, redactSecret, postgresProbeSql, decidePostgresOutput, and dispatch.
example : trimSlash.strip ['/', '/', 'x'] = ['x'] := by decide +kernel

example : redactSecret "" "hello" = "hello" := redactSecret_empty "hello"

example : postgresPsqlArgs "pg-dsn" true =
    #["-X", "-q", "-t", "-A", "-v", "ON_ERROR_STOP=1", "-d", "pg-dsn", "-c",
      "SELECT 1 FROM pg_extension WHERE extname = 'pgmq';"] := by
  decide +kernel

example :
    ∃ reason, (decidePostgresOutput true "" 1 "" "").status = .failed reason :=
  decidePostgresOutput_nonzero_fails true "" 1 "" "" (by decide)

example :
    decidePostgresOutput false "pg-secret-dsn" 0 "1\n" "" =
      mkOk .postgres "select 1 ok" :=
  decidePostgresOutput_ok_no_pgmq "pg-secret-dsn" "1\n" ""

example :
    dispatchTarget (m := Id)
      (fun _ => mkOk .postgres "pgmq ok")
      (fun _ => mkOk .clickhouse "SELECT 1 ok")
      (fun _ => mkOk .r2 "ok")
      (fun _ => mkOk .openrouter "ok")
      (fun _ => mkOk .githubApp "ok")
      { sampleConfig with postgres := { sampleConfig.postgres with sslMode := "disable" } }
      .postgres = .error (.invalidSslMode "disable") := by
  apply dispatchTarget_postgres_refuses
  decide +kernel

example :
    dispatchValidated (m := Id)
      (fun _ => mkOk .postgres "pgmq ok")
      (fun _ => mkOk .clickhouse "SELECT 1 ok")
      (fun _ => mkOk .r2 "ok")
      (fun _ => mkOk .openrouter "ok")
      (fun _ => mkOk .githubApp "ok")
      sampleConfig .clickhouse = mkOk .clickhouse "SELECT 1 ok" := rfl

/-! ## HTTP Probe Request & JSON Response Theorems & Witnesses -/

/-- `clickHouseRequest` uses read-only `POST` with `SELECT 1`, `X-ClickHouse-User`/`X-ClickHouse-Key` headers,
and `trimSlash c.endpoint`. -/
theorem clickHouseRequest_spec (c : ClickHouseProbeConfig) (secret : String) :
    (clickHouseRequest c secret).method = "POST" ∧
    (clickHouseRequest c secret).url = s!"{trimSlash c.endpoint}/?database={c.database}" ∧
    (clickHouseRequest c secret).headers = s!"X-ClickHouse-User: {c.user}\nX-ClickHouse-Key: {secret}" ∧
    (clickHouseRequest c secret).contentType = "text/plain" ∧
    (clickHouseRequest c secret).body = "SELECT 1" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `r2Request` uses read-only `GET` with `list-type=2&max-keys=1`, bearer/access-key headers,
and empty body. -/
theorem r2Request_spec (c : R2ProbeConfig) (accessKey secretKey : String) :
    (r2Request c accessKey secretKey).method = "GET" ∧
    (r2Request c accessKey secretKey).url = s!"{trimSlash c.endpoint}/{c.bucket}?list-type=2&max-keys=1" ∧
    (r2Request c accessKey secretKey).headers = s!"Authorization: Bearer {secretKey}\nX-Access-Key-Id: {accessKey}" ∧
    (r2Request c accessKey secretKey).contentType = "" ∧
    (r2Request c accessKey secretKey).body = "" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `openRouterRequest` uses read-only `GET /keys`, bearer + workspace headers, and empty body. -/
theorem openRouterRequest_spec (c : OpenRouterProbeConfig) (mgmtKey : String) :
    (openRouterRequest c mgmtKey).method = "GET" ∧
    (openRouterRequest c mgmtKey).url = s!"{trimSlash c.endpoint}/keys" ∧
    (openRouterRequest c mgmtKey).headers = s!"Authorization: Bearer {mgmtKey}\nX-Workspace-Id: {c.workspaceId}" ∧
    (openRouterRequest c mgmtKey).contentType = "application/json" ∧
    (openRouterRequest c mgmtKey).body = "" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `githubAppRequest` uses read-only `GET /app/installations/{id}` with GitHub JSON headers and empty body. -/
theorem githubAppRequest_spec (c : GitHubAppProbeConfig) :
    (githubAppRequest c).method = "GET" ∧
    (githubAppRequest c).url = s!"{trimSlash c.apiEndpoint}/app/installations/{c.installationId}" ∧
    (githubAppRequest c).headers = "Accept: application/vnd.github+json\nUser-Agent: lung-cloud-probe" ∧
    (githubAppRequest c).contentType = "application/json" ∧
    (githubAppRequest c).body = "" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `parseJsonProbeResponse` always returns a strictly read-only `ProbeResult` for `target`. -/
theorem parseJsonProbeResponse_readOnly (target : ProbeTarget) (okDetail raw : String) :
    (parseJsonProbeResponse target okDetail raw).target = target ∧
    (parseJsonProbeResponse target okDetail raw).readOnly = true := by
  unfold parseJsonProbeResponse
  cases Json.parse raw with
  | ok _    => exact ⟨rfl, rfl⟩
  | error _ => exact ⟨rfl, rfl⟩

/-- `parseJsonProbeResponse` returns `mkOk target okDetail` when `Json.parse raw` succeeds. -/
theorem parseJsonProbeResponse_ok (target : ProbeTarget) (okDetail raw : String) (j : Json)
    (hp : Json.parse raw = .ok j) :
    parseJsonProbeResponse target okDetail raw = mkOk target okDetail := by
  simp [parseJsonProbeResponse, hp]

/-- `parseJsonProbeResponse` fails closed with `"invalid JSON response"` when `Json.parse raw` fails. -/
theorem parseJsonProbeResponse_error (target : ProbeTarget) (okDetail raw err : String)
    (hp : Json.parse raw = .error err) :
    parseJsonProbeResponse target okDetail raw = mkFailed target "invalid JSON response" := by
  simp [parseJsonProbeResponse, hp]

-- Non-vacuity witnesses for HTTP probe requests and JSON response checks.
example :
    (clickHouseRequest sampleConfig.clickhouse "ch-secret").method = "POST" ∧
    (clickHouseRequest sampleConfig.clickhouse "ch-secret").contentType = "text/plain" ∧
    (clickHouseRequest sampleConfig.clickhouse "ch-secret").body = "SELECT 1" ∧
    (r2Request sampleConfig.r2 "ak" "sk").method = "GET" ∧
    (openRouterRequest sampleConfig.openrouter "or-key").contentType = "application/json" ∧
    (githubAppRequest sampleConfig.githubApp).headers =
      "Accept: application/vnd.github+json\nUser-Agent: lung-cloud-probe" := by
  decide +kernel

example :
    (∀ raw j, Json.parse raw = .ok j →
      parseJsonProbeResponse .openrouter "workspace ws-001 ok" raw =
        mkOk .openrouter "workspace ws-001 ok") ∧
    (∀ raw err, Json.parse raw = .error err →
      parseJsonProbeResponse .githubApp "installation inst-200 ok" raw =
        mkFailed .githubApp "invalid JSON response") :=
  ⟨fun raw j hp => parseJsonProbeResponse_ok .openrouter "workspace ws-001 ok" raw j hp,
   fun raw err hp => parseJsonProbeResponse_error .githubApp "installation inst-200 ok" raw err hp⟩

end LungSpec.CloudProbe
