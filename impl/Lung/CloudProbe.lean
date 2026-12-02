import LeanJson.Compat
import LungSpec.CloudProbe
import Lung.Http

/-! # `Lung.CloudProbe`: thin I/O adapter over `LungSpec.CloudProbe` (I-15 S0, **unwired**)

Thin I/O boundary implementing `LungSpec.CloudProbe.CloudProbePort IO` over injectable
`Transport`, `ProcRunner`, and `SecretResolver` seams:
* **Fail-closed pre-flight (`validateConfig`)**: `probeAllWith` validates all five target configs
  via `LungSpec.CloudProbe.validateConfig` and `probeTargetWith` validates the requested target
  before resolving any secret or touching the network or process runner.
* **Five strictly read-only S0 probes (`readOnly = true`)**:
  1. `postgres`: parameterised `psql` (`SELECT 1` / `pg_extension` `pgmq` check, TLS `sslMode`
     validated by spec).
  2. `clickhouse`: HTTP `POST` `SELECT 1` with `X-ClickHouse-User` / `X-ClickHouse-Key`.
  3. `r2`: HTTP `GET` bucket list check (`list-type=2&max-keys=1`, strictly read-only).
  4. `openrouter`: HTTP `GET` workspace key check with JSON response validation.
  5. `githubApp`: HTTP `GET` installation check with JSON response validation.
* **Secret redaction**: resolved credentials are never placed into `ProbeResult`, `ProbeRefusal`,
  or error strings.
* **`selfTest`**: offline conformance suite over mock seams (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: no machine, network address, project, forge, or person is
named. -/

namespace Lung.CloudProbe

open LeanJson.Compat
open LungSpec.CloudProbe

/-- HTTP transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`). -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Output of an invoked external process at the probe boundary. -/
structure ProcOutput where
  exitCode : Nat
  stdout   : String
  stderr   : String
  deriving DecidableEq, Repr

/-- Injectable process-runner seam (`cmd -> args -> cwd -> IO (Except String ProcOutput)`). -/
abbrev ProcRunner := String → Array String → Option String → IO (Except String ProcOutput)

/-- Default process runner backed by `IO.Process.output`. -/
def ioProcRunner : ProcRunner := fun cmd args cwd => do
  try
    let out ← IO.Process.output { cmd, args, cwd := cwd.map System.FilePath.mk }
    pure (.ok { exitCode := out.exitCode.toNat, stdout := out.stdout, stderr := out.stderr })
  catch e =>
    pure (.error (toString e))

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

/-- Adapter configuration for S0 read-only probes (all data; zero secrets). -/
structure AdapterConfig where
  psqlCmd   : String := "psql"
  timeoutMs : UInt32 := 15000
  deriving DecidableEq, Repr

private def trimSlash (s : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip s.trimAscii.toString.toList.reverse).reverse

/-- Redact a non-empty secret value from error text so it never leaks into a `ProbeResult`. -/
def redactSecret (secret s : String) : String :=
  if secret.isEmpty then s else s.replace secret "<redacted>"

private def mkFailed (target : ProbeTarget) (reason : String) (detail : String := "") : ProbeResult :=
  { target := target, readOnly := true, status := .failed reason, detail := detail }

private def mkOk (target : ProbeTarget) (detail : String) : ProbeResult :=
  { target := target, readOnly := true, status := .ok, detail := detail }

/-- Execute the read-only Postgres S0 probe (`psql` connect + optional `pgmq` check). -/
def probePostgres (runner : ProcRunner) (resolve : SecretResolver) (acfg : AdapterConfig)
    (c : PostgresProbeConfig) : IO ProbeResult := do
  match ← resolve c.dsnRef with
  | .error msg => pure (mkFailed .postgres s!"secret unavailable: {msg}" c.dsnRef)
  | .ok dsn =>
    let sql :=
      if c.requirePgmq then "SELECT 1 FROM pg_extension WHERE extname = 'pgmq';"
      else "SELECT 1;"
    let args : Array String :=
      #[ "-X", "-q", "-t", "-A", "-v", "ON_ERROR_STOP=1"
       , "-d", dsn, "-c", sql ]
    match ← runner acfg.psqlCmd args none with
    | .error err =>
      pure (mkFailed .postgres (redactSecret dsn err))
    | .ok out =>
      if out.exitCode != 0 then
        let errTxt := redactSecret dsn out.stderr.trimAscii.toString
        let reason := if errTxt.isEmpty then s!"psql exited {out.exitCode}" else s!"psql exited {out.exitCode}: {errTxt}"
        pure (mkFailed .postgres reason)
      else if c.requirePgmq && out.stdout.trimAscii.toString.isEmpty then
        pure (mkFailed .postgres "pgmq extension not installed")
      else
        pure (mkOk .postgres (if c.requirePgmq then "pgmq ok" else "select 1 ok"))

/-- Execute the read-only ClickHouse S0 probe (`SELECT 1`). -/
def probeClickHouse (tr : Transport) (resolve : SecretResolver) (acfg : AdapterConfig)
    (c : ClickHouseProbeConfig) : IO ProbeResult := do
  match ← resolve c.secretRef with
  | .error msg => pure (mkFailed .clickhouse s!"secret unavailable: {msg}" c.secretRef)
  | .ok secret =>
    let url := s!"{trimSlash c.endpoint}/?database={c.database}"
    let hdrs := s!"X-ClickHouse-User: {c.user}\nX-ClickHouse-Key: {secret}"
    try
      let _ ← tr "POST" url hdrs "text/plain" "SELECT 1" acfg.timeoutMs
      pure (mkOk .clickhouse "SELECT 1 ok")
    catch e =>
      pure (mkFailed .clickhouse (redactSecret secret (toString e)))

/-- Execute the read-only R2 / object-store S0 probe (`GET` bucket listing, `max-keys=1`). -/
def probeR2 (tr : Transport) (resolve : SecretResolver) (acfg : AdapterConfig)
    (c : R2ProbeConfig) : IO ProbeResult := do
  match ← resolve c.accessKeyRef with
  | .error msg => pure (mkFailed .r2 s!"access key unavailable: {msg}" c.accessKeyRef)
  | .ok accessKey =>
    match ← resolve c.secretKeyRef with
    | .error msg => pure (mkFailed .r2 s!"secret key unavailable: {msg}" c.secretKeyRef)
    | .ok secretKey =>
      let url := s!"{trimSlash c.endpoint}/{c.bucket}?list-type=2&max-keys=1"
      let hdrs := s!"Authorization: Bearer {secretKey}\nX-Access-Key-Id: {accessKey}"
      try
        let _ ← tr "GET" url hdrs "" "" acfg.timeoutMs
        pure (mkOk .r2 s!"bucket {c.bucket} ok")
      catch e =>
        let msg := redactSecret secretKey (redactSecret accessKey (toString e))
        pure (mkFailed .r2 msg)

/-- Execute the read-only OpenRouter workspace S0 probe (`GET /keys`). -/
def probeOpenRouter (tr : Transport) (resolve : SecretResolver) (acfg : AdapterConfig)
    (c : OpenRouterProbeConfig) : IO ProbeResult := do
  match ← resolve c.managementKeyRef with
  | .error msg => pure (mkFailed .openrouter s!"management key unavailable: {msg}" c.managementKeyRef)
  | .ok mgmtKey =>
    let url := s!"{trimSlash c.endpoint}/keys"
    let hdrs := s!"Authorization: Bearer {mgmtKey}\nX-Workspace-Id: {c.workspaceId}"
    try
      let resp ← tr "GET" url hdrs "application/json" "" acfg.timeoutMs
      match Json.parse resp with
      | .ok _ => pure (mkOk .openrouter s!"workspace {c.workspaceId} ok")
      | .error _ => pure (mkFailed .openrouter "invalid JSON response")
    catch e =>
      pure (mkFailed .openrouter (redactSecret mgmtKey (toString e)))

/-- Execute the read-only GitHub App S0 probe (`GET /app/installations/{id}`). -/
def probeGitHubApp (tr : Transport) (resolve : SecretResolver) (acfg : AdapterConfig)
    (c : GitHubAppProbeConfig) : IO ProbeResult := do
  match ← resolve c.pemSecretRef with
  | .error msg => pure (mkFailed .githubApp s!"pem secret unavailable: {msg}" c.pemSecretRef)
  | .ok pem =>
    let url := s!"{trimSlash c.apiEndpoint}/app/installations/{c.installationId}"
    let hdrs := "Accept: application/vnd.github+json\nUser-Agent: lung-cloud-probe"
    try
      let resp ← tr "GET" url hdrs "application/json" "" acfg.timeoutMs
      match Json.parse resp with
      | .ok _ => pure (mkOk .githubApp s!"installation {c.installationId} ok")
      | .error _ => pure (mkFailed .githubApp "invalid JSON response")
    catch e =>
      pure (mkFailed .githubApp (redactSecret pem (toString e)))

private def probeTargetValidated (tr : Transport) (runner : ProcRunner) (resolve : SecretResolver)
    (acfg : AdapterConfig) (cfg : CloudProbeConfig) : ProbeTarget → IO ProbeResult
  | .postgres   => probePostgres runner resolve acfg cfg.postgres
  | .clickhouse => probeClickHouse tr resolve acfg cfg.clickhouse
  | .r2         => probeR2 tr resolve acfg cfg.r2
  | .openrouter => probeOpenRouter tr resolve acfg cfg.openrouter
  | .githubApp  => probeGitHubApp tr resolve acfg cfg.githubApp

/-- Validate the target's configuration fail-closed, then execute its read-only S0 probe. -/
def probeTargetWith (tr : Transport) (runner : ProcRunner) (resolve : SecretResolver)
    (acfg : AdapterConfig) (cfg : CloudProbeConfig) (target : ProbeTarget) :
    IO (Except ProbeRefusal ProbeResult) := do
  match target with
  | .postgres =>
    match validatePostgres cfg.postgres with
    | .error r => pure (.error r)
    | .ok c => pure (.ok (← probePostgres runner resolve acfg c))
  | .clickhouse =>
    match validateClickHouse cfg.clickhouse with
    | .error r => pure (.error r)
    | .ok c => pure (.ok (← probeClickHouse tr resolve acfg c))
  | .r2 =>
    match validateR2 cfg.r2 with
    | .error r => pure (.error r)
    | .ok c => pure (.ok (← probeR2 tr resolve acfg c))
  | .openrouter =>
    match validateOpenRouter cfg.openrouter with
    | .error r => pure (.error r)
    | .ok c => pure (.ok (← probeOpenRouter tr resolve acfg c))
  | .githubApp =>
    match validateGitHubApp cfg.githubApp with
    | .error r => pure (.error r)
    | .ok c => pure (.ok (← probeGitHubApp tr resolve acfg c))

/-- Validate all five target configurations fail-closed, then run all five S0 probes and
summarize readiness via `LungSpec.CloudProbe.summarize`. -/
def probeAllWith (tr : Transport) (runner : ProcRunner) (resolve : SecretResolver)
    (acfg : AdapterConfig) (cfg : CloudProbeConfig) : IO (Except ProbeRefusal ProbeSummary) := do
  match validateConfig cfg with
  | .error r => pure (.error r)
  | .ok valid =>
    let mut results : List ProbeResult := []
    for t in allTargets do
      let res ← probeTargetValidated tr runner resolve acfg valid t
      results := results ++ [res]
    pure (.ok (summarize results))

/-- Construct a `LungSpec.CloudProbe.CloudProbePort IO` over injectable seams. -/
def portWith (tr : Transport) (runner : ProcRunner) (resolve : SecretResolver)
    (acfg : AdapterConfig := {}) : CloudProbePort IO where
  probeTarget cfg target := probeTargetWith tr runner resolve acfg cfg target
  probeAll cfg := probeAllWith tr runner resolve acfg cfg

/-- Construct a `LungSpec.CloudProbe.CloudProbePort IO` over the real HTTP/TLS substrate,
`IO.Process.output`, and `envSecretResolver`. -/
def port (acfg : AdapterConfig := {}) : CloudProbePort IO :=
  portWith httpTransport ioProcRunner envSecretResolver acfg

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Offline conformance suite for `Lung.CloudProbe` over mock `Transport`, `ProcRunner`,
and `SecretResolver` seams. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[cloud-probe] {m}"
    badR.modify (· + 1)

  let cfg : CloudProbeConfig :=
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

  let trCallsR ← IO.mkRef ([] : List (String × String × String × String))
  let procCallsR ← IO.mkRef ([] : List (String × Array String))
  let secretCallsR ← IO.mkRef (0 : Nat)
  let failChR ← IO.mkRef false
  let pgOutR ← IO.mkRef ("1\n" : String)
  let dropSecretR ← IO.mkRef (none : Option String)

  let mockTr : Transport := fun method url headers _ctype body _tmo => do
    trCallsR.modify (fun xs => xs ++ [(method, url, headers, body)])
    if (← failChR.get) && hasSub url "8443" then
      throw (IO.userError "transport failure with ch-secret-val")
    else
      pure "{\"ok\":true}"

  let mockRunner : ProcRunner := fun cmd args _cwd => do
    procCallsR.modify (fun xs => xs ++ [(cmd, args)])
    let out ← pgOutR.get
    pure (.ok { exitCode := 0, stdout := out, stderr := "" })

  let mockResolve : SecretResolver := fun ref => do
    secretCallsR.modify (· + 1)
    match ← dropSecretR.get with
    | some missing =>
      if ref == missing then return .error "missing"
    | none => pure ()
    match ref with
    | "secrets-store:pg-read-dsn"    => pure (.ok "pg-secret-dsn")
    | "secrets-store:ch-probe-pass"  => pure (.ok "ch-secret-val")
    | "secrets-store:r2-access-key"  => pure (.ok "r2-ak-val")
    | "secrets-store:r2-secret-key"  => pure (.ok "r2-sk-val")
    | "secrets-store:or-mgmt-key"    => pure (.ok "or-mgmt-val")
    | "secrets-store:forge-app-pem"  => pure (.ok "pem-secret-val")
    | other => pure (.error s!"unknown ref: {other}")

  let p := portWith mockTr mockRunner mockResolve {}

  -- 1. Pre-flight config validation fails closed without touching Transport, ProcRunner, or SecretResolver
  match ← p.probeAll { cfg with githubApp := { cfg.githubApp with pemSecretRef := "-----BEGIN RSA PRIVATE KEY-----" } } with
  | .error (.inlineSecretForbidden .githubApp "pemSecretRef") => pure ()
  | other => note s!"inline PEM expected inlineSecretForbidden, got {repr other}"

  match ← p.probeTarget { cfg with postgres := { cfg.postgres with dsnRef := "postgres://u:p@host/db" } } .postgres with
  | .error (.inlineSecretForbidden .postgres "dsnRef") => pure ()
  | other => note s!"inline postgres URL expected inlineSecretForbidden, got {repr other}"

  match ← p.probeAll { cfg with postgres := { cfg.postgres with sslMode := "disable" } } with
  | .error (.invalidSslMode "disable") => pure ()
  | other => note s!"disable sslMode expected invalidSslMode, got {repr other}"

  match ← p.probeTarget { cfg with clickhouse := { cfg.clickhouse with endpoint := "ftp://localhost" } } .clickhouse with
  | .error (.invalidEndpoint .clickhouse _) => pure ()
  | other => note s!"bad clickhouse endpoint expected invalidEndpoint, got {repr other}"

  match ← p.probeTarget { cfg with r2 := { cfg.r2 with bucket := "" } } .r2 with
  | .error (.emptyField .r2 "bucket") => pure ()
  | other => note s!"empty r2 bucket expected emptyField, got {repr other}"

  unless (← trCallsR.get).isEmpty && (← procCallsR.get).isEmpty && (← secretCallsR.get) == 0 do
    note "pre-flight refusals touched I/O seams"

  -- 2. All 5 probes pass -> ready = true, okCount = 5, failCount = 0, all readOnly = true
  match ← p.probeAll cfg with
  | .error e => note s!"valid probeAll failed: {repr e}"
  | .ok sum =>
    unless sum.ready && sum.okCount == 5 && sum.failCount == 0 && sum.results.length == 5 do
      note s!"unexpected passing summary: {repr sum}"
    unless sum.results.all (fun r => r.readOnly && r.status == .ok) do
      note s!"expected all results readOnly=true and status=ok: {repr sum.results}"
    let jsonTxt := sum.toJson.compress
    unless hasSub jsonTxt "\"ready\":true" && hasSub jsonTxt "\"ok_count\":5" do
      note s!"unexpected summary JSON: {jsonTxt}"

  let trCalls ← trCallsR.get
  let procCalls ← procCallsR.get
  unless procCalls.length == 1 && trCalls.length == 4 do
    note s!"expected 1 proc call and 4 http calls, got proc={procCalls.length} http={trCalls.length}"
  unless trCalls.all (fun (m, _, _, _) => m == "GET" || m == "POST") do
    note "unexpected HTTP method"

  -- 3. ClickHouse failure -> ready = false, okCount = 4, failCount = 1, secret redacted
  failChR.set true
  match ← p.probeAll cfg with
  | .error e => note s!"probeAll with failed CH returned refusal instead of summary: {repr e}"
  | .ok sum =>
    unless !sum.ready && sum.okCount == 4 && sum.failCount == 1 do
      note s!"unexpected partial-fail summary: {repr sum}"
    let chRes := sum.results.filter (fun r => r.target == .clickhouse)
    match chRes with
    | [r] =>
      match r.status with
      | .failed msg =>
        if hasSub msg "ch-secret-val" then
          note s!"secret leaked in failed status: {msg}"
        unless hasSub msg "<redacted>" do
          note s!"expected <redacted> in failed status: {msg}"
      | other => note s!"expected failed CH status, got {repr other}"
    | _ => note "expected exactly one clickhouse result"
  failChR.set false

  -- 4. Postgres requirePgmq with empty stdout fails closed
  pgOutR.set ""
  match ← p.probeTarget cfg .postgres with
  | .error e => note s!"postgres probe returned refusal: {repr e}"
  | .ok res =>
    match res.status with
    | .failed _ => pure ()
    | other => note s!"missing pgmq expected failed status, got {repr other}"
  pgOutR.set "1\n"

  -- 5. Missing secret fails closed (probeAll ready = false)
  dropSecretR.set (some "secrets-store:or-mgmt-key")
  match ← p.probeAll cfg with
  | .error e => note s!"missing secret returned refusal: {repr e}"
  | .ok sum =>
    unless !sum.ready && sum.okCount == 4 && sum.failCount == 1 do
      note s!"expected 4 ok / 1 fail on missing secret, got {repr sum}"
  dropSecretR.set none

  let bad ← badR.get
  if bad == 0 then IO.println "cloud-probe conformance: ok"; return 0 else return 1

end Lung.CloudProbe
