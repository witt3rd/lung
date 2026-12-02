import LeanJson.Compat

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

/-! ## JSON Codecs -/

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

end LungSpec.CloudProbe
