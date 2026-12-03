import LeanJson.Compat

/-! # LungSpec.BroadcastConfig: idempotent OpenRouter Broadcast destination registration (I-15 S0/S6, **unwired**)

Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).
Companion to `docs/decisions/0070-the-cloud-factory-loamis-built-by-lung-in-the-cloud.md` (Amendment 2),
`docs/studies/cloud-parity/onboarding.md` (§2.6), and `docs/plans/plan-I-15-8.json`.

Specifies the pure contract for idempotent OpenRouter Broadcast destination registration
(`GET` / `POST /api/v1/observability/destinations` with a management key):
* **Destination kinds (`DestinationKind`, `TargetConfig`)**:
  1. `clickhouse` (`endpoint`, `database`, `table`, `user`, `secretRef`, `tls`)
  2. `s3` (S3-compatible object store: `endpoint`, `bucket`, `prefixPath`, `region`,
     `accessKeyRef`, `secretKeyRef`)
  3. `otlp` (OpenTelemetry collector: `endpoint`, `authHeaderRef`)
* **Fail-closed configuration & inline-secret refusal (`validateConfig`, `looksLikeInlineSecret`)**:
  All required fields must be non-empty, HTTP(S) endpoints must use `http://` or `https://`,
  ClickHouse destinations must enable `tls = true`, `samplingRatePermille` must satisfy
  `1 ≤ rate ≤ 1000`, and every secret-reference field must never hold an inline secret literal.
* **Request payload encoding & redaction (`toCreatePayload`, `toCreatePayloadText`, `redactSecret`)**:
  Produces the deterministic JSON body for `POST /api/v1/observability/destinations` without
  embedding raw secrets, and `redactSecret` ensures any resolved secret is masked with
  `"<redacted>"` across logs or error diagnostics (`redactSecret_empty`, `redactSecret_nonempty`).
* **Idempotent match-before-create planning (`planRegistration`, `RegistrationPlan`)**:
  Given existing workspace destinations (`ExistingDestination`), `planRegistration`:
  * Matches active destinations by `(name, kind, targetKey)` where `targetKey` is
    `(endpoint, database/bucket, table/prefixPath)`,
  * Returns `.alreadyRegistered existing` when a unique active match exists
    (`planRegistration_idempotent`),
  * Returns `.create payload` when no active destination with `name` exists
    (`planRegistration_creates_when_absent`),
  * Fails closed with `.ambiguousMatch` if multiple active destinations match `(name, kind, targetKey)`,
    or `.configConflict` if an active destination with the same `name` has a different `kind` or
    `targetKey` (`planRegistration_refuses_conflict`).

Generic: names no machine, network address, project, vendor, cloud account, or person. -/

namespace LungSpec.BroadcastConfig

open LeanJson.Compat

/-! ## Types, Errors, and Configuration -/

/-- Supported OpenRouter Broadcast destination kinds (decision 0070 Amendment 2). -/
inductive DestinationKind where
  | clickhouse
  | s3
  | otlp
  deriving DecidableEq, Repr

/-- Canonical wire string for `DestinationKind`. -/
def DestinationKind.toString : DestinationKind → String
  | .clickhouse => "clickhouse"
  | .s3         => "s3"
  | .otlp       => "otlp"

/-- Parse `DestinationKind` from wire string. -/
def DestinationKind.ofString? : String → Option DestinationKind
  | "clickhouse" => some .clickhouse
  | "s3"         => some .s3
  | "otlp"       => some .otlp
  | _            => none

/-- Privacy mode for Broadcast trace payloads. -/
inductive PrivacyMode where
  | full
  | metadataOnly
  deriving DecidableEq, Repr

/-- Canonical wire string for `PrivacyMode`. -/
def PrivacyMode.toString : PrivacyMode → String
  | .full         => "full"
  | .metadataOnly => "metadata_only"

/-- Target-specific destination configuration (holds secret-store references only, never raw secrets). -/
inductive TargetConfig where
  | clickhouse
      (endpoint  : String)
      (database  : String)
      (table     : String)
      (user      : String)
      (secretRef : String)
      (tls       : Bool := true)
  | s3
      (endpoint     : String)
      (bucket       : String)
      (prefixPath   : String)
      (region       : String)
      (accessKeyRef : String)
      (secretKeyRef : String)
  | otlp
      (endpoint      : String)
      (authHeaderRef : String)
  deriving DecidableEq, Repr

/-- Extract the `DestinationKind` of a `TargetConfig`. -/
def TargetConfig.kind : TargetConfig → DestinationKind
  | .clickhouse .. => .clickhouse
  | .s3 ..         => .s3
  | .otlp ..       => .otlp

/-- Canonical structural key `(endpoint, primaryTarget, secondaryTarget)` for idempotent matching. -/
def TargetConfig.targetKey : TargetConfig → String × String × String
  | .clickhouse ep db tbl _ _ _ => (ep, db, tbl)
  | .s3 ep bkt pfx _ _ _        => (ep, bkt, pfx)
  | .otlp ep _                  => (ep, "", "")

/-- Complete Broadcast destination registration configuration. -/
structure BroadcastConfig where
  name                 : String
  apiEndpoint          : String
  workspaceId          : String
  managementKeyRef     : String
  target               : TargetConfig
  keyFilter            : Option String := none
  samplingRatePermille : Nat := 1000
  privacyMode          : PrivacyMode := .full
  deriving DecidableEq, Repr

/-- Existing destination record returned by `GET /api/v1/observability/destinations`. -/
structure ExistingDestination where
  id        : String
  name      : String
  kind      : DestinationKind
  targetKey : String × String × String
  active    : Bool := true
  deriving DecidableEq, Repr

/-- Typed fail-closed refusals for Broadcast configuration and registration planning. -/
inductive Refusal where
  | emptyField (field : String)
  | inlineSecretForbidden (field : String)
  | invalidEndpoint (field detail : String)
  | invalidSamplingRate (ratePermille : Nat)
  | tlsRequired
  | ambiguousMatch (name : String) (count : Nat)
  | configConflict (name : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Fail-Closed Validation & Redaction -/

/-- Check whether a string looks like an inline secret literal or DSN with credentials. -/
def looksLikeInlineSecret (s : String) : Bool :=
  s.startsWith "-----BEGIN " ||
  s.startsWith "ghp_" ||
  s.startsWith "ghs_" ||
  s.startsWith "github_pat_" ||
  s.startsWith "sk-" ||
  s.startsWith "cfk_" ||
  s.startsWith "glpat_" ||
  s.startsWith "postgres://" ||
  s.startsWith "postgresql://"

/-- Check whether an endpoint carries an explicit `http://` or `https://` scheme. -/
def isHttpEndpoint (s : String) : Bool :=
  s.startsWith "https://" || s.startsWith "http://"

/-- Validate a non-empty secret-reference field, refusing inline secret literals. -/
def validateSecretRef (field val : String) : Except Refusal Unit :=
  if val.isEmpty then
    .error (.emptyField field)
  else if looksLikeInlineSecret val then
    .error (.inlineSecretForbidden field)
  else
    .ok ()

/-- Validate a `TargetConfig` fail-closed. -/
def validateTarget : TargetConfig → Except Refusal TargetConfig
  | t@(.clickhouse ep db tbl usr sref tls) => do
    if ep.isEmpty then .error (.emptyField "target.endpoint")
    else if !isHttpEndpoint ep then .error (.invalidEndpoint "target.endpoint" "must use http:// or https://")
    else if !tls then .error .tlsRequired
    else if db.isEmpty then .error (.emptyField "target.database")
    else if tbl.isEmpty then .error (.emptyField "target.table")
    else if usr.isEmpty then .error (.emptyField "target.user")
    else
      validateSecretRef "target.secretRef" sref
      .ok t
  | t@(.s3 ep bkt pfx reg ak sk) => do
    if ep.isEmpty then .error (.emptyField "target.endpoint")
    else if !isHttpEndpoint ep then .error (.invalidEndpoint "target.endpoint" "must use http:// or https://")
    else if bkt.isEmpty then .error (.emptyField "target.bucket")
    else if pfx.isEmpty then .error (.emptyField "target.prefixPath")
    else if reg.isEmpty then .error (.emptyField "target.region")
    else
      validateSecretRef "target.accessKeyRef" ak
      validateSecretRef "target.secretKeyRef" sk
      .ok t
  | t@(.otlp ep aref) => do
    if ep.isEmpty then .error (.emptyField "target.endpoint")
    else if !isHttpEndpoint ep then .error (.invalidEndpoint "target.endpoint" "must use http:// or https://")
    else
      validateSecretRef "target.authHeaderRef" aref
      .ok t

/-- Validate a complete `BroadcastConfig` fail-closed. -/
def validateConfig (cfg : BroadcastConfig) : Except Refusal BroadcastConfig := do
  if cfg.name.isEmpty then
    .error (.emptyField "name")
  else if cfg.apiEndpoint.isEmpty then
    .error (.emptyField "apiEndpoint")
  else if !isHttpEndpoint cfg.apiEndpoint then
    .error (.invalidEndpoint "apiEndpoint" "must use http:// or https://")
  else if cfg.workspaceId.isEmpty then
    .error (.emptyField "workspaceId")
  else if cfg.samplingRatePermille == 0 || cfg.samplingRatePermille > 1000 then
    .error (.invalidSamplingRate cfg.samplingRatePermille)
  else
    validateSecretRef "managementKeyRef" cfg.managementKeyRef
    let _ ← validateTarget cfg.target
    .ok cfg

/-- Redact a non-empty secret value from text, replacing it with `"<redacted>"`. -/
def redactSecret (secret text : String) : String :=
  if secret.isEmpty then text else text.replace secret "<redacted>"

/-- Redact every non-empty secret in `secrets` from `text`. -/
def redactAll (secrets : List String) (text : String) : String :=
  secrets.foldl (fun acc s => redactSecret s acc) text

/-! ## Payload Construction & Idempotent Planning -/

/-- Canonical destination creation payload for `POST /api/v1/observability/destinations`. -/
def toCreatePayload (cfg : BroadcastConfig) : Json :=
  let targetJson :=
    match cfg.target with
    | .clickhouse ep db tbl usr sref tls =>
      Json.mkObj
        [ ("endpoint", Json.str ep)
        , ("database", Json.str db)
        , ("table", Json.str tbl)
        , ("user", Json.str usr)
        , ("secret_ref", Json.str sref)
        , ("tls", Json.bool tls) ]
    | .s3 ep bkt pfx reg ak sk =>
      Json.mkObj
        [ ("endpoint", Json.str ep)
        , ("bucket", Json.str bkt)
        , ("prefix", Json.str pfx)
        , ("region", Json.str reg)
        , ("access_key_ref", Json.str ak)
        , ("secret_key_ref", Json.str sk) ]
    | .otlp ep aref =>
      Json.mkObj
        [ ("endpoint", Json.str ep)
        , ("auth_header_ref", Json.str aref) ]
  let keyFilterField := Json.opt "api_key_filter" cfg.keyFilter
  Json.mkObj <|
    [ ("name", Json.str cfg.name)
    , ("workspace_id", Json.str cfg.workspaceId)
    , ("type", Json.str cfg.target.kind.toString)
    , ("sampling_rate_permille", (cfg.samplingRatePermille : Json))
    , ("privacy_mode", Json.str cfg.privacyMode.toString)
    , ("config", targetJson) ] ++ keyFilterField

/-- Compact JSON wire text of `toCreatePayload cfg`. -/
def toCreatePayloadText (cfg : BroadcastConfig) : String :=
  (toCreatePayload cfg).compress

/-- Idempotent registration plan returned by `planRegistration`. -/
inductive RegistrationPlan where
  | alreadyRegistered (existing : ExistingDestination)
  | create (payload : String)
  deriving DecidableEq, Repr

/-- Predicate: `d` is an active destination matching `cfg` by `(name, kind, targetKey)`. -/
def matchesConfig (cfg : BroadcastConfig) (d : ExistingDestination) : Bool :=
  d.active &&
  d.name == cfg.name &&
  d.kind == cfg.target.kind &&
  d.targetKey == cfg.target.targetKey

/-- Predicate: `d` is an active destination with the same `name` as `cfg` but a conflicting `kind` or `targetKey`. -/
def conflictsWithConfig (cfg : BroadcastConfig) (d : ExistingDestination) : Bool :=
  d.active &&
  d.name == cfg.name &&
  (d.kind != cfg.target.kind || d.targetKey != cfg.target.targetKey)

/-- Plan idempotent OpenRouter Broadcast destination registration after fail-closed validation. -/
def planRegistration (cfg : BroadcastConfig) (existing : List ExistingDestination) :
    Except Refusal RegistrationPlan := do
  let validCfg ← validateConfig cfg
  let conflicts := existing.filter (conflictsWithConfig validCfg)
  if !conflicts.isEmpty then
    .error (.configConflict validCfg.name)
  else
    let matched := existing.filter (matchesConfig validCfg)
    match matched with
    | [] => .ok (.create (toCreatePayloadText validCfg))
    | [one] => .ok (.alreadyRegistered one)
    | _ :: _ :: _ => .error (.ambiguousMatch validCfg.name matched.length)

/-! ## Theorems -/

/-- `DestinationKind.ofString?` inverts `DestinationKind.toString`. -/
theorem destinationKind_roundtrip (k : DestinationKind) :
    DestinationKind.ofString? k.toString = some k := by
  cases k <;> rfl

/-- `validateSecretRef` refuses any non-empty inline secret literal. -/
theorem validateSecretRef_refuses_inline (f v : String)
    (hne : v.isEmpty = false) (hsec : looksLikeInlineSecret v = true) :
    validateSecretRef f v = .error (.inlineSecretForbidden f) := by
  simp [validateSecretRef, hne, hsec]

/-- `validateSecretRef` never returns `.ok ()` on an inline secret literal. -/
theorem validateSecretRef_never_ok_inline (f v : String)
    (hsec : looksLikeInlineSecret v = true) :
    validateSecretRef f v ≠ .ok () := by
  intro h
  unfold validateSecretRef at h
  split at h
  · cases h
  · simp at h

private def targetSecretClean : TargetConfig → Prop
  | .clickhouse _ _ _ _ sref _ => looksLikeInlineSecret sref = false
  | .s3 _ _ _ _ ak sk           => looksLikeInlineSecret ak = false ∧ looksLikeInlineSecret sk = false
  | .otlp _ aref                => looksLikeInlineSecret aref = false

private theorem validateTarget_ok_inv {t t' : TargetConfig}
    (h : validateTarget t = .ok t') :
    t' = t ∧ targetSecretClean t := by
  cases t with
  | clickhouse ep db tbl usr sref tls =>
    unfold validateTarget at h
    dsimp only at h
    repeat (split at h <;> try cases h)
    rename_i hep1 hep2 htls hdb htbl husr
    cases hs : validateSecretRef "target.secretRef" sref with
    | error e => simp [hs, bind, Except.bind] at h
    | ok u =>
      simp only [hs, bind, Except.bind] at h
      cases h
      unfold validateSecretRef at hs
      repeat (split at hs <;> try cases hs)
      rename_i hsne hsl
      simp only [Bool.not_eq_true] at hsl
      exact ⟨rfl, hsl⟩
  | s3 ep bkt pfx reg ak sk =>
    unfold validateTarget at h
    dsimp only at h
    repeat (split at h <;> try cases h)
    rename_i hep1 hep2 hbkt hpfx hreg
    cases hak : validateSecretRef "target.accessKeyRef" ak with
    | error e => simp [hak, bind, Except.bind] at h
    | ok u =>
      simp only [hak, bind, Except.bind] at h
      cases hsk : validateSecretRef "target.secretKeyRef" sk with
      | error e => simp [hsk] at h
      | ok u2 =>
        simp only [hsk] at h
        cases h
        unfold validateSecretRef at hak hsk
        repeat (split at hak <;> try cases hak)
        repeat (split at hsk <;> try cases hsk)
        rename_i hakne hakl hskne hskl
        simp only [Bool.not_eq_true] at hakl hskl
        exact ⟨rfl, hakl, hskl⟩
  | otlp ep aref =>
    unfold validateTarget at h
    dsimp only at h
    repeat (split at h <;> try cases h)
    rename_i hep1 hep2
    cases ha : validateSecretRef "target.authHeaderRef" aref with
    | error e => simp [ha, bind, Except.bind] at h
    | ok u =>
      simp only [ha, bind, Except.bind] at h
      cases h
      unfold validateSecretRef at ha
      repeat (split at ha <;> try cases ha)
      rename_i hane hal
      simp only [Bool.not_eq_true] at hal
      exact ⟨rfl, hal⟩

private theorem validateConfig_ok_inv {cfg cfg' : BroadcastConfig}
    (h : validateConfig cfg = .ok cfg') :
    cfg' = cfg ∧
    looksLikeInlineSecret cfg.managementKeyRef = false ∧
    targetSecretClean cfg.target := by
  unfold validateConfig at h
  repeat (split at h <;> try cases h)
  cases hm : validateSecretRef "managementKeyRef" cfg.managementKeyRef with
  | error e => simp [hm, bind, Except.bind] at h
  | ok u =>
    simp only [hm, bind, Except.bind] at h
    cases ht : validateTarget cfg.target with
    | error e => simp [ht] at h
    | ok t' =>
      simp only [ht] at h
      cases h
      unfold validateSecretRef at hm
      repeat (split at hm <;> try cases hm)
      rename_i hmne hml
      have htc := (validateTarget_ok_inv ht).2
      simp only [Bool.not_eq_true] at hml
      exact ⟨rfl, hml, htc⟩

/-- **Fail-closed inline-secret guard**: if `managementKeyRef` or any target secret-reference field holds
an inline secret literal, `validateConfig` never accepts the configuration. -/
theorem validateConfig_refuses_inline_secret (cfg : BroadcastConfig)
    (hbad :
      looksLikeInlineSecret cfg.managementKeyRef = true ∨
      match cfg.target with
      | .clickhouse _ _ _ _ sref _ => looksLikeInlineSecret sref = true
      | .s3 _ _ _ _ ak sk => looksLikeInlineSecret ak = true ∨ looksLikeInlineSecret sk = true
      | .otlp _ aref => looksLikeInlineSecret aref = true) :
    ∀ c, validateConfig cfg ≠ .ok c := by
  intro c hok
  obtain ⟨_, hm, htc⟩ := validateConfig_ok_inv hok
  rcases hbad with h | h
  · rw [h] at hm; cases hm
  · cases htrg : cfg.target with
    | clickhouse ep db tbl usr sref tls =>
      simp only [htrg, targetSecretClean] at h htc
      rw [h] at htc; cases htc
    | s3 ep bkt pfx reg ak sk =>
      simp only [htrg, targetSecretClean] at h htc
      rcases h with hak | hsk
      · rw [hak] at htc; cases htc.1
      · rw [hsk] at htc; cases htc.2
    | otlp ep aref =>
      simp only [htrg, targetSecretClean] at h htc
      rw [h] at htc; cases htc

/-- **Redaction noop on empty secret**: redacting `""` returns `text` unchanged. -/
theorem redactSecret_empty (text : String) :
    redactSecret "" text = text := rfl

/-- **Redaction on non-empty secret**: delegates to `String.replace`. -/
theorem redactSecret_nonempty (secret text : String) (hne : secret.isEmpty = false) :
    redactSecret secret text = text.replace secret "<redacted>" := by
  simp [redactSecret, hne]

/-- **Idempotence of registration planning**: when `cfg` is valid, no conflicting destination shares
`cfg.name`, and `existing` contains a unique active match `d`, `planRegistration` returns
`.alreadyRegistered d` (no duplicate `POST` is planned). -/
theorem planRegistration_idempotent (cfg : BroadcastConfig) (existing : List ExistingDestination)
    (d : ExistingDestination)
    (hval : validateConfig cfg = .ok cfg)
    (hnoconf : existing.filter (conflictsWithConfig cfg) = [])
    (hmatch : existing.filter (matchesConfig cfg) = [d]) :
    planRegistration cfg existing = .ok (.alreadyRegistered d) := by
  unfold planRegistration
  simp [hval, hnoconf, hmatch, bind, Except.bind]

/-- **Create when absent**: when `cfg` is valid and no active destination matches or conflicts with
`cfg`, `planRegistration` plans `.create (toCreatePayloadText cfg)`. -/
theorem planRegistration_creates_when_absent (cfg : BroadcastConfig) (existing : List ExistingDestination)
    (hval : validateConfig cfg = .ok cfg)
    (hnoconf : existing.filter (conflictsWithConfig cfg) = [])
    (hnone : existing.filter (matchesConfig cfg) = []) :
    planRegistration cfg existing = .ok (.create (toCreatePayloadText cfg)) := by
  unfold planRegistration
  simp [hval, hnoconf, hnone, bind, Except.bind]

/-- **Fail-closed conflict guard**: if any active destination in `existing` has the same `name` as a
valid `cfg` but a different `kind` or `targetKey`, `planRegistration` fails closed with `.configConflict`. -/
theorem planRegistration_refuses_conflict (cfg : BroadcastConfig) (existing : List ExistingDestination)
    (d : ExistingDestination)
    (hval : validateConfig cfg = .ok cfg)
    (hd : d ∈ existing)
    (hconf : conflictsWithConfig cfg d = true) :
    planRegistration cfg existing = .error (.configConflict cfg.name) := by
  have hne : (existing.filter (conflictsWithConfig cfg)).isEmpty = false := by
    have hmem : d ∈ existing.filter (conflictsWithConfig cfg) := List.mem_filter.mpr ⟨hd, hconf⟩
    cases hf : existing.filter (conflictsWithConfig cfg) with
    | nil => rw [hf] at hmem; cases hmem
    | cons _ _ => rfl
  unfold planRegistration
  simp [hval, hne, bind, Except.bind]

/-! ## Non-Vacuity Witnesses -/

private def sampleClickHouseConfig : BroadcastConfig :=
  { name                 := "factory-traces-ch"
  , apiEndpoint          := "https://localhost:8080/api/v1"
  , workspaceId          := "ws-factory"
  , managementKeyRef     := "secrets-store:or-mgmt-key"
  , target               := .clickhouse
      (endpoint  := "https://localhost:8443")
      (database  := "default")
      (table     := "OPENROUTER_TRACES")
      (user      := "broadcast_writer")
      (secretRef := "secrets-store:ch-broadcast-pass")
      (tls       := true)
  , keyFilter            := none
  , samplingRatePermille := 1000
  , privacyMode          := .full }

private def sampleS3Config : BroadcastConfig :=
  { name                 := "factory-traces-r2"
  , apiEndpoint          := "https://localhost:8080/api/v1"
  , workspaceId          := "ws-factory"
  , managementKeyRef     := "secrets-store:or-mgmt-key"
  , target               := .s3
      (endpoint     := "https://localhost:9000")
      (bucket       := "lung-evidence")
      (prefixPath   := "openrouter-traces/")
      (region       := "auto")
      (accessKeyRef := "secrets-store:r2-access-key")
      (secretKeyRef := "secrets-store:r2-secret-key")
  , keyFilter            := none
  , samplingRatePermille := 1000
  , privacyMode          := .full }

private def sampleExistingCh : ExistingDestination :=
  { id        := "dest-ch-001"
  , name      := "factory-traces-ch"
  , kind      := .clickhouse
  , targetKey := ("https://localhost:8443", "default", "OPENROUTER_TRACES")
  , active    := true }

-- Witness: valid ClickHouse and S3 configurations pass validateConfig.
example : validateConfig sampleClickHouseConfig = .ok sampleClickHouseConfig := by decide +kernel
example : validateConfig sampleS3Config = .ok sampleS3Config := by decide +kernel

-- Witness: inline management key is refused fail-closed.
example :
    validateConfig { sampleClickHouseConfig with managementKeyRef := "-----BEGIN RSA PRIVATE KEY-----" } =
      .error (.inlineSecretForbidden "managementKeyRef") := by decide +kernel

-- Witness: ClickHouse without TLS is refused fail-closed.
example :
    validateConfig { sampleClickHouseConfig with
      target := .clickhouse "https://localhost:8443" "default" "OPENROUTER_TRACES" "u" "secrets-store:pw" false } =
      .error .tlsRequired := by decide +kernel

-- Witness: absent destination plans .create with deterministic JSON payload (via proved theorem).
example :
    planRegistration sampleClickHouseConfig [] =
      .ok (.create (toCreatePayloadText sampleClickHouseConfig)) :=
  planRegistration_creates_when_absent sampleClickHouseConfig [] (by decide +kernel) rfl rfl

-- Witness: matching active destination plans .alreadyRegistered (idempotent).
example :
    planRegistration sampleClickHouseConfig [sampleExistingCh] =
      .ok (.alreadyRegistered sampleExistingCh) :=
  planRegistration_idempotent sampleClickHouseConfig [sampleExistingCh] sampleExistingCh
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Witness: inactive destination with same name does not block creating an active one.
example :
    planRegistration sampleClickHouseConfig [{ sampleExistingCh with active := false }] =
      .ok (.create (toCreatePayloadText sampleClickHouseConfig)) :=
  planRegistration_creates_when_absent sampleClickHouseConfig [{ sampleExistingCh with active := false }]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Witness: active destination with same name and different targetKey fails closed with .configConflict.
example :
    let conflicting := { sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }
    planRegistration sampleClickHouseConfig [conflicting] =
      .error (.configConflict "factory-traces-ch") :=
  planRegistration_refuses_conflict sampleClickHouseConfig
    [{ sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }]
    { sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }
    (by decide +kernel) (by simp) (by decide +kernel)

-- Witness: duplicate matching active destinations fail closed with .ambiguousMatch.
example :
    planRegistration sampleClickHouseConfig [sampleExistingCh, { sampleExistingCh with id := "dest-ch-002" }] =
      .error (.ambiguousMatch "factory-traces-ch" 2) := by
  have hv : validateConfig sampleClickHouseConfig = .ok sampleClickHouseConfig := by decide +kernel
  have hc : ([sampleExistingCh, { sampleExistingCh with id := "dest-ch-002" }].filter (conflictsWithConfig sampleClickHouseConfig)) = [] := by decide +kernel
  have hm : ([sampleExistingCh, { sampleExistingCh with id := "dest-ch-002" }].filter (matchesConfig sampleClickHouseConfig)) = [sampleExistingCh, { sampleExistingCh with id := "dest-ch-002" }] := by decide +kernel
  unfold planRegistration
  simp [hv, hc, hm, bind, Except.bind]; rfl

-- Witness: redactSecret on empty secret returns text unchanged.
example : redactSecret "" "hello" = "hello" := redactSecret_empty "hello"

end LungSpec.BroadcastConfig
