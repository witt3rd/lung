import LeanJson.Compat
import LungSpec.JsonRead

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

/-- Parse `PrivacyMode` from wire string. -/
def PrivacyMode.ofString? : String → Option PrivacyMode
  | "full"          => some .full
  | "metadata_only" => some .metadataOnly
  | _               => none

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

/-- Human-readable operator message for `Refusal`. -/
def Refusal.message : Refusal → String
  | .emptyField f => "empty required field: " ++ f
  | .inlineSecretForbidden f => "inline secret forbidden in field: " ++ f
  | .invalidEndpoint f d => "invalid endpoint in " ++ f ++ ": " ++ d
  | .invalidSamplingRate r => "invalid sampling rate permille: " ++ toString r ++ " (expected 1..1000)"
  | .tlsRequired => "tls=true is required for clickhouse destination"
  | .ambiguousMatch name n => "ambiguous match for destination `" ++ name ++ "` (" ++ toString n ++ " active matches)"
  | .configConflict name => "conflicting active destination already exists for `" ++ name ++ "`"

/-- Typed error for OpenRouter Broadcast HTTP response JSON decoding. -/
inductive ResponseDecodeError where
  | jsonParse (detail : String)
  | decodeError (detail : String)
  deriving DecidableEq, Repr

/-- Human-readable message for `ResponseDecodeError`. -/
def ResponseDecodeError.message : ResponseDecodeError → String
  | .jsonParse detail => s!"json parse error: {detail}"
  | .decodeError detail => s!"json decode error: {detail}" 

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

/-! ## JSON Config Decoding & Destination Rendering -/

private def reqStr (obj : Json) (key : String) : Except String String :=
  match obj.getObjVal? key with
  | .ok (.str s) => .ok s
  | _ => .error s!"missing or invalid string field '{key}'"

private def optStr (obj : Json) (key : String) (default : String) : Except String String :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"invalid string field '{key}'"

private def optStr? (obj : Json) (key : String) : Except String (Option String) :=
  match obj.getObjVal? key with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error s!"invalid string field '{key}'"

private def optBool (obj : Json) (key : String) (default : Bool) : Except String Bool :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"invalid boolean field '{key}'"

private def optNat (obj : Json) (key : String) (default : Nat) : Except String Nat :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error s!"invalid integer field '{key}'"

/-- Decode a `TargetConfig` from its kind string and `"config"` JSON object. -/
def decodeTargetConfig (kindStr : String) (cfgJ : Json) : Except String TargetConfig := do
  match DestinationKind.ofString? kindStr with
  | none => .error s!"unknown destination type '{kindStr}'"
  | some .clickhouse =>
    let ep ← reqStr cfgJ "endpoint"
    let db ← reqStr cfgJ "database"
    let tbl ← reqStr cfgJ "table"
    let usr ← reqStr cfgJ "user"
    let sref ← reqStr cfgJ "secret_ref"
    let tls ← optBool cfgJ "tls" true
    .ok (.clickhouse ep db tbl usr sref tls)
  | some .s3 =>
    let ep ← reqStr cfgJ "endpoint"
    let bkt ← reqStr cfgJ "bucket"
    let pfx ← match cfgJ.getObjVal? "prefix" with
      | .ok _ => reqStr cfgJ "prefix"
      | .error _ => reqStr cfgJ "prefix_path"
    let reg ← reqStr cfgJ "region"
    let ak ← reqStr cfgJ "access_key_ref"
    let sk ← reqStr cfgJ "secret_key_ref"
    .ok (.s3 ep bkt pfx reg ak sk)
  | some .otlp =>
    let ep ← reqStr cfgJ "endpoint"
    let aref ← reqStr cfgJ "auth_header_ref"
    .ok (.otlp ep aref)

/-- Decode a `PrivacyMode` wire string (`"full"` or `"metadata_only"`). -/
def decodePrivacyMode (s : String) : Except String PrivacyMode :=
  match PrivacyMode.ofString? s with
  | some m => .ok m
  | none => .error s!"invalid privacy_mode '{s}' (expected full or metadata_only)"

/-- Decode a `BroadcastConfig` from JSON with fail-closed required fields and documented defaults. -/
def decodeConfig (j : Json) : Except String BroadcastConfig := do
  let name ← reqStr j "name"
  let apiEndpoint ← reqStr j "api_endpoint"
  let workspaceId ← reqStr j "workspace_id"
  let managementKeyRef ← reqStr j "management_key_ref"
  let kindStr ← match j.getObjVal? "type" with
    | .ok _ => reqStr j "type"
    | .error _ => reqStr j "kind"
  let cfgJ ← match j.getObjVal? "config" with
    | .ok v => .ok v
    | .error _ => .error "missing object field 'config'"
  let target ← decodeTargetConfig kindStr cfgJ
  let keyFilter ← optStr? j "api_key_filter"
  let samplingRatePermille ← optNat j "sampling_rate_permille" 1000
  let privStr ← optStr j "privacy_mode" "full"
  let privacyMode ← decodePrivacyMode privStr
  .ok { name, apiEndpoint, workspaceId, managementKeyRef, target, keyFilter, samplingRatePermille, privacyMode }

/-- Encode a `BroadcastConfig` as JSON matching `decodeConfig` (`name`, `api_endpoint`, `workspace_id`,
`management_key_ref`, `type`, `sampling_rate_permille`, `privacy_mode`, `config`, optional `api_key_filter`). -/
def BroadcastConfig.toJson (cfg : BroadcastConfig) : Json :=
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
    , ("api_endpoint", Json.str cfg.apiEndpoint)
    , ("workspace_id", Json.str cfg.workspaceId)
    , ("management_key_ref", Json.str cfg.managementKeyRef)
    , ("type", Json.str cfg.target.kind.toString)
    , ("sampling_rate_permille", (cfg.samplingRatePermille : Json))
    , ("privacy_mode", Json.str cfg.privacyMode.toString)
    , ("config", targetJson) ] ++ keyFilterField

/-- Encode an `ExistingDestination` as JSON for CLI `--json` output. -/
def ExistingDestination.toJson (d : ExistingDestination) : Json :=
  let (ep, k1, k2) := d.targetKey
  Json.mkObj
    [ ("id", Json.str d.id)
    , ("name", Json.str d.name)
    , ("type", Json.str d.kind.toString)
    , ("active", Json.bool d.active)
    , ("target_key", Json.arr #[Json.str ep, Json.str k1, Json.str k2]) ]

/-- Render a registration outcome (`status` = `"already_registered"` or `"created"`, plus `destination`)
as JSON. -/
def renderRegisterOutcomeJson (statusStr : String) (dest : ExistingDestination) : Json :=
  Json.mkObj
    [ ("status", Json.str statusStr)
    , ("destination", dest.toJson) ]

/-- Render a registration outcome as human-readable single-line status text. -/
def renderRegisterOutcomeText (statusStr : String) (dest : ExistingDestination) : String :=
  s!"broadcast-register: {statusStr} (id={dest.id}, name={dest.name}, type={dest.kind.toString})"

/-! ## OpenRouter Broadcast Response JSON Decoders -/

private def isBlankRespStr (s : String) : Bool :=
  s.toList.all (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')

private def reqRespStr (j : Json) (field : String) : Except ResponseDecodeError String :=
  match j.getObjVal? field with
  | .error _ => .error (.decodeError s!"missing field `{field}`")
  | .ok v =>
    match v.getStr? with
    | .ok s =>
      if isBlankRespStr s then
        .error (.decodeError s!"empty field `{field}`")
      else
        .ok s
    | .error _ => .error (.decodeError s!"expected string for field `{field}`")

private def optRespBool (j : Json) (field : String) (defaultVal : Bool) : Except ResponseDecodeError Bool :=
  match j.getObjVal? field with
  | .error _ => .ok defaultVal
  | .ok .null => .ok defaultVal
  | .ok v =>
    match v.getBool? with
    | .ok b => .ok b
    | .error _ => .error (.decodeError s!"expected bool for field `{field}`")

/-- Decode the structural `(endpoint, primary, secondary)` target key from a Broadcast destination `"config"` object. -/
def decodeTargetKey (kind : DestinationKind) (cfgJ : Json) :
    Except ResponseDecodeError (String × String × String) := do
  let ep ← reqRespStr cfgJ "endpoint"
  match kind with
  | .clickhouse =>
    let db ← reqRespStr cfgJ "database"
    let tbl ← reqRespStr cfgJ "table"
    pure (ep, db, tbl)
  | .s3 =>
    let bkt ← reqRespStr cfgJ "bucket"
    let pfx ← match cfgJ.getObjVal? "prefix" with
      | .ok _ => reqRespStr cfgJ "prefix"
      | .error _ => reqRespStr cfgJ "prefix_path"
    pure (ep, bkt, pfx)
  | .otlp =>
    pure (ep, "", "")

/-- Decode one `ExistingDestination` object from OpenRouter Broadcast JSON. -/
def decodeExistingDestination (j : Json) : Except ResponseDecodeError ExistingDestination := do
  let id ← reqRespStr j "id"
  let name ← reqRespStr j "name"
  let kindStr ← match j.getObjVal? "type" with
    | .ok _ => reqRespStr j "type"
    | .error _ => reqRespStr j "kind"
  let kind ← match DestinationKind.ofString? kindStr with
    | some k => .ok k
    | none => .error (.decodeError s!"unknown destination type `{kindStr}`")
  let cfgJ ← match j.getObjVal? "config" with
    | .ok v => .ok v
    | .error _ => .error (.decodeError "missing field `config`")
  let targetKey ← decodeTargetKey kind cfgJ
  let active ← optRespBool j "active" true
  pure { id, name, kind, targetKey, active }

private def unwrapRespArray (j : Json) : Except ResponseDecodeError (Array Json) :=
  match j.getArr? with
  | .ok arr => .ok arr
  | .error _ =>
    match j.getObjVal? "data" with
    | .ok d =>
      match d.getArr? with
      | .ok arr => .ok arr
      | .error _ => .error (.decodeError "expected JSON array in `data`")
    | .error _ => .error (.decodeError "expected JSON array or `{data: [...]}`")

/-- Decode a `GET /observability/destinations` JSON value (array or `{"data": [...]}`). -/
def decodeExistingListJson (j : Json) : Except ResponseDecodeError (List ExistingDestination) := do
  let arr ← unwrapRespArray j
  arr.toList.mapM decodeExistingDestination

/-- Parse and decode the `GET /observability/destinations` response body. -/
def decodeExistingList (raw : String) : Except ResponseDecodeError (List ExistingDestination) :=
  match Json.parse raw with
  | .ok j => decodeExistingListJson j
  | .error e => .error (.jsonParse e)

/-- Decode a `POST /observability/destinations` JSON value (direct object or `{"data": ...}`),
falling back to `cfg`'s `name`/`kind`/`targetKey` when the server returns a minimal `{id}` record. -/
def decodeCreatedDestinationJson (cfg : BroadcastConfig) (j : Json) :
    Except ResponseDecodeError ExistingDestination := do
  let obj := match j.getObjVal? "data" with
    | .ok d => d
    | .error _ => j
  match decodeExistingDestination obj with
  | .ok d => .ok d
  | .error _ =>
    let id ← reqRespStr obj "id"
    let name := match reqRespStr obj "name" with | .ok n => n | .error _ => cfg.name
    let active ← optRespBool obj "active" true
    pure { id, name, kind := cfg.target.kind, targetKey := cfg.target.targetKey, active }

/-- Parse and decode the `POST /observability/destinations` response body. -/
def decodeCreatedDestination (cfg : BroadcastConfig) (raw : String) :
    Except ResponseDecodeError ExistingDestination :=
  match Json.parse raw with
  | .ok j => decodeCreatedDestinationJson cfg j
  | .error e => .error (.jsonParse e)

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

/-! ## URL, Auth Header, and Registration Step Helpers -/

/-- Trim leading/trailing whitespace and trailing `/` characters from an endpoint URL. -/
def trimRightSlash (s : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip s.trimAscii.toString.toList.reverse).reverse

/-- Canonical Broadcast destinations endpoint URL derived from `apiEndpoint`. -/
def destinationsUrl (apiEndpoint : String) : String :=
  s!"{trimRightSlash apiEndpoint}/observability/destinations"

/-- Canonical HTTP request headers for OpenRouter Broadcast management API calls. -/
def authHeaders (mgmtKey workspaceId : String) : String :=
  s!"Authorization: Bearer {mgmtKey}\nX-Workspace-Id: {workspaceId}"

/-- Pure registration step after `planRegistration` decides whether to return an existing
destination or issue a `POST` request. -/
inductive RegistrationStep where
  | done (existing : ExistingDestination)
  | post (url headers payload : String)
  deriving DecidableEq, Repr

/-- Plan the next HTTP step for idempotent Broadcast destination registration from a validated config,
resolved management key, and existing destination list. -/
def planRegistrationStep (cfg : BroadcastConfig) (mgmtKey : String)
    (existing : List ExistingDestination) : Except Refusal RegistrationStep :=
  match planRegistration cfg existing with
  | .error r => .error r
  | .ok (.alreadyRegistered d) => .ok (.done d)
  | .ok (.create payload) =>
    .ok (.post (destinationsUrl cfg.apiEndpoint) (authHeaders mgmtKey cfg.workspaceId) payload)

/-- Eliminate a `RegistrationStep` into an arbitrary handler without branching on it in `impl/`. -/
def RegistrationStep.dispatch {α : Type} (onDone : ExistingDestination → α)
    (onPost : String → String → String → α) : RegistrationStep → α
  | .done d => onDone d
  | .post url hdrs payload => onPost url hdrs payload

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

/-! ## Decoder and Renderer Theorems & Witnesses -/

/-- `PrivacyMode.ofString?` inverts `PrivacyMode.toString`. -/
theorem privacyMode_roundtrip (m : PrivacyMode) :
    PrivacyMode.ofString? m.toString = some m := by
  cases m <;> rfl

/-- `decodePrivacyMode` inverts `PrivacyMode.toString`. -/
theorem decodePrivacyMode_toString (m : PrivacyMode) :
    decodePrivacyMode m.toString = .ok m := by
  cases m <;> rfl

private theorem reqStr_of {j : Json} {k s : String}
    (h : j.getObjVal? k = .ok (.str s)) : reqStr j k = .ok s := by
  simp [reqStr, h]

private theorem optStr_of {j : Json} {k s d : String}
    (h : j.getObjVal? k = .ok (.str s)) : optStr j k d = .ok s := by
  simp [optStr, h]

private theorem optBool_of {j : Json} {k : String} {b d : Bool}
    (h : j.getObjVal? k = .ok (.bool b)) : optBool j k d = .ok b := by
  simp [optBool, h]

private theorem optNat_of {j : Json} {k : String} {n d : Nat}
    (h : j.getObjVal? k = .ok (n : Json)) : optNat j k d = .ok n := by
  simp [optNat, h, LungSpec.getNat_coe]

private theorem optStr?_some {j : Json} {k s : String}
    (h : j.getObjVal? k = .ok (.str s)) : optStr? j k = .ok (some s) := by
  simp [optStr?, h]

private theorem optStr?_none_absent {j : Json} {k e : String}
    (h : j.getObjVal? k = .error e) : optStr? j k = .ok none := by
  simp [optStr?, h]

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem getObjVal?_mkObj_miss {l : List (String × Json)} {k : String}
    (hmiss : ∀ p ∈ l, p.1 ≠ k) : (Json.mkObj l).getObjVal? k = .error s!"property not found: {k}" := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
    intro m rest hm hne
    induction rest generalizing m with
    | nil => exact hm
    | cons p t ih =>
      rw [List.foldl_cons]
      apply ih _ _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))
      have hne_pk : k ≠ p.1 := Ne.symm (hne p (List.mem_cons_self ..))
      show SMap.lookup k (SMap.insertEntry p.1 p.2 m.entries) = none
      rw [lookup_insertEntry_ne hne_pk m.entries]
      exact hm
  have hnone : (SMap.ofList l).get? k = none := go SMap.empty l rfl hmiss
  simp [Json.mkObj, Json.getObjVal?, hnone, throw, throwThe, MonadExceptOf.throw]

private def targetJson (t : TargetConfig) : Json :=
  match t with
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

private theorem decodeTargetConfig_targetJson (t : TargetConfig) :
    decodeTargetConfig t.kind.toString (targetJson t) = .ok t := by
  cases t with
  | clickhouse ep db tbl usr sref tls =>
    have h1 : reqStr (targetJson (.clickhouse ep db tbl usr sref tls)) "endpoint" = .ok ep :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "database", "table", "user", "secret_ref", "tls"]
        rfl (by decide) (by simp))
    have h2 : reqStr (targetJson (.clickhouse ep db tbl usr sref tls)) "database" = .ok db :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "database", "table", "user", "secret_ref", "tls"]
        rfl (by decide) (by simp))
    have h3 : reqStr (targetJson (.clickhouse ep db tbl usr sref tls)) "table" = .ok tbl :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "database", "table", "user", "secret_ref", "tls"]
        rfl (by decide) (by simp))
    have h4 : reqStr (targetJson (.clickhouse ep db tbl usr sref tls)) "user" = .ok usr :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "database", "table", "user", "secret_ref", "tls"]
        rfl (by decide) (by simp))
    have h5 : reqStr (targetJson (.clickhouse ep db tbl usr sref tls)) "secret_ref" = .ok sref :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "database", "table", "user", "secret_ref", "tls"]
        rfl (by decide) (by simp))
    have h6 : optBool (targetJson (.clickhouse ep db tbl usr sref tls)) "tls" true = .ok tls :=
      optBool_of (LungSpec.Records.mkObj_get _ ["endpoint", "database", "table", "user", "secret_ref", "tls"]
        rfl (by decide) (by simp))
    simp [decodeTargetConfig, TargetConfig.kind, DestinationKind.toString, DestinationKind.ofString?,
      h1, h2, h3, h4, h5, h6, bind, Except.bind]
  | s3 ep bkt pfx reg ak sk =>
    have hpfx_get : (targetJson (.s3 ep bkt pfx reg ak sk)).getObjVal? "prefix" = .ok (.str pfx) :=
      LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "prefix", "region", "access_key_ref", "secret_key_ref"]
        rfl (by decide) (by simp)
    have h1 : reqStr (targetJson (.s3 ep bkt pfx reg ak sk)) "endpoint" = .ok ep :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "prefix", "region", "access_key_ref", "secret_key_ref"]
        rfl (by decide) (by simp))
    have h2 : reqStr (targetJson (.s3 ep bkt pfx reg ak sk)) "bucket" = .ok bkt :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "prefix", "region", "access_key_ref", "secret_key_ref"]
        rfl (by decide) (by simp))
    have h3 : reqStr (targetJson (.s3 ep bkt pfx reg ak sk)) "prefix" = .ok pfx := reqStr_of hpfx_get
    have h4 : reqStr (targetJson (.s3 ep bkt pfx reg ak sk)) "region" = .ok reg :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "prefix", "region", "access_key_ref", "secret_key_ref"]
        rfl (by decide) (by simp))
    have h5 : reqStr (targetJson (.s3 ep bkt pfx reg ak sk)) "access_key_ref" = .ok ak :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "prefix", "region", "access_key_ref", "secret_key_ref"]
        rfl (by decide) (by simp))
    have h6 : reqStr (targetJson (.s3 ep bkt pfx reg ak sk)) "secret_key_ref" = .ok sk :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "bucket", "prefix", "region", "access_key_ref", "secret_key_ref"]
        rfl (by decide) (by simp))
    simp [decodeTargetConfig, TargetConfig.kind, DestinationKind.toString, DestinationKind.ofString?,
      hpfx_get, h1, h2, h3, h4, h5, h6, bind, Except.bind]
  | otlp ep aref =>
    have h1 : reqStr (targetJson (.otlp ep aref)) "endpoint" = .ok ep :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "auth_header_ref"]
        rfl (by decide) (by simp))
    have h2 : reqStr (targetJson (.otlp ep aref)) "auth_header_ref" = .ok aref :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["endpoint", "auth_header_ref"]
        rfl (by decide) (by simp))
    simp [decodeTargetConfig, TargetConfig.kind, DestinationKind.toString, DestinationKind.ofString?,
      h1, h2, bind, Except.bind]

/-- **JSON round-trip**: `decodeConfig` inverts `BroadcastConfig.toJson` for every configuration. -/
theorem decodeConfig_toJson (cfg : BroadcastConfig) :
    decodeConfig cfg.toJson = .ok cfg := by
  have htrg_eq :
      (match cfg.target with
       | .clickhouse ep db tbl usr sref tls =>
         Json.mkObj [("endpoint", Json.str ep), ("database", Json.str db), ("table", Json.str tbl),
           ("user", Json.str usr), ("secret_ref", Json.str sref), ("tls", Json.bool tls)]
       | .s3 ep bkt pfx reg ak sk =>
         Json.mkObj [("endpoint", Json.str ep), ("bucket", Json.str bkt), ("prefix", Json.str pfx),
           ("region", Json.str reg), ("access_key_ref", Json.str ak), ("secret_key_ref", Json.str sk)]
       | .otlp ep aref =>
         Json.mkObj [("endpoint", Json.str ep), ("auth_header_ref", Json.str aref)]) = targetJson cfg.target := by
    cases cfg.target <;> rfl
  cases hkf : cfg.keyFilter with
  | none =>
    have hto : cfg.toJson = Json.mkObj
        [ ("name", Json.str cfg.name)
        , ("api_endpoint", Json.str cfg.apiEndpoint)
        , ("workspace_id", Json.str cfg.workspaceId)
        , ("management_key_ref", Json.str cfg.managementKeyRef)
        , ("type", Json.str cfg.target.kind.toString)
        , ("sampling_rate_permille", (cfg.samplingRatePermille : Json))
        , ("privacy_mode", Json.str cfg.privacyMode.toString)
        , ("config", targetJson cfg.target) ] := by
      simp [BroadcastConfig.toJson, hkf, Json.opt, htrg_eq]
    rw [hto]
    let obj := Json.mkObj
        [ ("name", Json.str cfg.name)
        , ("api_endpoint", Json.str cfg.apiEndpoint)
        , ("workspace_id", Json.str cfg.workspaceId)
        , ("management_key_ref", Json.str cfg.managementKeyRef)
        , ("type", Json.str cfg.target.kind.toString)
        , ("sampling_rate_permille", (cfg.samplingRatePermille : Json))
        , ("privacy_mode", Json.str cfg.privacyMode.toString)
        , ("config", targetJson cfg.target) ]
    change decodeConfig obj = .ok cfg
    have htype_get : obj.getObjVal? "type" = .ok (Json.str cfg.target.kind.toString) :=
      LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp)
    have hcfg_get : obj.getObjVal? "config" = .ok (targetJson cfg.target) :=
      LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp)
    have hname : reqStr obj "name" = .ok cfg.name :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp))
    have hep : reqStr obj "api_endpoint" = .ok cfg.apiEndpoint :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp))
    have hws : reqStr obj "workspace_id" = .ok cfg.workspaceId :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp))
    have hmk : reqStr obj "management_key_ref" = .ok cfg.managementKeyRef :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp))
    have hty : reqStr obj "type" = .ok cfg.target.kind.toString := reqStr_of htype_get
    have hkf_miss : optStr? obj "api_key_filter" = .ok none := by
      apply optStr?_none_absent
      apply getObjVal?_mkObj_miss
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hsr : optNat obj "sampling_rate_permille" 1000 = .ok cfg.samplingRatePermille :=
      optNat_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp))
    have hpm : optStr obj "privacy_mode" "full" = .ok cfg.privacyMode.toString :=
      optStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config"]
        rfl (by decide) (by simp))
    simp [decodeConfig, hname, hep, hws, hmk, htype_get, hty, hcfg_get,
      decodeTargetConfig_targetJson, hkf_miss, hsr, hpm, decodePrivacyMode_toString, bind, Except.bind]
    cases cfg; simp_all
  | some kf =>
    have hto : cfg.toJson = Json.mkObj
        [ ("name", Json.str cfg.name)
        , ("api_endpoint", Json.str cfg.apiEndpoint)
        , ("workspace_id", Json.str cfg.workspaceId)
        , ("management_key_ref", Json.str cfg.managementKeyRef)
        , ("type", Json.str cfg.target.kind.toString)
        , ("sampling_rate_permille", (cfg.samplingRatePermille : Json))
        , ("privacy_mode", Json.str cfg.privacyMode.toString)
        , ("config", targetJson cfg.target)
        , ("api_key_filter", Json.str kf) ] := by
      simp [BroadcastConfig.toJson, hkf, Json.opt, htrg_eq, toJson]
    rw [hto]
    let obj := Json.mkObj
        [ ("name", Json.str cfg.name)
        , ("api_endpoint", Json.str cfg.apiEndpoint)
        , ("workspace_id", Json.str cfg.workspaceId)
        , ("management_key_ref", Json.str cfg.managementKeyRef)
        , ("type", Json.str cfg.target.kind.toString)
        , ("sampling_rate_permille", (cfg.samplingRatePermille : Json))
        , ("privacy_mode", Json.str cfg.privacyMode.toString)
        , ("config", targetJson cfg.target)
        , ("api_key_filter", Json.str kf) ]
    change decodeConfig obj = .ok cfg
    have htype_get : obj.getObjVal? "type" = .ok (Json.str cfg.target.kind.toString) :=
      LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp)
    have hcfg_get : obj.getObjVal? "config" = .ok (targetJson cfg.target) :=
      LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp)
    have hname : reqStr obj "name" = .ok cfg.name :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    have hep : reqStr obj "api_endpoint" = .ok cfg.apiEndpoint :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    have hws : reqStr obj "workspace_id" = .ok cfg.workspaceId :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    have hmk : reqStr obj "management_key_ref" = .ok cfg.managementKeyRef :=
      reqStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    have hty : reqStr obj "type" = .ok cfg.target.kind.toString := reqStr_of htype_get
    have hkf_some : optStr? obj "api_key_filter" = .ok (some kf) :=
      optStr?_some (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    have hsr : optNat obj "sampling_rate_permille" 1000 = .ok cfg.samplingRatePermille :=
      optNat_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    have hpm : optStr obj "privacy_mode" "full" = .ok cfg.privacyMode.toString :=
      optStr_of (LungSpec.Records.mkObj_get _ ["name", "api_endpoint", "workspace_id", "management_key_ref", "type", "sampling_rate_permille", "privacy_mode", "config", "api_key_filter"]
        rfl (by decide) (by simp))
    simp [decodeConfig, hname, hep, hws, hmk, htype_get, hty, hcfg_get,
      decodeTargetConfig_targetJson, hkf_some, hsr, hpm, decodePrivacyMode_toString, bind, Except.bind]
    cases cfg; simp_all

/-- **Fail-closed on missing required top-level field**: if `"name"`, `"api_endpoint"`,
`"workspace_id"`, `"management_key_ref"`, or `"config"` is absent from `j`, `decodeConfig j` never succeeds. -/
theorem decodeConfig_refuses_missing_required (j : Json)
    (hmiss :
      (∃ e, j.getObjVal? "name" = .error e) ∨
      (∃ e, j.getObjVal? "api_endpoint" = .error e) ∨
      (∃ e, j.getObjVal? "workspace_id" = .error e) ∨
      (∃ e, j.getObjVal? "management_key_ref" = .error e) ∨
      (∃ e, j.getObjVal? "config" = .error e)) :
    ∀ cfg, decodeConfig j ≠ .ok cfg := by
  intro cfg hok
  unfold decodeConfig at hok
  rcases hmiss with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · simp [reqStr, h, bind, Except.bind] at hok
  · cases h1 : reqStr j "name" with
    | error _ => simp [h1, bind, Except.bind] at hok
    | ok _ => simp only [h1, bind, Except.bind] at hok; simp [reqStr, h] at hok
  · cases h1 : reqStr j "name" with
    | error _ => simp [h1, bind, Except.bind] at hok
    | ok _ => cases h2 : reqStr j "api_endpoint" with
      | error _ => simp [h1, h2, bind, Except.bind] at hok
      | ok _ => simp only [h1, h2, bind, Except.bind] at hok; simp [reqStr, h] at hok
  · cases h1 : reqStr j "name" with
    | error _ => simp [h1, bind, Except.bind] at hok
    | ok _ => cases h2 : reqStr j "api_endpoint" with
      | error _ => simp [h1, h2, bind, Except.bind] at hok
      | ok _ => cases h3 : reqStr j "workspace_id" with
        | error _ => simp [h1, h2, h3, bind, Except.bind] at hok
        | ok _ => simp only [h1, h2, h3, bind, Except.bind] at hok; simp [reqStr, h] at hok
  · cases h1 : reqStr j "name" with
    | error _ => simp [h1, bind, Except.bind] at hok
    | ok _ => cases h2 : reqStr j "api_endpoint" with
      | error _ => simp [h1, h2, bind, Except.bind] at hok
      | ok _ => cases h3 : reqStr j "workspace_id" with
        | error _ => simp [h1, h2, h3, bind, Except.bind] at hok
        | ok _ => cases h4 : reqStr j "management_key_ref" with
          | error _ => simp [h1, h2, h3, h4, bind, Except.bind] at hok
          | ok _ =>
            simp only [h1, h2, h3, h4, bind, Except.bind] at hok
            cases h5 : j.getObjVal? "type" with
            | ok _ =>
              simp only [h5] at hok
              cases h6 : reqStr j "type" with
              | error _ => simp [h6] at hok
              | ok _ => simp [h6, h] at hok
            | error _ =>
              simp only [h5] at hok
              cases h6 : reqStr j "kind" with
              | error _ => simp [h6] at hok
              | ok _ => simp [h6, h] at hok

/-- **Fail-closed on non-object JSON**: `decodeConfig` refuses any non-object JSON value. -/
theorem decodeConfig_refuses_non_object (j : Json) (hno : ∀ m, j ≠ .obj m) :
    ∀ cfg, decodeConfig j ≠ .ok cfg := by
  apply decodeConfig_refuses_missing_required
  left
  refine ⟨"object expected", ?_⟩
  cases j with
  | obj m => exact absurd rfl (hno m)
  | null => rfl
  | bool _ => rfl
  | num _ => rfl
  | str _ => rfl
  | arr _ => rfl

/-- `ExistingDestination.toJson` always exposes `"id"`, `"name"`, `"type"`, `"active"`, and `"target_key"`. -/
theorem existingDestination_toJson_fields (d : ExistingDestination) :
    d.toJson.getObjVal? "id" = .ok (.str d.id) ∧
    d.toJson.getObjVal? "name" = .ok (.str d.name) ∧
    d.toJson.getObjVal? "type" = .ok (.str d.kind.toString) ∧
    d.toJson.getObjVal? "active" = .ok (.bool d.active) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact LungSpec.Records.mkObj_get _ ["id", "name", "type", "active", "target_key"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["id", "name", "type", "active", "target_key"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["id", "name", "type", "active", "target_key"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["id", "name", "type", "active", "target_key"] rfl (by decide) (by simp)

/-- `renderRegisterOutcomeJson` encodes `"status"` and `"destination"`. -/
theorem renderRegisterOutcomeJson_fields (statusStr : String) (dest : ExistingDestination) :
    (renderRegisterOutcomeJson statusStr dest).getObjVal? "status" = .ok (.str statusStr) ∧
    (renderRegisterOutcomeJson statusStr dest).getObjVal? "destination" = .ok dest.toJson := by
  refine ⟨?_, ?_⟩
  · exact LungSpec.Records.mkObj_get _ ["status", "destination"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["status", "destination"] rfl (by decide) (by simp)

-- Witness: decodeConfig inverts BroadcastConfig.toJson for ClickHouse and S3 samples.
example : decodeConfig sampleClickHouseConfig.toJson = .ok sampleClickHouseConfig := by decide +kernel
example : decodeConfig sampleS3Config.toJson = .ok sampleS3Config := by decide +kernel

-- Witness: decodeConfig supports optional api_key_filter and documented defaults.
example :
    let minimalCh := Json.mkObj
      [ ("name", Json.str "factory-traces-ch")
      , ("api_endpoint", Json.str "https://localhost:8080/api/v1")
      , ("workspace_id", Json.str "ws-factory")
      , ("management_key_ref", Json.str "secrets-store:or-mgmt-key")
      , ("kind", Json.str "clickhouse")
      , ("config", Json.mkObj
          [ ("endpoint", Json.str "https://localhost:8443")
          , ("database", Json.str "default")
          , ("table", Json.str "OPENROUTER_TRACES")
          , ("user", Json.str "broadcast_writer")
          , ("secret_ref", Json.str "secrets-store:ch-broadcast-pass") ]) ]
    decodeConfig minimalCh = .ok sampleClickHouseConfig := by decide +kernel

-- Witness: decodeConfig refuses unknown destination type.
example :
    let badKind := Json.mkObj
      [ ("name", Json.str "x")
      , ("api_endpoint", Json.str "https://localhost:8080/api/v1")
      , ("workspace_id", Json.str "ws")
      , ("management_key_ref", Json.str "secrets-store:k")
      , ("type", Json.str "kafka")
      , ("config", Json.mkObj []) ]
    decodeConfig badKind = .error "unknown destination type 'kafka'" := by decide +kernel

-- Witness: decodeConfig refuses invalid privacy_mode.
example :
    let badPriv := Json.mkObj
      [ ("name", Json.str "factory-traces-ch")
      , ("api_endpoint", Json.str "https://localhost:8080/api/v1")
      , ("workspace_id", Json.str "ws-factory")
      , ("management_key_ref", Json.str "secrets-store:or-mgmt-key")
      , ("type", Json.str "otlp")
      , ("privacy_mode", Json.str "headers_only")
      , ("config", Json.mkObj [("endpoint", Json.str "https://localhost:4318"), ("auth_header_ref", Json.str "secrets-store:otlp")]) ]
    decodeConfig badPriv = .error "invalid privacy_mode 'headers_only' (expected full or metadata_only)" := by decide +kernel

-- Witness: ExistingDestination.toJson, renderRegisterOutcomeJson, and renderRegisterOutcomeText.
example :
    (renderRegisterOutcomeJson "created" sampleExistingCh).getObjVal? "status" = .ok (Json.str "created") :=
  (renderRegisterOutcomeJson_fields "created" sampleExistingCh).1

example :
    renderRegisterOutcomeText "already_registered" sampleExistingCh =
      "broadcast-register: already_registered (id=dest-ch-001, name=factory-traces-ch, type=clickhouse)" := by
  decide +kernel

/-! ## `Refusal.message` and Response Decoder Theorems & Witnesses -/

/-- `Refusal.message` always produces a non-empty operator diagnostic. -/
theorem refusal_message_nonempty (r : Refusal) : r.message ≠ "" := by
  intro h
  have hlen : r.message.length = 0 := by rw [h]; rfl
  cases r <;> simp [Refusal.message] at hlen

/-- **Fail-closed on missing required destination field**: if `"id"`, `"name"`, or `"config"`
is absent from `j`, `decodeExistingDestination j` never returns `.ok d`. -/
theorem decodeExistingDestination_refuses_missing_required (j : Json)
    (hmiss :
      (∃ e, j.getObjVal? "id" = .error e) ∨
      (∃ e, j.getObjVal? "name" = .error e) ∨
      (∃ e, j.getObjVal? "config" = .error e)) :
    ∀ d, decodeExistingDestination j ≠ .ok d := by
  intro d hok
  unfold decodeExistingDestination at hok
  rcases hmiss with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · simp [reqRespStr, h, bind, Except.bind] at hok
  · cases h1 : reqRespStr j "id" with
    | error _ => simp [h1, bind, Except.bind] at hok
    | ok _ => simp only [h1, bind, Except.bind] at hok; simp [reqRespStr, h] at hok
  · cases h1 : reqRespStr j "id" with
    | error _ => simp [h1, bind, Except.bind] at hok
    | ok _ => cases h2 : reqRespStr j "name" with
      | error _ => simp [h1, h2, bind, Except.bind] at hok
      | ok _ =>
        simp only [h1, h2, bind, Except.bind] at hok
        cases hty : j.getObjVal? "type" with
        | ok _ =>
          simp only [hty] at hok
          cases hrs : reqRespStr j "type" with
          | error _ => simp [hrs] at hok
          | ok ks =>
            simp only [hrs] at hok
            cases hkd : DestinationKind.ofString? ks with
            | none => simp [hkd] at hok
            | some k => simp [hkd, h] at hok
        | error _ =>
          simp only [hty] at hok
          cases hrs : reqRespStr j "kind" with
          | error _ => simp [hrs] at hok
          | ok ks =>
            simp only [hrs] at hok
            cases hkd : DestinationKind.ofString? ks with
            | none => simp [hkd] at hok
            | some k => simp [hkd, h] at hok

/-- **Fail-closed on non-object destination**: `decodeExistingDestination` refuses any non-object JSON value. -/
theorem decodeExistingDestination_refuses_non_object (j : Json) (hno : ∀ m, j ≠ .obj m) :
    ∀ d, decodeExistingDestination j ≠ .ok d := by
  apply decodeExistingDestination_refuses_missing_required
  left
  refine ⟨"object expected", ?_⟩
  cases j with
  | obj m => exact absurd rfl (hno m)
  | null => rfl
  | bool _ => rfl
  | num _ => rfl
  | str _ => rfl
  | arr _ => rfl

/-- **Fail-closed on non-array destination list**: if `j` is not a JSON array and has no `"data"` field,
`decodeExistingListJson j` never succeeds. -/
theorem decodeExistingListJson_refuses_non_array (j : Json)
    (harr : ∀ a, j ≠ .arr a) (hdata : ∃ e, j.getObjVal? "data" = .error e) :
    ∀ ds, decodeExistingListJson j ≠ .ok ds := by
  intro ds hok
  unfold decodeExistingListJson unwrapRespArray at hok
  have hga : ∃ e, j.getArr? = .error e := by
    cases j with
    | arr a => exact absurd rfl (harr a)
    | null => exact ⟨_, rfl⟩
    | bool _ => exact ⟨_, rfl⟩
    | num _ => exact ⟨_, rfl⟩
    | str _ => exact ⟨_, rfl⟩
    | obj _ => exact ⟨_, rfl⟩
  obtain ⟨e1, h1⟩ := hga
  obtain ⟨e2, h2⟩ := hdata
  simp [h1, h2, bind, Except.bind] at hok

/-- `decodeExistingList` maps `Json.parse` errors to `.jsonParse` without masking them. -/
theorem decodeExistingList_bad_json (raw e : String) (h : Json.parse raw = .error e) :
    decodeExistingList raw = .error (.jsonParse e) := by
  simp [decodeExistingList, h]

/-- `decodeExistingList` delegates parsed JSON values to `decodeExistingListJson`. -/
theorem decodeExistingList_ok_json (raw : String) (j : Json) (h : Json.parse raw = .ok j) :
    decodeExistingList raw = decodeExistingListJson j := by
  simp [decodeExistingList, h]

/-- `decodeCreatedDestination` maps `Json.parse` errors to `.jsonParse` without masking them. -/
theorem decodeCreatedDestination_bad_json (cfg : BroadcastConfig) (raw e : String)
    (h : Json.parse raw = .error e) :
    decodeCreatedDestination cfg raw = .error (.jsonParse e) := by
  simp [decodeCreatedDestination, h]

/-- `decodeCreatedDestination` delegates parsed JSON values to `decodeCreatedDestinationJson`. -/
theorem decodeCreatedDestination_ok_json (cfg : BroadcastConfig) (raw : String) (j : Json)
    (h : Json.parse raw = .ok j) :
    decodeCreatedDestination cfg raw = decodeCreatedDestinationJson cfg j := by
  simp [decodeCreatedDestination, h]

/-- **Fail-closed on missing `"id"` in created-destination fallback**: if `j` has neither `"data"`
nor `"id"`, `decodeCreatedDestinationJson cfg j` never succeeds. -/
theorem decodeCreatedDestinationJson_refuses_missing_id (cfg : BroadcastConfig) (j : Json)
    (hnodata : ∃ e, j.getObjVal? "data" = .error e)
    (hnoid : ∃ e, j.getObjVal? "id" = .error e) :
    ∀ d, decodeCreatedDestinationJson cfg j ≠ .ok d := by
  intro d hok
  obtain ⟨e1, h1⟩ := hnodata
  have hmiss : decodeExistingDestination j ≠ .ok d :=
    decodeExistingDestination_refuses_missing_required j (Or.inl hnoid) d
  unfold decodeCreatedDestinationJson at hok
  simp only [h1] at hok
  cases hd : decodeExistingDestination j with
  | ok d' =>
    simp only [hd] at hok
    cases hok
    exact hmiss hd
  | error _ =>
    obtain ⟨e2, h2⟩ := hnoid
    simp [hd, reqRespStr, h2, bind, Except.bind] at hok

-- Non-vacuity witnesses for Refusal.message and response decoders.
example : Refusal.tlsRequired.message = "tls=true is required for clickhouse destination" := by
  decide +kernel

example : (Refusal.configConflict "factory-traces-ch").message ≠ "" :=
  refusal_message_nonempty _

example :
    let chResp := Json.mkObj
      [ ("id", Json.str "dest-ch-001")
      , ("name", Json.str "factory-traces-ch")
      , ("type", Json.str "clickhouse")
      , ("active", Json.bool true)
      , ("config", Json.mkObj
          [ ("endpoint", Json.str "https://localhost:8443")
          , ("database", Json.str "default")
          , ("table", Json.str "OPENROUTER_TRACES") ]) ]
    decodeExistingDestination chResp = .ok sampleExistingCh := by decide +kernel

example :
    let s3Resp := Json.mkObj
      [ ("id", Json.str "dest-s3-1")
      , ("name", Json.str "factory-traces-r2")
      , ("kind", Json.str "s3")
      , ("config", Json.mkObj
          [ ("endpoint", Json.str "https://localhost:9000")
          , ("bucket", Json.str "lung-evidence")
          , ("prefix_path", Json.str "openrouter-traces/") ]) ]
    decodeExistingDestination s3Resp = .ok
      { id := "dest-s3-1"
      , name := "factory-traces-r2"
      , kind := .s3
      , targetKey := ("https://localhost:9000", "lung-evidence", "openrouter-traces/")
      , active := true } := by decide +kernel

example :
    let otlpResp := Json.mkObj
      [ ("id", Json.str "dest-otlp-1")
      , ("name", Json.str "factory-otlp")
      , ("type", Json.str "otlp")
      , ("active", Json.bool false)
      , ("config", Json.mkObj [("endpoint", Json.str "https://localhost:4318")]) ]
    decodeExistingDestination otlpResp = .ok
      { id := "dest-otlp-1"
      , name := "factory-otlp"
      , kind := .otlp
      , targetKey := ("https://localhost:4318", "", "")
      , active := false } := by decide +kernel

example :
    decodeExistingListJson (Json.mkObj [("data", Json.arr #[])]) = .ok [] := by decide +kernel

example :
    let minimalCreated := Json.mkObj [("data", Json.mkObj [("id", Json.str "dest-ch-new")])]
    decodeCreatedDestinationJson sampleClickHouseConfig minimalCreated = .ok
      { id := "dest-ch-new"
      , name := "factory-traces-ch"
      , kind := .clickhouse
      , targetKey := ("https://localhost:8443", "default", "OPENROUTER_TRACES")
      , active := true } := by decide +kernel

example :
    decodeExistingDestination (Json.str "not-an-object") ≠ .ok sampleExistingCh :=
  decodeExistingDestination_refuses_non_object (Json.str "not-an-object") (fun _ h => by cases h) sampleExistingCh

example :
    decodeExistingListJson (Json.str "not-an-array") ≠ .ok [] :=
  decodeExistingListJson_refuses_non_array (Json.str "not-an-array") (fun _ h => by cases h) ⟨_, rfl⟩ []

example :
    decodeCreatedDestinationJson sampleClickHouseConfig (Json.mkObj [("name", Json.str "x")]) ≠ .ok sampleExistingCh :=
  decodeCreatedDestinationJson_refuses_missing_id sampleClickHouseConfig
    (Json.mkObj [("name", Json.str "x")]) ⟨_, rfl⟩ ⟨_, rfl⟩ sampleExistingCh


/-! ## URL, Auth Header, and Registration Step Theorems & Witnesses -/

/-- `trimRightSlash.strip` drops leading `'/'` characters (which represent trailing `'/'` after reversal). -/
theorem trimRightSlash_strip_slash (cs : List Char) :
    trimRightSlash.strip ('/' :: cs) = trimRightSlash.strip cs := rfl

/-- `destinationsUrl` appends `"/observability/destinations"` to `trimRightSlash apiEndpoint`. -/
theorem destinationsUrl_eq (apiEndpoint : String) :
    destinationsUrl apiEndpoint = s!"{trimRightSlash apiEndpoint}/observability/destinations" := rfl

/-- `authHeaders` formats the `Authorization: Bearer` and `X-Workspace-Id` headers. -/
theorem authHeaders_eq (mgmtKey workspaceId : String) :
    authHeaders mgmtKey workspaceId =
      s!"Authorization: Bearer {mgmtKey}\nX-Workspace-Id: {workspaceId}" := rfl

/-- **Idempotent step planning**: when `planRegistration cfg existing` returns `.alreadyRegistered d`,
`planRegistrationStep` returns `.done d` without planning a `POST`. -/
theorem planRegistrationStep_alreadyRegistered (cfg : BroadcastConfig) (mgmtKey : String)
    (existing : List ExistingDestination) (d : ExistingDestination)
    (hplan : planRegistration cfg existing = .ok (.alreadyRegistered d)) :
    planRegistrationStep cfg mgmtKey existing = .ok (.done d) := by
  simp [planRegistrationStep, hplan]

/-- **Create step planning**: when `planRegistration cfg existing` returns `.create payload`,
`planRegistrationStep` returns `.post (destinationsUrl cfg.apiEndpoint) (authHeaders mgmtKey cfg.workspaceId) payload`. -/
theorem planRegistrationStep_create (cfg : BroadcastConfig) (mgmtKey : String)
    (existing : List ExistingDestination) (payload : String)
    (hplan : planRegistration cfg existing = .ok (.create payload)) :
    planRegistrationStep cfg mgmtKey existing =
      .ok (.post (destinationsUrl cfg.apiEndpoint) (authHeaders mgmtKey cfg.workspaceId) payload) := by
  simp [planRegistrationStep, hplan]

/-- **Fail-closed step planning**: when `planRegistration cfg existing` fails with `r`,
`planRegistrationStep` fails closed with `.error r`. -/
theorem planRegistrationStep_refuses (cfg : BroadcastConfig) (mgmtKey : String)
    (existing : List ExistingDestination) (r : Refusal)
    (hplan : planRegistration cfg existing = .error r) :
    planRegistrationStep cfg mgmtKey existing = .error r := by
  simp [planRegistrationStep, hplan]

-- Non-vacuity witnesses for trimRightSlash, destinationsUrl, authHeaders, and planRegistrationStep.
example : trimRightSlash.strip ['/', '/', '1', 'v'] = ['1', 'v'] := by
  decide +kernel

example : destinationsUrl "https://localhost:8080/api/v1/" =
    s!"{trimRightSlash "https://localhost:8080/api/v1/"}/observability/destinations" :=
  destinationsUrl_eq "https://localhost:8080/api/v1/"

example : authHeaders "tok-1" "ws-1" =
    "Authorization: Bearer tok-1\nX-Workspace-Id: ws-1" := by
  decide +kernel

example :
    planRegistrationStep sampleClickHouseConfig "tok-1" [sampleExistingCh] =
      .ok (.done sampleExistingCh) :=
  planRegistrationStep_alreadyRegistered sampleClickHouseConfig "tok-1" [sampleExistingCh] sampleExistingCh
    (planRegistration_idempotent sampleClickHouseConfig [sampleExistingCh] sampleExistingCh
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

example :
    planRegistrationStep sampleClickHouseConfig "tok-1" [] =
      .ok (.post
        (destinationsUrl sampleClickHouseConfig.apiEndpoint)
        (authHeaders "tok-1" sampleClickHouseConfig.workspaceId)
        (toCreatePayloadText sampleClickHouseConfig)) :=
  planRegistrationStep_create sampleClickHouseConfig "tok-1" []
    (toCreatePayloadText sampleClickHouseConfig)
    (planRegistration_creates_when_absent sampleClickHouseConfig [] (by decide +kernel) rfl rfl)

example :
    let conflicting := { sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }
    planRegistrationStep sampleClickHouseConfig "tok-1" [conflicting] =
      .error (.configConflict "factory-traces-ch") :=
  planRegistrationStep_refuses sampleClickHouseConfig "tok-1"
    [{ sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }]
    (.configConflict "factory-traces-ch")
    (planRegistration_refuses_conflict sampleClickHouseConfig
      [{ sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }]
      { sampleExistingCh with targetKey := ("https://localhost:8443", "other_db", "OPENROUTER_TRACES") }
      (by decide +kernel) (by simp) (by decide +kernel))

/-- `RegistrationStep.dispatch` invokes `onDone` on `.done d`. -/
theorem registrationStep_dispatch_done {α : Type} (onDone : ExistingDestination → α)
    (onPost : String → String → String → α) (d : ExistingDestination) :
    RegistrationStep.dispatch onDone onPost (.done d) = onDone d := rfl

/-- `RegistrationStep.dispatch` invokes `onPost` on `.post url hdrs payload`. -/
theorem registrationStep_dispatch_post {α : Type} (onDone : ExistingDestination → α)
    (onPost : String → String → String → α) (url hdrs payload : String) :
    RegistrationStep.dispatch onDone onPost (.post url hdrs payload) = onPost url hdrs payload := rfl

example :
    RegistrationStep.dispatch (fun d => d.id) (fun url _ _ => url) (.done sampleExistingCh) =
      "dest-ch-001" := by
  decide +kernel

example :
    RegistrationStep.dispatch (fun d => d.id) (fun url _ _ => url)
      (.post "https://localhost:8080/api/v1/observability/destinations" "h" "p") =
      "https://localhost:8080/api/v1/observability/destinations" := by
  decide +kernel

/-! ## Client Orchestration Contract (`AdapterConfig`, `ClientError`, `RegisterOutcome`, `*M`) -/

/-- Adapter configuration for Broadcast HTTP calls (all data; zero secrets). -/
structure AdapterConfig where
  timeoutMs : UInt32 := 15000
  deriving DecidableEq, Repr

/-- Typed boundary error for Broadcast destination listing and registration. -/
inductive ClientError where
  | refusal (r : Refusal)
  | secretUnavailable (ref detail : String)
  | httpFailed (detail : String)
  | responseDecode (e : ResponseDecodeError)
  deriving DecidableEq, Repr

/-- Human-readable message for `ClientError`. -/
def ClientError.message : ClientError → String
  | .refusal r => r.message
  | .secretUnavailable ref detail => s!"secret `{ref}` unavailable: {detail}"
  | .httpFailed detail => s!"http error: {detail}"
  | .responseDecode e => e.message

/-- Outcome of idempotent Broadcast destination registration. -/
inductive RegisterOutcome where
  | alreadyRegistered (destination : ExistingDestination)
  | created (destination : ExistingDestination)
  deriving DecidableEq, Repr

/-- Monadic HTTP transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> m (Except String String)`). -/
abbrev TransportM (m : Type → Type) :=
  String → String → String → String → String → UInt32 → m (Except String String)

/-- Monadic secret-reference resolver (`ref -> m (Except String String)`). -/
abbrev SecretResolverM (m : Type → Type) :=
  String → m (Except String String)

/-- Issue `GET /observability/destinations` for a validated `BroadcastConfig` and resolved `mgmtKey`,
redacting `mgmtKey` from any transport error and decoding the JSON response via `decodeExistingList`. -/
def fetchDestinationsM {m : Type → Type} [Monad m]
    (tr : TransportM m) (acfg : AdapterConfig) (validCfg : BroadcastConfig)
    (mgmtKey : String) : m (Except ClientError (List ExistingDestination)) := do
  let url := destinationsUrl validCfg.apiEndpoint
  let hdrs := authHeaders mgmtKey validCfg.workspaceId
  match ← tr "GET" url hdrs "application/json" "" acfg.timeoutMs with
  | .error err => pure (.error (.httpFailed (redactSecret mgmtKey err)))
  | .ok resp => pure ((decodeExistingList resp).mapError ClientError.responseDecode)

/-- Validate `cfg` fail-closed, resolve `managementKeyRef`, and list existing Broadcast destinations. -/
def listDestinationsWithM {m : Type → Type} [Monad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg : BroadcastConfig) : m (Except ClientError (List ExistingDestination)) := do
  match validateConfig cfg with
  | .error r => pure (.error (.refusal r))
  | .ok validCfg =>
    match ← resolve validCfg.managementKeyRef with
    | .error detail => pure (.error (.secretUnavailable validCfg.managementKeyRef detail))
    | .ok mgmtKey => fetchDestinationsM tr acfg validCfg mgmtKey

/-- Issue `POST /observability/destinations` for a validated `BroadcastConfig`, redacting `mgmtKey`
from any transport error and decoding the created destination via `decodeCreatedDestination`. -/
def postRegistrationM {m : Type → Type} [Monad m]
    (tr : TransportM m) (acfg : AdapterConfig) (validCfg : BroadcastConfig)
    (mgmtKey url hdrs payload : String) : m (Except ClientError RegisterOutcome) := do
  match ← tr "POST" url hdrs "application/json" payload acfg.timeoutMs with
  | .error err => pure (.error (.httpFailed (redactSecret mgmtKey err)))
  | .ok resp => pure (((decodeCreatedDestination validCfg resp).mapError ClientError.responseDecode).map .created)

/-- Validate `cfg` fail-closed, resolve `managementKeyRef`, fetch existing destinations, and
idempotently register via `POST /observability/destinations` only when no matching active destination exists. -/
def registerWithM {m : Type → Type} [Monad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg : BroadcastConfig) : m (Except ClientError RegisterOutcome) := do
  match validateConfig cfg with
  | .error r => pure (.error (.refusal r))
  | .ok validCfg =>
    match ← resolve validCfg.managementKeyRef with
    | .error detail => pure (.error (.secretUnavailable validCfg.managementKeyRef detail))
    | .ok mgmtKey =>
      match ← fetchDestinationsM tr acfg validCfg mgmtKey with
      | .error e => pure (.error e)
      | .ok existing =>
        match planRegistrationStep validCfg mgmtKey existing with
        | .error r => pure (.error (.refusal r))
        | .ok step =>
          step.dispatch
            (fun d => pure (.ok (.alreadyRegistered d)))
            (postRegistrationM tr acfg validCfg mgmtKey)

/-! ## Client Orchestration Theorems & Witnesses -/

/-- `ClientError.message` always produces a non-empty operator diagnostic. -/
theorem clientError_message_nonempty (e : ClientError) : e.message ≠ "" := by
  cases e with
  | refusal r => exact refusal_message_nonempty r
  | secretUnavailable ref detail =>
    intro h
    have hlen : (ClientError.secretUnavailable ref detail).message.length = 0 := by rw [h]; rfl
    simp [ClientError.message] at hlen
    have : ("secret `" : String).length = 0 := congrArg String.length hlen.1.1.1
    cases this
  | httpFailed detail =>
    intro h
    have hlen : (ClientError.httpFailed detail).message.length = 0 := by rw [h]; rfl
    simp [ClientError.message] at hlen
    have : ("http error: " : String).length = 0 := congrArg String.length hlen.1
    cases this
  | responseDecode err =>
    cases err with
    | jsonParse detail =>
      intro h
      have hlen : (ClientError.responseDecode (.jsonParse detail)).message.length = 0 := by rw [h]; rfl
      simp [ClientError.message, ResponseDecodeError.message] at hlen
      have : ("json parse error: " : String).length = 0 := congrArg String.length hlen.1
      cases this
    | decodeError detail =>
      intro h
      have hlen : (ClientError.responseDecode (.decodeError detail)).message.length = 0 := by rw [h]; rfl
      simp [ClientError.message, ResponseDecodeError.message] at hlen
      have : ("json decode error: " : String).length = 0 := congrArg String.length hlen.1
      cases this

/-- **Fail-closed pre-flight (`listDestinationsWithM`)**: an invalid `BroadcastConfig` is refused
immediately without invoking `resolve` or `tr`. -/
theorem listDestinationsWithM_refuses_invalid {m : Type → Type} [Monad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg : BroadcastConfig) (r : Refusal)
    (hval : validateConfig cfg = .error r) :
    listDestinationsWithM tr resolve acfg cfg = pure (.error (.refusal r)) := by
  simp [listDestinationsWithM, hval]

/-- **Fail-closed pre-flight (`registerWithM`)**: an invalid `BroadcastConfig` is refused
immediately without invoking `resolve` or `tr`. -/
theorem registerWithM_refuses_invalid {m : Type → Type} [Monad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg : BroadcastConfig) (r : Refusal)
    (hval : validateConfig cfg = .error r) :
    registerWithM tr resolve acfg cfg = pure (.error (.refusal r)) := by
  simp [registerWithM, hval]

/-- **Fail-closed missing secret (`listDestinationsWithM`)**: when `resolve` fails,
`listDestinationsWithM` returns `.secretUnavailable` without touching `tr`. -/
theorem listDestinationsWithM_refuses_missing_secret {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg validCfg : BroadcastConfig) (detail : String)
    (hval : validateConfig cfg = .ok validCfg)
    (hres : resolve validCfg.managementKeyRef = pure (.error detail)) :
    listDestinationsWithM tr resolve acfg cfg =
      pure (.error (.secretUnavailable validCfg.managementKeyRef detail)) := by
  simp [listDestinationsWithM, hval, hres]

/-- **Fail-closed missing secret (`registerWithM`)**: when `resolve` fails,
`registerWithM` returns `.secretUnavailable` without touching `tr`. -/
theorem registerWithM_refuses_missing_secret {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg validCfg : BroadcastConfig) (detail : String)
    (hval : validateConfig cfg = .ok validCfg)
    (hres : resolve validCfg.managementKeyRef = pure (.error detail)) :
    registerWithM tr resolve acfg cfg =
      pure (.error (.secretUnavailable validCfg.managementKeyRef detail)) := by
  simp [registerWithM, hval, hres]

/-- **Secret redaction on `GET` error**: `fetchDestinationsM` redacts `mgmtKey` from transport errors. -/
theorem fetchDestinationsM_redacts_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (acfg : AdapterConfig) (validCfg : BroadcastConfig)
    (mgmtKey err : String)
    (htr : tr "GET" (destinationsUrl validCfg.apiEndpoint)
      (authHeaders mgmtKey validCfg.workspaceId) "application/json" "" acfg.timeoutMs = pure (.error err)) :
    fetchDestinationsM tr acfg validCfg mgmtKey =
      pure (.error (.httpFailed (redactSecret mgmtKey err))) := by
  simp [fetchDestinationsM, htr]

/-- **Secret redaction on `POST` error**: `postRegistrationM` redacts `mgmtKey` from transport errors. -/
theorem postRegistrationM_redacts_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (acfg : AdapterConfig) (validCfg : BroadcastConfig)
    (mgmtKey url hdrs payload err : String)
    (htr : tr "POST" url hdrs "application/json" payload acfg.timeoutMs = pure (.error err)) :
    postRegistrationM tr acfg validCfg mgmtKey url hdrs payload =
      pure (.error (.httpFailed (redactSecret mgmtKey err))) := by
  simp [postRegistrationM, htr]

/-- **Idempotent registration (`registerWithM`)**: when `GET` returns a unique matching active
destination `d`, `registerWithM` returns `.alreadyRegistered d` without issuing a `POST`. -/
theorem registerWithM_idempotent {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg validCfg : BroadcastConfig) (mgmtKey getRaw : String)
    (existing : List ExistingDestination) (d : ExistingDestination)
    (hval : validateConfig cfg = .ok validCfg)
    (hres : resolve validCfg.managementKeyRef = pure (.ok mgmtKey))
    (hget : tr "GET" (destinationsUrl validCfg.apiEndpoint)
      (authHeaders mgmtKey validCfg.workspaceId) "application/json" "" acfg.timeoutMs = pure (.ok getRaw))
    (hdec : decodeExistingList getRaw = .ok existing)
    (hplan : planRegistration validCfg existing = .ok (.alreadyRegistered d)) :
    registerWithM tr resolve acfg cfg = pure (.ok (.alreadyRegistered d)) := by
  have hfetch : fetchDestinationsM tr acfg validCfg mgmtKey = pure (.ok existing) := by
    simp [fetchDestinationsM, hget, hdec, Except.mapError]
  have hstep : planRegistrationStep validCfg mgmtKey existing = .ok (.done d) :=
    planRegistrationStep_alreadyRegistered validCfg mgmtKey existing d hplan
  simp [registerWithM, hval, hres, hfetch, hstep, RegistrationStep.dispatch]

/-- **Fail-closed conflict/ambiguity (`registerWithM`)**: when `planRegistration` refuses with `r`,
`registerWithM` returns `.error (.refusal r)` without issuing a `POST`. -/
theorem registerWithM_refuses_plan {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg validCfg : BroadcastConfig) (mgmtKey getRaw : String)
    (existing : List ExistingDestination) (r : Refusal)
    (hval : validateConfig cfg = .ok validCfg)
    (hres : resolve validCfg.managementKeyRef = pure (.ok mgmtKey))
    (hget : tr "GET" (destinationsUrl validCfg.apiEndpoint)
      (authHeaders mgmtKey validCfg.workspaceId) "application/json" "" acfg.timeoutMs = pure (.ok getRaw))
    (hdec : decodeExistingList getRaw = .ok existing)
    (hplan : planRegistration validCfg existing = .error r) :
    registerWithM tr resolve acfg cfg = pure (.error (.refusal r)) := by
  have hfetch : fetchDestinationsM tr acfg validCfg mgmtKey = pure (.ok existing) := by
    simp [fetchDestinationsM, hget, hdec, Except.mapError]
  have hstep : planRegistrationStep validCfg mgmtKey existing = .error r :=
    planRegistrationStep_refuses validCfg mgmtKey existing r hplan
  simp [registerWithM, hval, hres, hfetch, hstep]

/-- **Create when absent (`registerWithM`)**: when `planRegistration` plans `.create payload` and
`POST` returns `postRaw` decoding to `d`, `registerWithM` returns `.ok (.created d)`. -/
theorem registerWithM_creates {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : TransportM m) (resolve : SecretResolverM m) (acfg : AdapterConfig)
    (cfg validCfg : BroadcastConfig) (mgmtKey getRaw payload postRaw : String)
    (existing : List ExistingDestination) (d : ExistingDestination)
    (hval : validateConfig cfg = .ok validCfg)
    (hres : resolve validCfg.managementKeyRef = pure (.ok mgmtKey))
    (hget : tr "GET" (destinationsUrl validCfg.apiEndpoint)
      (authHeaders mgmtKey validCfg.workspaceId) "application/json" "" acfg.timeoutMs = pure (.ok getRaw))
    (hdecGet : decodeExistingList getRaw = .ok existing)
    (hplan : planRegistration validCfg existing = .ok (.create payload))
    (hpost : tr "POST" (destinationsUrl validCfg.apiEndpoint)
      (authHeaders mgmtKey validCfg.workspaceId) "application/json" payload acfg.timeoutMs = pure (.ok postRaw))
    (hdecPost : decodeCreatedDestination validCfg postRaw = .ok d) :
    registerWithM tr resolve acfg cfg = pure (.ok (.created d)) := by
  have hfetch : fetchDestinationsM tr acfg validCfg mgmtKey = pure (.ok existing) := by
    simp [fetchDestinationsM, hget, hdecGet, Except.mapError]
  have hstep : planRegistrationStep validCfg mgmtKey existing =
      .ok (.post (destinationsUrl validCfg.apiEndpoint) (authHeaders mgmtKey validCfg.workspaceId) payload) :=
    planRegistrationStep_create validCfg mgmtKey existing payload hplan
  have hpostM : postRegistrationM tr acfg validCfg mgmtKey
      (destinationsUrl validCfg.apiEndpoint) (authHeaders mgmtKey validCfg.workspaceId) payload =
      pure (.ok (.created d)) := by
    simp [postRegistrationM, hpost, hdecPost, Except.mapError, Except.map]
  simp [registerWithM, hval, hres, hfetch, hstep, RegistrationStep.dispatch, hpostM]

-- Non-vacuity witnesses for client orchestration.
example : (ClientError.httpFailed "timeout").message ≠ "" :=
  clientError_message_nonempty _

example :
    let badCfg := { sampleClickHouseConfig with managementKeyRef := "sk-inline" }
    registerWithM (m := Id)
      (fun _ _ _ _ _ _ => .error "should not be called")
      (fun _ => .error "should not be called")
      {} badCfg =
      .error (.refusal (.inlineSecretForbidden "managementKeyRef")) :=
  registerWithM_refuses_invalid (m := Id)
    (fun _ _ _ _ _ _ => .error "should not be called")
    (fun _ => .error "should not be called")
    {} { sampleClickHouseConfig with managementKeyRef := "sk-inline" }
    (.inlineSecretForbidden "managementKeyRef")
    (by decide +kernel)

example :
    let tr : TransportM Id := fun method _ _ _ _ _ =>
      if method == "GET" then .error "upstream rejected tok-secret"
      else .ok ""
    fetchDestinationsM tr {} sampleClickHouseConfig "tok-secret" =
      .error (.httpFailed (redactSecret "tok-secret" "upstream rejected tok-secret")) :=
  fetchDestinationsM_redacts_error (m := Id)
    (fun method _ _ _ _ _ => if method == "GET" then .error "upstream rejected tok-secret" else .ok "")
    {} sampleClickHouseConfig "tok-secret" "upstream rejected tok-secret" rfl

end LungSpec.BroadcastConfig
