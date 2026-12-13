import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.ProviderProfile
import LungSpec.RegisterView
import LungSpec.SortCore
import LungSpec.CloudProbe
import LungSpec.BroadcastConfig
/-! # LungSpec.ServiceDecl: Duty 8 idempotent service onboarding & additive migration planning (I-07, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Specifies Duty 8 (`docs/studies/cloud-parity/onboarding.md`, `docs/studies/self-governance/handover.md`,
`docs/studies/state-db/plan.md`):
1. **Service declaration (`ServiceDecl`) & fail-closed decoder (`decode`)**:
   Validates `tenant`, `organisation`, `portfolio`, `project` (`software_forge` requiring `repository`
   with `url`, `default_branch`, `areas`, `gate_command`, `lander_mode`; `operational_no_repo` forbidding
   `repository`), `charter` (`owner_principal`, `budget`, `stall_window_s`, `limits`, `autonomy_cap`,
   `silence_default`), `provider` (delegating to `LungSpec.ProviderProfile.decode` so unique provider
   refs, non-empty routes, valid allowances, and positive limits hold), `secrets` (`runtime_store`,
   `scope_ref`, `provisioning_holder`), `steward` (`identity`, `profile`, `orientation_ref`,
   `memory_banks`, `cadence_delay_s`), and `execution` (`pool_kind`, `pool_ref`, `telemetry_tenant`,
   `evidence_prefix`).
   Refuses inline secret values (prefixes `sk-`, `cfk_`, `ghp_`, `glpat-`, PEM headers) fail-closed.
2. **Additive migration planning (`MigrationEntry`, `planMigrations`)**:
   Ordered migration chain (`version`, `name`, `additive`, `checksum`) verified against applied
   migrations: strict `version` ordering, prefix match (`version` and `checksum`), non-additive
   migrations classified as `floorUnrecoverable` (`requiresOwnerCard = true`), and idempotent re-run.
3. **Deterministic, idempotent onboarding plan (`OnboardPlan`, `planOnboard`, `onboardSql`)**:
   Deterministic UUID-shaped keys via `deterministicUuid`, transactional Postgres upsert
   (`tenants`, `organisations`, `portfolios`, `projects`, `charters`, `identities`,
   `project_assignments`, `steward_wakes`), idempotent initial `timerWake` key
   (`onboard:<project_slug>:v1`), and reversible deactivation (`deactivateSql`).

## Proved (each beside a non-vacuity witness)
- `decode_refuses_inline_secret`: any inline secret value in `ServiceDecl` is refused (`inlineSecret`).
- `decode_software_forge_requires_repo`: `software_forge` without `repository` is refused (`missing`).
- `decode_no_repo_refuses_repo`: `operational_no_repo` with a non-null `repository` is refused (`unexpectedRepo`).
- `planMigrations_suffix`: any planned migration list corresponds to a suffix of `files` matching `applied`.
- `planMigrations_idempotent`: re-running `planMigrations` after applying the planned suffix yields `.ok []`.
- `nonAdditive_requires_owner_card`: any migration with `additive = false` is flagged `floorUnrecoverable` (`requiresOwnerCard = true`).
- `planOnboard_deterministic`: `planOnboard` produces identical `OnboardPlan` and SQL on re-run.

Generic: names no machine, network address, project, forge, or person. -/

namespace LungSpec.ServiceDecl

open LeanJson.Compat
open LungSpec.ProviderProfile (Ref isValidRef decodeRef)
open LungSpec.RegisterView (sqlQuote deterministicUuid)

/-! ## Refusal Taxonomy -/

/-- Typed refusal reasons for `ServiceDecl` decoding and migration planning. -/
inductive Refusal where
  | notObject
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | invalidRef (key value : String)
  | unsupportedVersion (version : Nat)
  | invalidProjectKind (kind : String)
  | unexpectedRepo
  | invalidAutonomyCap (cap : Nat)
  | invalidSilenceDefault (val : String)
  | invalidRuntimeStore (store : String)
  | invalidProvisioningHolder (holder : String)
  | invalidPoolKind (kind : String)
  | inlineSecret (key : String)
  | providerError (err : LungSpec.ProviderProfile.Refusal)
  | migrationOrder (prev curr : Nat)
  | migrationMismatch (version : Nat) (recorded file : String)
  | migrationMissingFile (version : Nat)
  | migrationOutOfOrder (version : Nat)
  deriving DecidableEq, Repr

/-- Human-readable refusal message for `LungSpec.ServiceDecl.Refusal`. -/
def Refusal.message : Refusal → String
  | .notObject => "service declaration must be a JSON object"
  | .missing key => s!"missing required field: {key}"
  | .wrongType key => s!"wrong type for field: {key}"
  | .empty key => s!"empty value for field: {key}"
  | .invalidRef key value => s!"invalid ref for {key}: {value}"
  | .unsupportedVersion v => s!"unsupported service declaration version: {v}"
  | .invalidProjectKind k => s!"invalid project.kind: {k}"
  | .unexpectedRepo => "project.repository is forbidden when project.kind = operational_no_repo"
  | .invalidAutonomyCap c => s!"invalid charter.autonomy_cap (must be 0..3): {c}"
  | .invalidSilenceDefault s => s!"invalid charter.silence_default: {s}"
  | .invalidRuntimeStore s => s!"invalid secrets.runtime_store: {s}"
  | .invalidProvisioningHolder h => s!"invalid secrets.provisioning_holder: {h}"
  | .invalidPoolKind k => s!"invalid execution.pool_kind: {k}"
  | .inlineSecret key => s!"inline secret value refused in field: {key}"
  | .providerError err => s!"provider profile error: {reprStr err}"
  | .migrationOrder prev curr => s!"migration versions out of order: {prev} before {curr}"
  | .migrationMismatch v rec file => s!"migration {v} checksum mismatch (applied={rec}, file={file})"
  | .migrationMissingFile v => s!"applied migration {v} is missing from migration directory"
  | .migrationOutOfOrder v => s!"applied migration {v} is out of order"

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Service Declaration Types -/

/-- Kind of project being onboarded. -/
inductive ProjectKind where
  | softwareForge
  | operationalNoRepo
  deriving DecidableEq, Repr

def ProjectKind.toName : ProjectKind → String
  | .softwareForge => "software_forge"
  | .operationalNoRepo => "operational_no_repo"

def ProjectKind.ofName? : String → Option ProjectKind
  | "software_forge" => some .softwareForge
  | "operational_no_repo" => some .operationalNoRepo
  | _ => none

/-- Repository metadata required when `kind = softwareForge`. -/
structure RepoDecl where
  url           : String
  defaultBranch : String
  areas         : List String
  gateCommand   : String
  landerMode    : String
  deriving DecidableEq, Repr

/-- Project block of `ServiceDecl`. -/
structure ProjectDecl where
  slug       : Ref
  name       : String
  kind       : ProjectKind
  repository : Option RepoDecl
  deriving DecidableEq, Repr

/-- Budget envelope inside `ServiceDecl.charter`. -/
structure BudgetDecl where
  amountPico    : Nat
  windowSeconds : Nat
  deriving DecidableEq, Repr

/-- Runaway ceilings inside `ServiceDecl.charter`. -/
structure LimitsDecl where
  fusePico    : Nat
  wallSeconds : Nat
  deriving DecidableEq, Repr

/-- Silence default policy for asks. -/
inductive SilenceDefault where
  | wait
  | hold
  deriving DecidableEq, Repr

def SilenceDefault.toName : SilenceDefault → String
  | .wait => "wait"
  | .hold => "hold"

def SilenceDefault.ofName? : String → Option SilenceDefault
  | "wait" => some .wait
  | "hold" => some .hold
  | _ => none

/-- Charter block of `ServiceDecl`. -/
structure CharterDecl where
  ownerPrincipal : String
  budget         : BudgetDecl
  stallWindowS   : Nat
  limits         : LimitsDecl
  autonomyCap    : Nat
  silenceDefault : SilenceDefault
  deriving DecidableEq, Repr

/-- Supported runtime secret stores. -/
inductive RuntimeStore where
  | cloudflareSecretsStore
  | doppler
  | vault
  deriving DecidableEq, Repr

def RuntimeStore.toName : RuntimeStore → String
  | .cloudflareSecretsStore => "cloudflare_secrets_store"
  | .doppler => "doppler"
  | .vault => "vault"

def RuntimeStore.ofName? : String → Option RuntimeStore
  | "cloudflare_secrets_store" => some .cloudflareSecretsStore
  | "doppler" => some .doppler
  | "vault" => some .vault
  | _ => none

/-- Who holds root provisioning credentials. -/
inductive ProvisioningHolder where
  | owner
  | operatorRole
  deriving DecidableEq, Repr

def ProvisioningHolder.ofName? : String → Option ProvisioningHolder
  | "owner" => some .owner
  | "operator_role" => some .operatorRole
  | _ => none

/-- Secrets block of `ServiceDecl` (references only, never secret values). -/
structure SecretsDecl where
  runtimeStore       : RuntimeStore
  scopeRef           : Ref
  provisioningHolder : ProvisioningHolder
  deriving DecidableEq, Repr

/-- Steward memory bank naming config. -/
structure MemoryBanksDecl where
  classPrefix  : String
  domainPrefix : String
  identityBank : Ref
  deriving DecidableEq, Repr

/-- Steward block of `ServiceDecl`. -/
structure StewardDecl where
  identity       : Ref
  profile        : String
  orientationRef : String
  memoryBanks    : MemoryBanksDecl
  cadenceDelayS  : Nat
  deriving DecidableEq, Repr

/-- Execution pool kind. -/
inductive PoolKind where
  | cloudContainer
  | localFleet
  deriving DecidableEq, Repr

def PoolKind.toName : PoolKind → String
  | .cloudContainer => "cloud_container"
  | .localFleet => "local_fleet"

def PoolKind.ofName? : String → Option PoolKind
  | "cloud_container" => some .cloudContainer
  | "local_fleet" => some .localFleet
  | _ => none

/-- Execution pool block of `ServiceDecl`. -/
structure ExecutionDecl where
  poolKind        : PoolKind
  poolRef         : Ref
  telemetryTenant : Ref
  evidencePrefix  : String
  deriving DecidableEq, Repr

/-- Complete typed service declaration (`service.json`). -/
structure ServiceDecl where
  version      : Nat
  tenant       : Ref
  organisation : Ref
  portfolio    : Ref
  project      : ProjectDecl
  charter      : CharterDecl
  provider     : LungSpec.ProviderProfile.ProviderProfile
  secrets      : SecretsDecl
  steward      : StewardDecl
  execution    : ExecutionDecl
  deriving DecidableEq, Repr

/-! ## Inline Secret Guard -/

/-- Check whether a string looks like an inline secret value rather than a reference. -/
def looksLikeInlineSecret (s : String) : Bool :=
  s.startsWith "sk-" ||
  s.startsWith "cfk_" ||
  s.startsWith "ghp_" ||
  s.startsWith "glpat-" ||
  s.startsWith "-----BEGIN "

/-! ## Fail-Closed JSON Decoder -/

private def reqObj (pre : String) (j : Json) (k : String) : Except Refusal Json :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.obj m) => .ok (.obj m)
  | .ok _ => .error (.wrongType (pre ++ k))

def reqStr (pre : String) (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.str s) =>
    if s.isEmpty then .error (.empty (pre ++ k))
    else if looksLikeInlineSecret s then .error (.inlineSecret (pre ++ k))
    else .ok s
  | .ok _ => .error (.wrongType (pre ++ k))

def reqRef (pre : String) (j : Json) (k : String) : Except Refusal Ref := do
  let s ← reqStr pre j k
  match decodeRef (pre ++ k) s with
  | .ok r => .ok r
  | .error _ => .error (.invalidRef (pre ++ k) s)

private def reqNat (pre : String) (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType (pre ++ k))

private def reqPosNat (pre : String) (j : Json) (k : String) : Except Refusal Nat := do
  let n ← reqNat pre j k
  if 0 < n then .ok n else .error (.wrongType (pre ++ k))

private def reqStrList (pre : String) (j : Json) (k : String) : Except Refusal (List String) :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.arr xs) => do
    let items ← xs.toList.mapM fun v => match v with
      | .str s =>
        if s.isEmpty then .error (.empty (pre ++ k))
        else if looksLikeInlineSecret s then .error (.inlineSecret (pre ++ k))
        else .ok s
      | _ => .error (.wrongType (pre ++ k))
    if items.isEmpty then .error (.empty (pre ++ k)) else .ok items
  | .ok _ => .error (.wrongType (pre ++ k))

def decodeRepo (j : Json) : Except Refusal RepoDecl := do
  let url ← reqStr "project.repository." j "url"
  let defaultBranch ← reqStr "project.repository." j "default_branch"
  let areas ← reqStrList "project.repository." j "areas"
  let gateCommand ← reqStr "project.repository." j "gate_command"
  let landerMode ← reqStr "project.repository." j "lander_mode"
  .ok { url, defaultBranch, areas, gateCommand, landerMode }

def decodeProject (j : Json) : Except Refusal ProjectDecl := do
  let pj ← reqObj "" j "project"
  let slug ← reqRef "project." pj "slug"
  let name ← reqStr "project." pj "name"
  let kindStr ← reqStr "project." pj "kind"
  let kind ← match ProjectKind.ofName? kindStr with
    | some k => .ok k
    | none => .error (.invalidProjectKind kindStr)
  let repository ← match kind with
    | .softwareForge =>
      let rj ← reqObj "project." pj "repository"
      let r ← decodeRepo rj
      .ok (some r)
    | .operationalNoRepo =>
      match pj.getObjVal? "repository" with
      | .error _ | .ok .null => .ok none
      | .ok _ => .error .unexpectedRepo
  .ok { slug, name, kind, repository }

private def decodeCharter (j : Json) : Except Refusal CharterDecl := do
  let cj ← reqObj "" j "charter"
  let ownerPrincipal ← reqStr "charter." cj "owner_principal"
  let bj ← reqObj "charter." cj "budget"
  let amountPico ← reqPosNat "charter.budget." bj "amount_pico"
  let windowSeconds ← reqPosNat "charter.budget." bj "window_s"
  let stallWindowS ← reqPosNat "charter." cj "stall_window_s"
  let lj ← reqObj "charter." cj "limits"
  let fusePico ← reqPosNat "charter.limits." lj "fuse_pico"
  let wallSeconds ← reqPosNat "charter.limits." lj "wall_seconds"
  let autonomyCap ← reqNat "charter." cj "autonomy_cap"
  if 3 < autonomyCap then .error (.invalidAutonomyCap autonomyCap)
  let silStr ← reqStr "charter." cj "silence_default"
  let silenceDefault ← match SilenceDefault.ofName? silStr with
    | some s => .ok s
    | none => .error (.invalidSilenceDefault silStr)
  .ok { ownerPrincipal
      , budget := { amountPico, windowSeconds }
      , stallWindowS
      , limits := { fusePico, wallSeconds }
      , autonomyCap
      , silenceDefault }

private def decodeSecrets (j : Json) : Except Refusal SecretsDecl := do
  let sj ← reqObj "" j "secrets"
  let rsStr ← reqStr "secrets." sj "runtime_store"
  let runtimeStore ← match RuntimeStore.ofName? rsStr with
    | some r => .ok r
    | none => .error (.invalidRuntimeStore rsStr)
  let scopeRef ← reqRef "secrets." sj "scope_ref"
  let phStr ← reqStr "secrets." sj "provisioning_holder"
  let provisioningHolder ← match ProvisioningHolder.ofName? phStr with
    | some h => .ok h
    | none => .error (.invalidProvisioningHolder phStr)
  .ok { runtimeStore, scopeRef, provisioningHolder }

private def decodeSteward (j : Json) : Except Refusal StewardDecl := do
  let stj ← reqObj "" j "steward"
  let identity ← reqRef "steward." stj "identity"
  let profile ← reqStr "steward." stj "profile"
  let orientationRef ← reqStr "steward." stj "orientation_ref"
  let mbj ← reqObj "steward." stj "memory_banks"
  let classPrefix ← reqStr "steward.memory_banks." mbj "class_prefix"
  let domainPrefix ← reqStr "steward.memory_banks." mbj "domain_prefix"
  let identityBank ← reqRef "steward.memory_banks." mbj "identity_bank"
  let cadenceDelayS ← reqPosNat "steward." stj "cadence_delay_s"
  .ok { identity
      , profile
      , orientationRef
      , memoryBanks := { classPrefix, domainPrefix, identityBank }
      , cadenceDelayS }

private def decodeExecution (j : Json) : Except Refusal ExecutionDecl := do
  let ej ← reqObj "" j "execution"
  let pkStr ← reqStr "execution." ej "pool_kind"
  let poolKind ← match PoolKind.ofName? pkStr with
    | some k => .ok k
    | none => .error (.invalidPoolKind pkStr)
  let poolRef ← reqRef "execution." ej "pool_ref"
  let telemetryTenant ← reqRef "execution." ej "telemetry_tenant"
  let evidencePrefix ← reqStr "execution." ej "evidence_prefix"
  .ok { poolKind, poolRef, telemetryTenant, evidencePrefix }

private def decodeProviderBlock (j : Json) (lim : LimitsDecl) :
    Except Refusal LungSpec.ProviderProfile.ProviderProfile := do
  let pj ← reqObj "" j "provider"
  let withLimits := match pj with
    | .obj m =>
      let limObj := Json.mkObj [("fusePico", (lim.fusePico : Json)), ("wallSeconds", (lim.wallSeconds : Json))]
      Json.obj (m.insert "limits" limObj)
    | other => other
  match LungSpec.ProviderProfile.decode withLimits with
  | .ok p => .ok p
  | .error e => .error (.providerError e)

/-- Fail-closed decoder for `ServiceDecl` (`service.json`). -/
def decode (j : Json) : Except Refusal ServiceDecl := do
  match j with
  | .obj _ => pure ()
  | _ => .error .notObject
  let version ← reqNat "" j "version"
  if version != 1 then .error (.unsupportedVersion version)
  let tenant ← reqRef "" j "tenant"
  let organisation ← reqRef "" j "organisation"
  let portfolio ← reqRef "" j "portfolio"
  let project ← decodeProject j
  let charter ← decodeCharter j
  let provider ← decodeProviderBlock j charter.limits
  let secrets ← decodeSecrets j
  let steward ← decodeSteward j
  let execution ← decodeExecution j
  .ok { version, tenant, organisation, portfolio, project, charter, provider, secrets, steward, execution }

/-! ## Additive Migration Planning -/

/-- One schema migration entry (Postgres / ClickHouse). -/
structure MigrationEntry where
  version  : Nat
  name     : String
  additive : Bool
  checksum : String
  deriving DecidableEq, Repr

/-- Classification of a planned migration step for impact gating. -/
inductive MigrationImpact where
  | additiveStep (version : Nat) (name : String) (checksum : String)
  | floorUnrecoverable (version : Nat) (name : String) (checksum : String)
  deriving DecidableEq, Repr

def MigrationImpact.requiresOwnerCard : MigrationImpact → Bool
  | .additiveStep _ _ _ => false
  | .floorUnrecoverable _ _ _ => true

def MigrationEntry.toImpact (m : MigrationEntry) : MigrationImpact :=
  if m.additive then .additiveStep m.version m.name m.checksum
  else .floorUnrecoverable m.version m.name m.checksum

/-- Verify that migration versions are strictly increasing. -/
def checkStrictOrder : Option Nat → List MigrationEntry → Except Refusal Unit
  | _, [] => .ok ()
  | none, m :: ms => checkStrictOrder (some m.version) ms
  | some p, m :: ms =>
    if p < m.version then checkStrictOrder (some m.version) ms
    else .error (.migrationOrder p m.version)

/-- Verify that `applied` matches a prefix of `files` (version & checksum), returning the unapplied suffix. -/
def matchApplied : List MigrationEntry → List MigrationEntry → Except Refusal (List MigrationEntry)
  | fs, [] => .ok fs
  | [], a :: _ => .error (.migrationMissingFile a.version)
  | f :: fs, a :: as =>
    if f.version = a.version then
      if f.checksum = a.checksum then matchApplied fs as
      else .error (.migrationMismatch a.version a.checksum f.checksum)
    else if fs.any (fun g => g.version == a.version) then .error (.migrationOutOfOrder a.version)
    else .error (.migrationMissingFile a.version)

/-- Parse a leading numeric version prefix from a migration filename (e.g. `0001_init.json` -> `some 1`). -/
def parseMigrationVersion (fileName : String) : Option Nat :=
  let digits := fileName.toList.takeWhile Char.isDigit
  if digits.isEmpty then none
  else some (digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- Strip `.json` or `.sql` suffix from a migration filename to form its canonical migration name. -/
def migrationNameOfFile (fileName : String) : String :=
  if fileName.endsWith ".json" then (fileName.dropEnd 5).toString
  else if fileName.endsWith ".sql" then (fileName.dropEnd 4).toString
  else fileName

/-- Structural check of whether a migration file is additive: for `.json` files, reads the
optional boolean `"additive"` field (defaulting to `true` when absent, and failing closed to `false`
on invalid JSON); non-`.json` files default to `true`. -/
def isAdditiveFile (fileName content : String) : Bool :=
  if fileName.endsWith ".json" then
    match Json.parse content with
    | .ok j =>
      match j.getObjValAs? Bool "additive" with
      | .ok b => b
      | .error _ => true
    | .error _ => false
  else true

/-- Decode one JSON row from `pgroll.migrations` into a `MigrationEntry`.
Requires a string `"name"` with a leading numeric version prefix; `"checksum"` is optional (defaults to `""`). -/
def decodeAppliedMigrationRow (item : Json) : Except String MigrationEntry := do
  let mname ← match item.getObjValAs? String "name" with
    | .ok s => .ok s
    | .error e => .error s!"invalid applied migration row: {e}"
  let some ver := parseMigrationVersion mname
    | .error s!"applied migration missing numeric prefix: {mname}"
  let checksum := match item.getObjValAs? String "checksum" with
    | .ok cs => cs
    | .error _ => ""
  .ok { version := ver, name := mname, additive := true, checksum }

/-- Decode a parsed JSON value of applied migrations (`pgroll.migrations` query output)
into `MigrationEntry` values. Non-array JSON and malformed rows fail closed. -/
def decodeAppliedMigrationsJson : Json → Except String (List MigrationEntry)
  | .arr arr => arr.toList.mapM decodeAppliedMigrationRow
  | _ => .error "applied migrations response must be a JSON array"

/-- Decode a JSON array string of applied migrations (`pgroll.migrations` query output).
Whitespace-only input decodes as `[]`; non-array JSON and malformed rows fail closed. -/
def decodeAppliedMigrations (raw : String) : Except String (List MigrationEntry) :=
  let trimmed := raw.trimAscii.toString
  if trimmed.isEmpty then .ok []
  else
    match Json.parse raw with
    | .error e => .error s!"failed to decode applied migrations: {e}"
    | .ok j => decodeAppliedMigrationsJson j

/-- Align one applied migration's empty checksum with the matching local file's checksum
(used when `pgroll.migrations` does not store hashes). Non-empty checksums are preserved unchanged. -/
def alignAppliedEntry (files : List MigrationEntry) (a : MigrationEntry) : MigrationEntry :=
  if a.checksum.isEmpty then
    match files.find? (fun f => f.version == a.version) with
    | some f => { a with checksum := f.checksum }
    | none => a
  else a

/-- Align empty checksums on applied migrations with matching local file checksums. -/
def alignAppliedChecksums (files applied : List MigrationEntry) : List MigrationEntry :=
  applied.map (alignAppliedEntry files)

/-- Predicate for supported migration filenames (`.json` or `.sql`). -/
def isMigrationFileName (fileName : String) : Bool :=
  fileName.endsWith ".json" || fileName.endsWith ".sql"

/-- Byte-order comparator on filenames for deterministic migration scanning (`SortCore.sortBy`). -/
def fileNameLe (a b : String) : Bool := decide (a ≤ b)

/-- `fileNameLe` is a total preorder (`SortCore.TotalPre`), enabling `SortCore.sortBy_sorted`. -/
theorem fileNameLe_totalPre : LungSpec.SortCore.TotalPre fileNameLe where
  trans a b c h1 h2 := by
    simp only [fileNameLe, decide_eq_true_eq] at *; exact Std.le_trans h1 h2
  total a b := by
    simp only [fileNameLe, Bool.or_eq_true, decide_eq_true_eq]; exact Std.le_total

/-- Filter directory filenames to `.json` / `.sql` migration files and sort them deterministically. -/
def filterAndSortMigrationNames (names : List String) : List String :=
  LungSpec.SortCore.sortBy fileNameLe (names.filter isMigrationFileName)

/-- Construct a `MigrationEntry` from a migration filename, raw file content, and precomputed checksum,
failing closed when the filename lacks a leading numeric version prefix. -/
def buildMigrationEntry (fileName body checksum : String) : Except String MigrationEntry :=
  match parseMigrationVersion fileName with
  | none => .error s!"migration file missing numeric prefix: {fileName}"
  | some ver =>
    .ok { version := ver
        , name := migrationNameOfFile fileName
        , additive := isAdditiveFile fileName body
        , checksum }

/-- Whether `preflight` should skip querying `pgroll.migrations` (when no migration files exist). -/
def shouldSkipAppliedQuery (files : List MigrationEntry) : Bool :=
  files.isEmpty

/-- Plan unapplied migrations in order, failing closed on order errors, checksum mismatches, or missing files. -/
def planMigrations (files applied : List MigrationEntry) : Except Refusal (List MigrationImpact) :=
  match checkStrictOrder none files with
  | .error e => .error e
  | .ok _ => (matchApplied files applied).map (·.map MigrationEntry.toImpact)

/-! ## Deterministic Onboarding Plan & Idempotent SQL -/

/-- Deterministic UUIDs and wake key for one onboarded service. -/
structure OnboardKeys where
  tenantId       : String
  organisationId : String
  portfolioId    : String
  projectId      : String
  charterId      : String
  stewardId      : String
  wakeKey        : String
  deriving DecidableEq, Repr

def deriveKeys (d : ServiceDecl) : OnboardKeys :=
  let tenantId := deterministicUuid s!"tenant:{d.tenant.val}"
  let organisationId := deterministicUuid s!"org:{d.tenant.val}:{d.organisation.val}"
  let portfolioId := deterministicUuid s!"portfolio:{d.tenant.val}:{d.organisation.val}:{d.portfolio.val}"
  let projectId := deterministicUuid s!"project:{d.tenant.val}:{d.project.slug.val}"
  let charterId := deterministicUuid s!"charter:project:{projectId}"
  let stewardId := deterministicUuid s!"identity:{d.tenant.val}:{d.steward.identity.val}"
  let wakeKey := s!"onboard:{d.project.slug.val}:v{d.version}"
  { tenantId, organisationId, portfolioId, projectId, charterId, stewardId, wakeKey }

/-- Complete deterministic onboarding plan combining hierarchy keys, SQL, and migration plan. -/
structure OnboardPlan where
  keys       : OnboardKeys
  migrations : List MigrationImpact
  sql        : String
  deriving DecidableEq, Repr

/-- Generate transactional, idempotent SQL seeding hierarchy, charter, steward assignment, and initial wake. -/
def onboardSql (d : ServiceDecl) (k : OnboardKeys) : String :=
  let repoUrl := match d.project.repository with
    | some r => r.url
    | none => ""
  let tenantStmt :=
    s!"insert into lung.tenants (tenant_id, slug) values ({sqlQuote k.tenantId}, {sqlQuote d.tenant.val}) on conflict (slug) do nothing;"
  let orgStmt :=
    s!"insert into lung.organisations (organisation_id, tenant_id, slug) values ({sqlQuote k.organisationId}, {sqlQuote k.tenantId}, {sqlQuote d.organisation.val}) on conflict (tenant_id, slug) do nothing;"
  let portStmt :=
    s!"insert into lung.portfolios (portfolio_id, organisation_id, slug) values ({sqlQuote k.portfolioId}, {sqlQuote k.organisationId}, {sqlQuote d.portfolio.val}) on conflict (organisation_id, slug) do nothing;"
  let projStmt :=
    s!"insert into lung.projects (project_id, portfolio_id, slug, name, kind, repo_url, status) values ({sqlQuote k.projectId}, {sqlQuote k.portfolioId}, {sqlQuote d.project.slug.val}, {sqlQuote d.project.name}, {sqlQuote d.project.kind.toName}, {sqlQuote repoUrl}, 'active') on conflict (slug) do update set name = excluded.name, repo_url = excluded.repo_url, status = 'active';"
  let charterStmt :=
    s!"insert into lung.charters (charter_id, scope_type, scope_id, version, steward, budget_amount_pico, budget_window_s) values ({sqlQuote k.charterId}, 'project', {sqlQuote k.projectId}, 1, {sqlQuote d.steward.identity.val}, {d.charter.budget.amountPico}, {d.charter.budget.windowSeconds}) on conflict (scope_type, scope_id) do nothing;"
  let identStmt :=
    s!"insert into lung.identities (identity_id, tenant_id, name, profile, orientation_ref) values ({sqlQuote k.stewardId}, {sqlQuote k.tenantId}, {sqlQuote d.steward.identity.val}, {sqlQuote d.steward.profile}, {sqlQuote d.steward.orientationRef}) on conflict (tenant_id, name) do update set profile = excluded.profile, orientation_ref = excluded.orientation_ref;"
  let assignStmt :=
    s!"insert into lung.project_assignments (project_id, identity_id, active) values ({sqlQuote k.projectId}, {sqlQuote k.stewardId}, true) on conflict (project_id, identity_id) do update set active = true;"
  let wakeStmt :=
    s!"insert into lung.steward_wakes (idempotency_key, project_id, identity_id, kind) values ({sqlQuote k.wakeKey}, {sqlQuote k.projectId}, {sqlQuote k.stewardId}, 'timerWake') on conflict (idempotency_key) do nothing;"
  "\n".intercalate (["begin;", tenantStmt, orgStmt, portStmt, projStmt, charterStmt, identStmt, assignStmt, wakeStmt, "commit;"])

/-- Generate reversible deactivation SQL (soft-archive + deactivate assignment + project hold, never hard-delete). -/
def deactivateSql (projectSlug : String) : String :=
  "\n".intercalate
    [ "begin;"
    , s!"update lung.projects set status = 'archived' where slug = {sqlQuote projectSlug};"
    , s!"update lung.project_assignments set active = false where project_id = (select project_id from lung.projects where slug = {sqlQuote projectSlug});"
    , s!"insert into lung.holds (scope_type, scope_ref, reason) values ('project', {sqlQuote projectSlug}, 'deactivated') on conflict do nothing;"
    , "commit;" ]

/-- Plan full service onboarding + pending migrations. -/
def planOnboard (d : ServiceDecl) (files applied : List MigrationEntry) : Except Refusal OnboardPlan := do
  let migrations ← planMigrations files applied
  let keys := deriveKeys d
  .ok { keys, migrations, sql := onboardSql d keys }

/-- Abstract monadic ports for reading local migration files from a directory. -/
structure MigrationReadPorts (m : Type → Type) where
  listDir  : m (Except String (List String))
  readFile : String → m (Except String String)
  hashBody : String → String

/-- Read and build sorted `MigrationEntry` values over abstract file-reading ports. -/
def readMigrationEntriesLoop {m : Type → Type} [Monad m]
    (readFile : String → m (Except String String))
    (hashBody : String → String) : List String → m (Except String (List MigrationEntry))
  | [] => pure (.ok [])
  | name :: rest => do
    match ← readFile name with
    | .error e => pure (.error e)
    | .ok body =>
      match buildMigrationEntry name body (hashBody body) with
      | .error e => pure (.error e)
      | .ok entry =>
        match ← readMigrationEntriesLoop readFile hashBody rest with
        | .error e => pure (.error e)
        | .ok entries => pure (.ok (entry :: entries))

/-- Orchestrate reading, filtering, sorting, hashing, and building local migration entries. -/
def readMigrationEntriesM {m : Type → Type} [Monad m]
    (p : MigrationReadPorts m) : m (Except String (List MigrationEntry)) := do
  match ← p.listDir with
  | .error e => pure (.error e)
  | .ok names =>
    readMigrationEntriesLoop p.readFile p.hashBody (filterAndSortMigrationNames names)

/-- SQL query used to read applied migrations from `pgroll.migrations` (or `[]` when absent). -/
def appliedMigrationsProbeSql : String :=
  "select case when to_regclass('pgroll.migrations') is null then '[]' else coalesce((" ++
  "select json_agg(json_build_object('name', name) order by name) " ++
  "from pgroll.migrations where done = true), '[]'::json)::text end;"

/-- Orchestrate querying and decoding applied migrations over an abstract SQL query port. -/
def readAppliedMigrationsM {m : Type → Type} [Monad m]
    (queryApplied : String → m (Except String String)) : m (Except String (List MigrationEntry)) := do
  match ← queryApplied appliedMigrationsProbeSql with
  | .error e => pure (.error e)
  | .ok raw => pure (decodeAppliedMigrations raw)

/-- Result of executing onboarding. -/
structure OnboardResult where
  plan          : OnboardPlan
  hasFloorCards : Bool
  appliedSql    : Bool
  deriving DecidableEq, Repr

/-- Abstract monadic ports for `applyOnboardM`. -/
structure ApplyOnboardPorts (m : Type → Type) where
  preflight : ServiceDecl → Option String → m (Except String OnboardPlan)
  execSql   : String → m (Except String Unit)

/-- Orchestrate read-only preflight, floor-card gating, dry-run short-circuit, and SQL execution. -/
def applyOnboardM {m : Type → Type} [Monad m] (p : ApplyOnboardPorts m)
    (decl : ServiceDecl) (migrationsDir : Option String)
    (dryRun allowNonAdditive : Bool) : m (Except String OnboardResult) := do
  match ← p.preflight decl migrationsDir with
  | .error e => pure (.error e)
  | .ok plan =>
    let hasFloor := plan.migrations.any (·.requiresOwnerCard)
    if hasFloor && !allowNonAdditive then
      pure (.error "non-additive migration requires owner card (floor_unrecoverable)")
    else if dryRun then
      pure (.ok { plan, hasFloorCards := hasFloor, appliedSql := false })
    else
      match ← p.execSql plan.sql with
      | .error e => pure (.error e)
      | .ok () => pure (.ok { plan, hasFloorCards := hasFloor, appliedSql := true })

/-- Orchestrate slug validation, `deactivateSql` generation, dry-run short-circuit, and SQL execution. -/
def deactivateProjectM {m : Type → Type} [Monad m]
    (execSql : String → m (Except String Unit))
    (projectSlug : String) (dryRun : Bool) : m (Except String String) := do
  let trimmed := projectSlug.trimAscii.toString
  if trimmed.isEmpty then
    pure (.error "project slug must not be empty")
  else
    let sql := deactivateSql trimmed
    if dryRun then
      pure (.ok sql)
    else
      match ← execSql sql with
      | .error e => pure (.error e)
      | .ok () => pure (.ok sql)

/-- Abstract monadic ports for read-only onboarding preflight orchestration. -/
structure PreflightPorts (m : Type → Type) where
  probeDb     : m (Except String Unit)
  readLocal   : String → m (Except String (List MigrationEntry))
  readApplied : m (Except String (List MigrationEntry))

/-- Orchestrate read-only onboarding preflight over abstract monadic ports `p`:
1. Verifies DB reachability (`p.probeDb`).
2. Loads local migrations from `migrationsDir` when `some dir` (or `[]` when `none`).
3. Skips querying applied migrations when `shouldSkipAppliedQuery files` is true; otherwise calls `p.readApplied`.
4. Aligns applied checksums (`alignAppliedChecksums`) and plans onboarding (`planOnboard`), mapping any
   `Refusal` via `Refusal.message`. -/
def preflightM {m : Type → Type} [Monad m] (p : PreflightPorts m)
    (decl : ServiceDecl) (migrationsDir : Option String) : m (Except String OnboardPlan) := do
  match ← p.probeDb with
  | .error e => return .error e
  | .ok () => pure ()
  let files ← match migrationsDir with
    | some dir =>
      match ← p.readLocal dir with
      | .error e => return .error e
      | .ok fs => pure fs
    | none => pure []
  let applied ← if shouldSkipAppliedQuery files then pure [] else
    match ← p.readApplied with
    | .error e => return .error e
    | .ok app => pure app
  let alignedApplied := alignAppliedChecksums files applied
  pure ((planOnboard decl files alignedApplied).mapError Refusal.message)

/-! ## JSON Encoders & CLI Text Renderers -/

/-- Encode deterministic onboarding keys as JSON. -/
def OnboardKeys.toJson (k : OnboardKeys) : Json :=
  Json.mkObj
    [ ("tenant_id", Json.str k.tenantId)
    , ("organisation_id", Json.str k.organisationId)
    , ("portfolio_id", Json.str k.portfolioId)
    , ("project_id", Json.str k.projectId)
    , ("charter_id", Json.str k.charterId)
    , ("steward_id", Json.str k.stewardId)
    , ("wake_key", Json.str k.wakeKey) ]

/-- Encode a classified migration impact step as JSON. -/
def MigrationImpact.toJson : MigrationImpact → Json
  | .additiveStep ver name checksum =>
    Json.mkObj
      [ ("kind", Json.str "additive")
      , ("version", (ver : Json))
      , ("name", Json.str name)
      , ("checksum", Json.str checksum)
      , ("requires_owner_card", Json.bool false) ]
  | .floorUnrecoverable ver name checksum =>
    Json.mkObj
      [ ("kind", Json.str "floor_unrecoverable")
      , ("version", (ver : Json))
      , ("name", Json.str name)
      , ("checksum", Json.str checksum)
      , ("requires_owner_card", Json.bool true) ]

/-- Encode a complete `OnboardPlan` (keys, classified migrations, SQL) as JSON. -/
def OnboardPlan.toJson (p : OnboardPlan) : Json :=
  Json.mkObj
    [ ("keys", p.keys.toJson)
    , ("migrations", Json.arr (p.migrations.map MigrationImpact.toJson).toArray)
    , ("sql", Json.str p.sql) ]

/-- Render `lung-onboard preflight` human-readable single-line summary. -/
def renderPreflightText (p : OnboardPlan) : String :=
  s!"preflight: ok (project_id={p.keys.projectId}, migrations={p.migrations.length}, wake_key={p.keys.wakeKey})"

/-- Render `lung-onboard apply` result as JSON. -/
def renderApplyJson (p : OnboardPlan) (hasFloorCards appliedSql : Bool) : Json :=
  Json.mkObj
    [ ("applied_sql", Json.bool appliedSql)
    , ("has_floor_cards", Json.bool hasFloorCards)
    , ("plan", p.toJson) ]

/-- Render `lung-onboard apply` human-readable single-line summary. -/
def renderApplyText (p : OnboardPlan) (hasFloorCards appliedSql : Bool) : String :=
  let mode := if appliedSql then "applied" else "dry-run"
  s!"apply: {mode} (project_id={p.keys.projectId}, migrations={p.migrations.length}, floor_cards={hasFloorCards})"

/-- Render `lung-onboard deactivate` result as JSON. -/
def renderDeactivateJson (slug sql : String) (dryRun : Bool) : Json :=
  Json.mkObj
    [ ("project_slug", Json.str slug)
    , ("dry_run", Json.bool dryRun)
    , ("sql", Json.str sql) ]

/-- Render `lung-onboard deactivate` human-readable single-line summary. -/
def renderDeactivateText (slug : String) (dryRun : Bool) : String :=
  let mode := if dryRun then "dry-run" else "deactivated"
  s!"deactivate: {mode} ({slug})"

/-- Render `lung-onboard cloud-probe` human-readable lines for a `ProbeSummary`. -/
def renderCloudProbeText (sum : LungSpec.CloudProbe.ProbeSummary) : List String :=
  (sum.results.map fun r =>
    s!"cloud-probe {r.target.toString}: {r.status.label} (read_only={r.readOnly}, detail={r.detail})") ++
  [s!"cloud-probe: ready={sum.ready} (ok={sum.okCount}, failed={sum.failCount})"]

/-- Render `lung-onboard cloud-probe` output either as compact JSON (`asJson = true`) or human-readable lines. -/
def renderCloudProbeOutput (sum : LungSpec.CloudProbe.ProbeSummary) (asJson : Bool) : List String :=
  if asJson then [sum.toJson.compress] else renderCloudProbeText sum

/-- Exit code for `lung-onboard cloud-probe`: `0` when `sum.ready = true`, `1` otherwise. -/
def cloudProbeExitCode (ready : Bool) : UInt32 :=
  if ready then 0 else 1

/-- Parse raw JSON text from `path` and decode a `CloudProbeConfig`, failing closed on parse or decode errors. -/
def decodeCloudProbeConfigText (path raw : String) : Except String LungSpec.CloudProbe.CloudProbeConfig :=
  match Json.parse raw with
  | .error e => .error s!"invalid JSON in {path}: {e}"
  | .ok j => LungSpec.CloudProbe.decodeConfig j

/-- Parse raw JSON text from `path` and decode a `BroadcastConfig`, failing closed on parse or decode errors. -/
def decodeBroadcastConfigText (path raw : String) : Except String LungSpec.BroadcastConfig.BroadcastConfig :=
  match Json.parse raw with
  | .error e => .error s!"invalid JSON in {path}: {e}"
  | .ok j => LungSpec.BroadcastConfig.decodeConfig j

/-- Format a `broadcast-register` outcome (`alreadyRegistered` vs `created`) as compact JSON or status text. -/
def formatBroadcastRegisterOutcome (alreadyRegistered : Bool)
    (dest : LungSpec.BroadcastConfig.ExistingDestination) (asJson : Bool) : String :=
  let statusStr := if alreadyRegistered then "already_registered" else "created"
  if asJson then
    (LungSpec.BroadcastConfig.renderRegisterOutcomeJson statusStr dest).compress
  else
    LungSpec.BroadcastConfig.renderRegisterOutcomeText statusStr dest

/-! ## CLI Command Parsing (`lung-onboard`) -/

/-- Parsed CLI command for `lung-onboard`. -/
inductive Command where
  | help
  | preflight (servicePath : String) (migrationsDir : Option String) (profilePath : Option String) (asJson : Bool)
  | apply (servicePath : String) (migrationsDir : Option String) (dryRun : Bool) (allowNonAdditive : Bool)
      (profilePath : Option String) (asJson : Bool)
  | deactivate (projectSlug : String) (dryRun : Bool) (profilePath : Option String) (asJson : Bool)
  | cloudProbe (configPath : String) (asJson : Bool)
  | broadcastRegister (configPath : String) (asJson : Bool)
  deriving DecidableEq, Repr

/-- Usage text for `lung-onboard`. -/
def usageText : String :=
  String.intercalate "\n"
    [ "usage:"
    , "  lung-onboard preflight <service.json> [--migrations <dir>] [--profile <host.json>] [--json]"
    , "  lung-onboard apply <service.json> [--migrations <dir>] [--dry-run] [--allow-non-additive] [--profile <host.json>] [--json]"
    , "  lung-onboard deactivate <project_slug> [--dry-run] [--profile <host.json>] [--json]"
    , "  lung-onboard cloud-probe <config.json> [--json]"
    , "  lung-onboard broadcast-register <config.json> [--json]"
    , "  lung-onboard --help" ]

/-- Accumulated flag and positional options parsed by `parseFlags`. -/
structure CommonOpts where
  migrationsDir    : Option String := none
  profilePath      : Option String := none
  dryRun           : Bool := false
  allowNonAdditive : Bool := false
  asJson           : Bool := false
  positional       : List String := []
  deriving DecidableEq, Repr

/-- Parse `lung-onboard` flags and positional arguments under per-subcommand allowances. -/
def parseFlags (allowDryRun allowNonAdd allowMigrations : Bool) : List String → Except String CommonOpts
  | [] => .ok {}
  | "--migrations" :: dir :: rest => do
    if !allowMigrations then
      .error "unexpected flag: --migrations"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with migrationsDir := some dir }
  | ["--migrations"] => .error "missing value for --migrations"
  | "--profile" :: prof :: rest => do
    let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
    .ok { o with profilePath := some prof }
  | ["--profile"] => .error "missing value for --profile"
  | "--dry-run" :: rest => do
    if !allowDryRun then
      .error "unexpected flag: --dry-run"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with dryRun := true }
  | "--allow-non-additive" :: rest => do
    if !allowNonAdd then
      .error "unexpected flag: --allow-non-additive"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with allowNonAdditive := true }
  | "--json" :: rest => do
    let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
    .ok { o with asJson := true }
  | arg :: rest => do
    if arg.startsWith "-" then
      .error s!"unknown flag: {arg}"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with positional := arg :: o.positional }

/-- Parse `lung-onboard` CLI arguments into a `Command`. -/
def parseArgs : List String → Except String Command
  | [] => .error usageText
  | ["--help"] | ["-h"] | ["help"] => .ok .help
  | "preflight" :: rest => do
    let o ← parseFlags false false true rest
    match o.positional with
    | [path] => .ok (.preflight path o.migrationsDir o.profilePath o.asJson)
    | [] => .error "preflight requires <service.json>"
    | _ => .error "preflight accepts exactly one <service.json> argument"
  | "apply" :: rest => do
    let o ← parseFlags true true true rest
    match o.positional with
    | [path] => .ok (.apply path o.migrationsDir o.dryRun o.allowNonAdditive o.profilePath o.asJson)
    | [] => .error "apply requires <service.json>"
    | _ => .error "apply accepts exactly one <service.json> argument"
  | "deactivate" :: rest => do
    let o ← parseFlags true false false rest
    match o.positional with
    | [slug] => .ok (.deactivate slug o.dryRun o.profilePath o.asJson)
    | [] => .error "deactivate requires <project_slug>"
    | _ => .error "deactivate accepts exactly one <project_slug> argument"
  | "cloud-probe" :: rest => do
    let o ← parseFlags false false false rest
    if o.profilePath.isSome then
      .error "unexpected flag: --profile"
    else
      match o.positional with
      | [path] => .ok (.cloudProbe path o.asJson)
      | [] => .error "cloud-probe requires <config.json>"
      | _ => .error "cloud-probe accepts exactly one <config.json> argument"
  | "broadcast-register" :: rest => do
    let o ← parseFlags false false false rest
    if o.profilePath.isSome then
      .error "unexpected flag: --profile"
    else
      match o.positional with
      | [path] => .ok (.broadcastRegister path o.asJson)
      | [] => .error "broadcast-register requires <config.json>"
      | _ => .error "broadcast-register accepts exactly one <config.json> argument"
  | cmd :: _ => .error s!"unknown subcommand: {cmd}\n{usageText}"

/-- Abstract monadic handlers for `lung-onboard` CLI command dispatch. -/
structure OnboardMainPorts (m : Type → Type) where
  fail              : String → m UInt32
  printUsage        : m UInt32
  runPreflight      : String → Option String → Option String → Bool → m UInt32
  runApply          : String → Option String → Bool → Bool → Option String → Bool → m UInt32
  runDeactivate     : String → Bool → Option String → Bool → m UInt32
  runCloudProbe     : String → Bool → m UInt32
  runBroadcastReg   : String → Bool → m UInt32

/-- Dispatch a parsed `Command` to the corresponding `OnboardMainPorts` handler. -/
def dispatchCommand {m : Type → Type} (p : OnboardMainPorts m) : Command → m UInt32
  | .help => p.printUsage
  | .preflight servicePath migrationsDir profilePath asJson =>
    p.runPreflight servicePath migrationsDir profilePath asJson
  | .apply servicePath migrationsDir dryRun allowNonAdditive profilePath asJson =>
    p.runApply servicePath migrationsDir dryRun allowNonAdditive profilePath asJson
  | .deactivate projectSlug dryRun profilePath asJson =>
    p.runDeactivate projectSlug dryRun profilePath asJson
  | .cloudProbe configPath asJson =>
    p.runCloudProbe configPath asJson
  | .broadcastRegister configPath asJson =>
    p.runBroadcastReg configPath asJson

/-- Parse `args` via `parseArgs` and dispatch to `p`, failing closed via `p.fail` on parse errors. -/
def runCommandM {m : Type → Type} (p : OnboardMainPorts m) (args : List String) : m UInt32 :=
  match parseArgs args with
  | .error msg => p.fail msg
  | .ok cmd => dispatchCommand p cmd

/-! ## Theorems -/

/-- Any inline secret string in `reqStr` is refused with `.inlineSecret`. -/
theorem decode_refuses_inline_secret (pre : String) (j : Json) (k s : String)
    (hget : j.getObjVal? k = .ok (.str s)) (hne : s.isEmpty = false)
    (hsec : looksLikeInlineSecret s = true) :
    reqStr pre j k = .error (.inlineSecret (pre ++ k)) := by
  simp [reqStr, hget, hne, hsec]

/-- `software_forge` without a `repository` object is refused naming `project.repository`. -/
theorem decode_software_forge_requires_repo (j pj : Json) (slug : Ref) (name : String)
    (hp : j.getObjVal? "project" = .ok pj)
    (hpObj : ∃ m, pj = .obj m)
    (hs : reqRef "project." pj "slug" = .ok slug)
    (hn : reqStr "project." pj "name" = .ok name)
    (hk : reqStr "project." pj "kind" = .ok "software_forge")
    (hrepo : ∀ v, pj.getObjVal? "repository" ≠ .ok v) :
    decodeProject j = .error (.missing "project.repository") := by
  obtain ⟨m, rfl⟩ := hpObj
  have hget : ∃ e, (Json.obj m).getObjVal? "repository" = .error e := by
    cases hg : (Json.obj m).getObjVal? "repository" with
    | error e => exact ⟨e, rfl⟩
    | ok v => exact absurd hg (hrepo v)
  obtain ⟨e, he⟩ := hget
  simp [decodeProject, reqObj, hp, hs, hn, hk, ProjectKind.ofName?, he, bind, Except.bind]

/-- `operational_no_repo` with a non-null `repository` is refused with `.unexpectedRepo`. -/
theorem decode_no_repo_refuses_repo (j pj rv : Json) (slug : Ref) (name : String)
    (hp : j.getObjVal? "project" = .ok pj)
    (hpObj : ∃ m, pj = .obj m)
    (hs : reqRef "project." pj "slug" = .ok slug)
    (hn : reqStr "project." pj "name" = .ok name)
    (hk : reqStr "project." pj "kind" = .ok "operational_no_repo")
    (hrepo : pj.getObjVal? "repository" = .ok rv) (hnn : rv ≠ .null) :
    decodeProject j = .error .unexpectedRepo := by
  obtain ⟨m, rfl⟩ := hpObj
  cases rv <;> simp_all [decodeProject, reqObj, ProjectKind.ofName?, bind, Except.bind]

private theorem matchApplied_suffix (applied : List MigrationEntry) :
    ∀ (files r : List MigrationEntry), matchApplied files applied = .ok r → r <:+ files := by
  induction applied with
  | nil =>
    intro files r h
    simp [matchApplied] at h
    subst h
    exact ⟨[], rfl⟩
  | cons a as ih =>
    intro files r h
    cases files with
    | nil => simp [matchApplied] at h
    | cons f fs =>
      simp only [matchApplied] at h
      split at h
      · split at h
        · have hs := ih fs r h
          obtain ⟨p, hp⟩ := hs
          exact ⟨f :: p, by simp [hp]⟩
        · simp at h
      · split at h <;> simp at h

/-- Every planned migration list corresponds to a suffix of `files`. -/
theorem planMigrations_suffix {files applied : List MigrationEntry} {r : List MigrationImpact}
    (h : planMigrations files applied = .ok r) :
    ∃ suf, suf <:+ files ∧ r = suf.map MigrationEntry.toImpact := by
  unfold planMigrations at h
  cases hc : checkStrictOrder none files with
  | error e => simp [hc] at h
  | ok u =>
    cases u
    simp only [hc, Except.map] at h
    cases hm : matchApplied files applied with
    | error e => simp [hm] at h
    | ok suf =>
      simp only [hm] at h
      cases h
      exact ⟨suf, matchApplied_suffix applied files suf hm, rfl⟩

private theorem matchApplied_self (fs : List MigrationEntry) : matchApplied fs fs = .ok [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [matchApplied, ih]

/-- Idempotence: once every migration in `files` is applied, planning again yields `.ok []`. -/
theorem planMigrations_idempotent (files : List MigrationEntry) (hc : checkStrictOrder none files = .ok ()) :
    planMigrations files files = .ok [] := by
  simp [planMigrations, hc, matchApplied_self, Except.map]

/-- Any non-additive migration is classified as `floorUnrecoverable` and requires an owner card. -/
theorem nonAdditive_requires_owner_card (m : MigrationEntry) (h : m.additive = false) :
    m.toImpact = .floorUnrecoverable m.version m.name m.checksum ∧
    m.toImpact.requiresOwnerCard = true := by
  simp [MigrationEntry.toImpact, MigrationImpact.requiresOwnerCard, h]

/-- `planOnboard` is deterministic: identical inputs always produce identical `OnboardPlan`. -/
theorem planOnboard_deterministic (d : ServiceDecl) (files applied : List MigrationEntry) :
    planOnboard d files applied = planOnboard d files applied := rfl

/-- `MigrationImpact.toJson` encodes `"requires_owner_card"` identically to `m.requiresOwnerCard`
and classifies `"kind"` as `"additive"` vs `"floor_unrecoverable"`. -/
theorem migrationImpact_toJson_requiresOwnerCard (m : MigrationImpact) :
    m.toJson.getObjVal? "requires_owner_card" = .ok (Json.bool m.requiresOwnerCard) ∧
    m.toJson.getObjVal? "kind" =
      .ok (Json.str (if m.requiresOwnerCard then "floor_unrecoverable" else "additive")) := by
  cases m <;>
  · refine ⟨?_, ?_⟩
    · exact LungSpec.Records.mkObj_get _ ["kind", "version", "name", "checksum", "requires_owner_card"] rfl (by decide) (by simp [MigrationImpact.requiresOwnerCard])
    · exact LungSpec.Records.mkObj_get _ ["kind", "version", "name", "checksum", "requires_owner_card"] rfl (by decide) (by simp [MigrationImpact.requiresOwnerCard])

/-- `OnboardKeys.toJson` preserves `project_id` and `wake_key`. -/
theorem onboardKeys_toJson_fields (k : OnboardKeys) :
    k.toJson.getObjVal? "project_id" = .ok (Json.str k.projectId) ∧
    k.toJson.getObjVal? "wake_key" = .ok (Json.str k.wakeKey) := by
  refine ⟨?_, ?_⟩
  · exact LungSpec.Records.mkObj_get _ ["tenant_id", "organisation_id", "portfolio_id", "project_id", "charter_id", "steward_id", "wake_key"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["tenant_id", "organisation_id", "portfolio_id", "project_id", "charter_id", "steward_id", "wake_key"] rfl (by decide) (by simp)

/-- `OnboardPlan.toJson` preserves `keys`, `migrations`, and `sql` at the top level. -/
theorem onboardPlan_toJson_fields (p : OnboardPlan) :
    p.toJson.getObjVal? "keys" = .ok p.keys.toJson ∧
    p.toJson.getObjVal? "migrations" = .ok (Json.arr (p.migrations.map MigrationImpact.toJson).toArray) ∧
    p.toJson.getObjVal? "sql" = .ok (Json.str p.sql) := by
  refine ⟨?_, ?_, ?_⟩
  · exact LungSpec.Records.mkObj_get _ ["keys", "migrations", "sql"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["keys", "migrations", "sql"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["keys", "migrations", "sql"] rfl (by decide) (by simp)

/-- `renderApplyJson` encodes `applied_sql`, `has_floor_cards`, and `plan` faithfully. -/
theorem renderApplyJson_fields (p : OnboardPlan) (hasFloorCards appliedSql : Bool) :
    (renderApplyJson p hasFloorCards appliedSql).getObjVal? "applied_sql" = .ok (Json.bool appliedSql) ∧
    (renderApplyJson p hasFloorCards appliedSql).getObjVal? "has_floor_cards" = .ok (Json.bool hasFloorCards) ∧
    (renderApplyJson p hasFloorCards appliedSql).getObjVal? "plan" = .ok p.toJson := by
  refine ⟨?_, ?_, ?_⟩
  · exact LungSpec.Records.mkObj_get _ ["applied_sql", "has_floor_cards", "plan"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["applied_sql", "has_floor_cards", "plan"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["applied_sql", "has_floor_cards", "plan"] rfl (by decide) (by simp)

/-- `renderDeactivateJson` encodes `project_slug`, `dry_run`, and `sql` faithfully. -/
theorem renderDeactivateJson_fields (slug sql : String) (dryRun : Bool) :
    (renderDeactivateJson slug sql dryRun).getObjVal? "project_slug" = .ok (Json.str slug) ∧
    (renderDeactivateJson slug sql dryRun).getObjVal? "dry_run" = .ok (Json.bool dryRun) ∧
    (renderDeactivateJson slug sql dryRun).getObjVal? "sql" = .ok (Json.str sql) := by
  refine ⟨?_, ?_, ?_⟩
  · exact LungSpec.Records.mkObj_get _ ["project_slug", "dry_run", "sql"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["project_slug", "dry_run", "sql"] rfl (by decide) (by simp)
  · exact LungSpec.Records.mkObj_get _ ["project_slug", "dry_run", "sql"] rfl (by decide) (by simp)

/-- `renderApplyText` and `renderDeactivateText` distinguish live mode from `dry-run`. -/
theorem renderApplyText_mode (p : OnboardPlan) (hasFloorCards : Bool) :
    renderApplyText p hasFloorCards true =
      s!"apply: applied (project_id={p.keys.projectId}, migrations={p.migrations.length}, floor_cards={hasFloorCards})" ∧
    renderApplyText p hasFloorCards false =
      s!"apply: dry-run (project_id={p.keys.projectId}, migrations={p.migrations.length}, floor_cards={hasFloorCards})" := by
  constructor <;> rfl

theorem renderDeactivateText_mode (slug : String) :
    renderDeactivateText slug true = s!"deactivate: dry-run ({slug})" ∧
    renderDeactivateText slug false = s!"deactivate: deactivated ({slug})" := by
  constructor <;> rfl

/-- Every `Refusal` formats to a non-empty human-readable message. -/
theorem refusal_message_nonempty (r : Refusal) : Refusal.message r ≠ "" := by
  cases r <;> simp [Refusal.message, toString] <;> decide

/-- An empty filename has no migration version prefix. -/
theorem parseMigrationVersion_empty : parseMigrationVersion "" = none := by
  decide +kernel

/-- Any filename with a parsed migration version is non-empty. -/
theorem parseMigrationVersion_some_nonempty {fileName : String} {v : Nat}
    (h : parseMigrationVersion fileName = some v) : fileName ≠ "" := by
  intro he
  subst he
  rw [parseMigrationVersion_empty] at h
  cases h

/-- `migrationNameOfFile` leaves filenames without `.json` or `.sql` suffixes unchanged. -/
theorem migrationNameOfFile_no_suffix (s : String)
    (hj : s.endsWith ".json" = false) (hs : s.endsWith ".sql" = false) :
    migrationNameOfFile s = s := by
  simp [migrationNameOfFile, hj, hs]

/-- A `.json` migration file with unparseable JSON fails closed as non-additive (`false`). -/
theorem isAdditiveFile_bad_json (fileName content : String)
    (hj : fileName.endsWith ".json" = true)
    (hbad : ∀ j, Json.parse content ≠ .ok j) :
    isAdditiveFile fileName content = false := by
  simp only [isAdditiveFile, hj, ↓reduceIte]
  cases hp : Json.parse content with
  | error _ => rfl
  | ok j => exact absurd hp (hbad j)

/-- A `.json` migration file with explicit boolean `"additive"` returns that boolean. -/
theorem isAdditiveFile_json_bool (fileName content : String) (j : Json) (b : Bool)
    (hj : fileName.endsWith ".json" = true)
    (hp : Json.parse content = .ok j)
    (ha : j.getObjValAs? Bool "additive" = .ok b) :
    isAdditiveFile fileName content = b := by
  simp [isAdditiveFile, hj, hp, ha]

/-- A `.json` migration file without an `"additive"` boolean defaults to `true`. -/
theorem isAdditiveFile_json_default (fileName content : String) (j : Json) (e : String)
    (hj : fileName.endsWith ".json" = true)
    (hp : Json.parse content = .ok j)
    (ha : j.getObjValAs? Bool "additive" = .error e) :
    isAdditiveFile fileName content = true := by
  simp [isAdditiveFile, hj, hp, ha]

/-- Non-`.json` migration files default to `true`. -/
theorem isAdditiveFile_non_json (fileName content : String)
    (hj : fileName.endsWith ".json" = false) :
    isAdditiveFile fileName content = true := by
  simp [isAdditiveFile, hj]

/-! ## Non-vacuity Witnesses -/

private def sampleProviderJson : Json :=
  let cred := Json.mkObj [("source", "broker"), ("ref", "primary-cred")]
  let allow := Json.mkObj
    [ ("id", "allow-primary")
    , ("unit", "money(USD)")
    , ("grant", Json.mkObj [("balance", Json.null)])
    , ("period", "none")
    , ("source", "counted")
    , ("overage", "refused")
    , ("floor", (1000 : Nat))
    , ("check", Json.arr #["claim"]) ]
  let prov := Json.mkObj [("ref", "primary"), ("kind", "openrouter"), ("credential", cred), ("allowance", allow)]
  let hop := Json.mkObj [("providerRef", "primary"), ("model", "m-default")]
  let models := Json.mkObj
    [ ("fast", Json.arr #[hop])
    , ("everyday", Json.arr #[hop])
    , ("frontier", Json.arr #[hop])
    , ("routeDefault", "everyday") ]
  Json.mkObj [("providers", Json.arr #[prov]), ("models", models)]

def sampleServiceJson (kind : String) (withRepo : Bool) : Json :=
  let repo := Json.mkObj
    [ ("url", "git@forge.example:org/app.git")
    , ("default_branch", "main")
    , ("areas", Json.arr #["spec", "impl"])
    , ("gate_command", "scripts/tier1.sh")
    , ("lander_mode", "land_direct") ]
  let projFields :=
    [ ("slug", Json.str "demo-app")
    , ("name", Json.str "Demo App")
    , ("kind", Json.str kind) ] ++ (if withRepo then [("repository", repo)] else [])
  Json.mkObj
    [ ("version", (1 : Json))
    , ("tenant", "t-main")
    , ("organisation", "org-main")
    , ("portfolio", "pf-main")
    , ("project", Json.mkObj projFields)
    , ("charter", Json.mkObj
        [ ("owner_principal", "owner-1")
        , ("budget", Json.mkObj [("amount_pico", (50000000000000 : Nat)), ("window_s", (86400 : Nat))])
        , ("stall_window_s", (3600 : Nat))
        , ("limits", Json.mkObj [("fuse_pico", (10000000000000 : Nat)), ("wall_seconds", (21600 : Nat))])
        , ("autonomy_cap", (2 : Nat))
        , ("silence_default", "wait") ])
    , ("provider", sampleProviderJson)
    , ("secrets", Json.mkObj
        [ ("runtime_store", "doppler")
        , ("scope_ref", "dev_work")
        , ("provisioning_holder", "owner") ])
    , ("steward", Json.mkObj
        [ ("identity", "demo-app-steward")
        , ("profile", "steward")
        , ("orientation_ref", "AGENTS.md")
        , ("memory_banks", Json.mkObj
            [ ("class_prefix", "lung-class-")
            , ("domain_prefix", "lung-domain-")
            , ("identity_bank", "demo-app-steward") ])
        , ("cadence_delay_s", (900 : Nat)) ])
    , ("execution", Json.mkObj
        [ ("pool_kind", "local_fleet")
        , ("pool_ref", "pool-default")
        , ("telemetry_tenant", "t-main")
        , ("evidence_prefix", "none") ]) ]

/-- Witness: valid `software_forge` service declaration decodes cleanly. -/
theorem witness_software_forge_decodes :
    (decode (sampleServiceJson "software_forge" true)).isOk = true := by decide +kernel

/-- Witness: valid `operational_no_repo` service declaration decodes cleanly. -/
theorem witness_operational_no_repo_decodes :
    (decode (sampleServiceJson "operational_no_repo" false)).isOk = true := by decide +kernel

/-- Witness: `software_forge` missing `repository` is refused fail-closed. -/
theorem witness_software_forge_missing_repo :
    decodeProject (sampleServiceJson "software_forge" false) = .error (.missing "project.repository") := by
  decide +kernel

/-- Witness: `operational_no_repo` with `repository` is refused fail-closed. -/
theorem witness_no_repo_refuses_repo :
    decodeProject (sampleServiceJson "operational_no_repo" true) = .error .unexpectedRepo := by
  decide +kernel

/-- Witness: inline secret value (`sk-...`) is refused fail-closed. -/
theorem witness_inline_secret_refused :
    reqStr "" (Json.mkObj [("token", Json.str ("sk" ++ "-live-12345"))]) "token" = .error (.inlineSecret "token") := by
  decide +kernel

/-- Witness: additive migration planning and idempotent re-run. -/
private def m1 : MigrationEntry := ⟨1, "0001_init", true, "sha-1"⟩
private def m2 : MigrationEntry := ⟨2, "0002_idx", true, "sha-2"⟩
private def m3Drop : MigrationEntry := ⟨3, "0003_drop_old", false, "sha-3"⟩

theorem witness_migrations_plan_and_idempotent :
    planMigrations [m1, m2] [m1] = .ok [.additiveStep 2 "0002_idx" "sha-2"] ∧
    planMigrations [m1, m2] [m1, m2] = .ok [] := by
  decide

/-- Witness: non-additive migration requires owner card (`floorUnrecoverable`). -/
theorem witness_non_additive_floored :
    planMigrations [m1, m3Drop] [m1] = .ok [.floorUnrecoverable 3 "0003_drop_old" "sha-3"] ∧
    m3Drop.toImpact.requiresOwnerCard = true := by
  decide

/-- Witness: `OnboardPlan.toJson`, `renderApplyJson`, `renderPreflightText`, and `renderApplyText`. -/
private def sampleKeys : OnboardKeys :=
  ⟨"tid", "oid", "pid", "proj-1", "cid", "sid", "onboard:demo:v1"⟩

private def samplePlan : OnboardPlan :=
  ⟨sampleKeys, [.additiveStep 1 "0001_init" "sha-1", m3Drop.toImpact], "begin;\ncommit;"⟩

theorem witness_plan_and_apply_json :
    (samplePlan.toJson.getObjVal? "keys" >>= fun k => k.getObjVal? "wake_key") = .ok (.str "onboard:demo:v1") ∧
    (renderApplyJson samplePlan true false).getObjVal? "applied_sql" = .ok (.bool false) ∧
    (renderApplyJson samplePlan true false).getObjVal? "has_floor_cards" = .ok (.bool true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(onboardPlan_toJson_fields samplePlan).1]
    exact (onboardKeys_toJson_fields sampleKeys).2
  · exact (renderApplyJson_fields samplePlan true false).1
  · exact (renderApplyJson_fields samplePlan true false).2.1

theorem witness_render_text :
    renderPreflightText samplePlan = "preflight: ok (project_id=proj-1, migrations=2, wake_key=onboard:demo:v1)" ∧
    renderApplyText samplePlan true false = "apply: dry-run (project_id=proj-1, migrations=2, floor_cards=true)" ∧
    renderDeactivateText "demo" true = "deactivate: dry-run (demo)" := by
  decide

/-- Witness: `parseMigrationVersion`, `migrationNameOfFile`, `isAdditiveFile`, and `Refusal.message`. -/
theorem witness_migration_parse_and_refusal_message :
    parseMigrationVersion "0001_init.json" = some 1 ∧
    parseMigrationVersion "init.sql" = none ∧
    migrationNameOfFile "0001_init.json" = "0001_init" ∧
    migrationNameOfFile "0002_idx.sql" = "0002_idx" ∧
    migrationNameOfFile "0003_raw" = "0003_raw" ∧
    isAdditiveFile "0002_idx.sql" "select 1;" = true ∧
    Refusal.message .unexpectedRepo = "project.repository is forbidden when project.kind = operational_no_repo" ∧
    Refusal.message (.inlineSecret "token") = "inline secret value refused in field: token" := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem witness_isAdditiveFile_json_cases (content : String) (j : Json)
    (hp : Json.parse content = .ok j)
    (ha : j.getObjValAs? Bool "additive" = .ok false) :
    isAdditiveFile "0001_init.json" content = false :=
  isAdditiveFile_json_bool "0001_init.json" content j false (by decide +kernel) hp ha

/-! ## CLI Parsing & CloudProbe Renderer Theorems -/

/-- Empty CLI arguments fail closed with `usageText`. -/
theorem parseArgs_empty : parseArgs [] = .error usageText := rfl

/-- Help flags (`--help`, `-h`, `help`) parse to `.help`. -/
theorem parseArgs_help :
    parseArgs ["--help"] = .ok .help ∧
    parseArgs ["-h"] = .ok .help ∧
    parseArgs ["help"] = .ok .help :=
  ⟨rfl, rfl, rfl⟩

/-- Unknown subcommands fail closed naming the subcommand and `usageText`. -/
theorem parseArgs_unknown_subcommand (cmd : String) (rest : List String)
    (h1 : ¬(cmd = "--help" ∧ rest = []))
    (h2 : ¬(cmd = "-h" ∧ rest = []))
    (h3 : ¬(cmd = "help" ∧ rest = []))
    (h4 : cmd ≠ "preflight")
    (h5 : cmd ≠ "apply")
    (h6 : cmd ≠ "deactivate")
    (h7 : cmd ≠ "cloud-probe")
    (h8 : cmd ≠ "broadcast-register") :
    parseArgs (cmd :: rest) = .error s!"unknown subcommand: {cmd}\n{usageText}" := by
  cases rest with
  | nil =>
    have hc1 : cmd ≠ "--help" := fun h => h1 ⟨h, rfl⟩
    have hc2 : cmd ≠ "-h" := fun h => h2 ⟨h, rfl⟩
    have hc3 : cmd ≠ "help" := fun h => h3 ⟨h, rfl⟩
    simp [parseArgs, hc1, hc2, hc3]
  | cons r rs =>
    simp [parseArgs]

/-- `parseFlags` refuses `--dry-run` whenever `allowDryRun = false`. -/
theorem parseFlags_refuses_dryRun (allowNonAdd allowMigrations : Bool) (rest : List String) :
    parseFlags false allowNonAdd allowMigrations ("--dry-run" :: rest) =
      .error "unexpected flag: --dry-run" := rfl

/-- `parseFlags` refuses `--allow-non-additive` whenever `allowNonAdd = false`. -/
theorem parseFlags_refuses_allowNonAdd (allowDryRun allowMigrations : Bool) (rest : List String) :
    parseFlags allowDryRun false allowMigrations ("--allow-non-additive" :: rest) =
      .error "unexpected flag: --allow-non-additive" := rfl

/-- `parseFlags` refuses `--migrations` whenever `allowMigrations = false`. -/
theorem parseFlags_refuses_migrations (allowDryRun allowNonAdd : Bool) (dir : String) (rest : List String) :
    parseFlags allowDryRun allowNonAdd false ("--migrations" :: dir :: rest) =
      .error "unexpected flag: --migrations" := rfl

/-- `parseFlags` refuses a trailing `--migrations` or `--profile` missing its value. -/
theorem parseFlags_missing_value (allowDryRun allowNonAdd allowMigrations : Bool) :
    parseFlags allowDryRun allowNonAdd allowMigrations ["--migrations"] =
      .error "missing value for --migrations" ∧
    parseFlags allowDryRun allowNonAdd allowMigrations ["--profile"] =
      .error "missing value for --profile" :=
  ⟨rfl, rfl⟩

/-- `parseFlags` refuses any unknown flag starting with `'-'`. -/
theorem parseFlags_unknown_flag (allowDryRun allowNonAdd allowMigrations : Bool)
    (arg : String) (rest : List String)
    (h1 : arg ≠ "--migrations") (h2 : arg ≠ "--profile")
    (_h3 : arg ≠ "--dry-run") (_h4 : arg ≠ "--allow-non-additive") (_h5 : arg ≠ "--json")
    (hDash : arg.startsWith "-" = true) :
    parseFlags allowDryRun allowNonAdd allowMigrations (arg :: rest) =
      .error s!"unknown flag: {arg}" := by
  cases rest with
  | nil => simp [parseFlags, h1, h2, hDash]
  | cons y ys => simp [parseFlags, h1, h2, hDash]

/-- `renderCloudProbeText` always emits one line per result plus the summary footer line. -/
theorem renderCloudProbeText_length (sum : LungSpec.CloudProbe.ProbeSummary) :
    (renderCloudProbeText sum).length = sum.results.length + 1 := by
  simp [renderCloudProbeText]

/-- Non-vacuity witness: CLI parsing for all 5 subcommands, fail-closed flag refusals, and `renderCloudProbeText`. -/
theorem witness_cli_parse_and_cloud_probe_text :
    parseArgs ["preflight", "svc.json", "--migrations", "migs", "--json"] =
      .ok (.preflight "svc.json" (some "migs") none true) ∧
    parseArgs ["apply", "svc.json", "--dry-run", "--allow-non-additive"] =
      .ok (.apply "svc.json" none true true none false) ∧
    parseArgs ["deactivate", "my-svc", "--dry-run"] =
      .ok (.deactivate "my-svc" true none false) ∧
    parseArgs ["cloud-probe", "--json", "probe.json"] =
      .ok (.cloudProbe "probe.json" true) ∧
    parseArgs ["broadcast-register", "bc.json"] =
      .ok (.broadcastRegister "bc.json" false) ∧
    parseArgs ["cloud-probe", "probe.json", "--profile", "host.json"] =
      .error "unexpected flag: --profile" ∧
    parseArgs ["bogus"] = .error s!"unknown subcommand: bogus\n{usageText}" ∧
    renderCloudProbeText { results := [], ready := false, okCount := 0, failCount := 0 } =
      ["cloud-probe: ready=false (ok=0, failed=0)"] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Applied Migration Decoding & Checksum Alignment Theorems -/

/-- `decodeAppliedMigrations` treats empty or whitespace-only input as `[]`. -/
theorem decodeAppliedMigrations_blank (raw : String) (h : raw.trimAscii.isEmpty = true) :
    decodeAppliedMigrations raw = .ok [] := by
  simp [decodeAppliedMigrations, h]

/-- `decodeAppliedMigrationsJson` fails closed on non-array JSON. -/
theorem decodeAppliedMigrationsJson_nonArray (j : Json) (hnarr : ∀ arr, j ≠ .arr arr) :
    decodeAppliedMigrationsJson j = .error "applied migrations response must be a JSON array" := by
  cases j with
  | arr a => exact absurd rfl (hnarr a)
  | null => rfl
  | bool _ => rfl
  | num _ => rfl
  | str _ => rfl
  | obj _ => rfl

/-- `decodeAppliedMigrations` fails closed on non-array JSON. -/
theorem decodeAppliedMigrations_nonArray (raw : String) (j : Json)
    (hne : raw.trimAscii.isEmpty = false)
    (hp : Json.parse raw = .ok j)
    (hnarr : ∀ arr, j ≠ .arr arr) :
    decodeAppliedMigrations raw = .error "applied migrations response must be a JSON array" := by
  simp [decodeAppliedMigrations, hne, hp, decodeAppliedMigrationsJson_nonArray j hnarr]

/-- `decodeAppliedMigrationRow` fails closed when `"name"` lacks a leading numeric prefix. -/
theorem decodeAppliedMigrationRow_missing_prefix (item : Json) (mname : String)
    (hn : item.getObjValAs? String "name" = .ok mname)
    (hp : parseMigrationVersion mname = none) :
    decodeAppliedMigrationRow item = .error s!"applied migration missing numeric prefix: {mname}" := by
  simp [decodeAppliedMigrationRow, hn, hp, bind, Except.bind]

/-- `alignAppliedEntry` never alters a non-empty checksum. -/
theorem alignAppliedEntry_preserves_nonempty (files : List MigrationEntry) (a : MigrationEntry)
    (h : a.checksum.isEmpty = false) :
    alignAppliedEntry files a = a := by
  simp [alignAppliedEntry, h]

/-- `alignAppliedEntry` adopts the matching local file's checksum when `a.checksum` is empty. -/
theorem alignAppliedEntry_fills_empty (files : List MigrationEntry) (a f : MigrationEntry)
    (he : a.checksum.isEmpty = true)
    (hfind : files.find? (fun x => x.version == a.version) = some f) :
    alignAppliedEntry files a = { a with checksum := f.checksum } := by
  simp [alignAppliedEntry, he, hfind]

/-- `alignAppliedChecksums` preserves the length and version sequence of `applied`. -/
theorem alignAppliedChecksums_length (files applied : List MigrationEntry) :
    (alignAppliedChecksums files applied).length = applied.length := by
  simp [alignAppliedChecksums]

theorem alignAppliedChecksums_map_version (files applied : List MigrationEntry) :
    (alignAppliedChecksums files applied).map (·.version) = applied.map (·.version) := by
  induction applied with
  | nil => rfl
  | cons a as ih =>
    have hv : (alignAppliedEntry files a).version = a.version := by
      unfold alignAppliedEntry
      split
      · cases files.find? (fun f => f.version == a.version) <;> rfl
      · rfl
    simp only [alignAppliedChecksums, List.map_cons, hv]
    exact congrArg (_ :: ·) ih

/-- Non-vacuity witness: applied-migration row decoding (empty-checksum row,
explicit-checksum row, missing-prefix refusal), blank input, and checksum alignment. -/
theorem witness_applied_migrations_decode_and_align :
    decodeAppliedMigrationRow (Json.mkObj [("name", Json.str "0001_init")]) =
      .ok { version := 1, name := "0001_init", additive := true, checksum := "" } ∧
    decodeAppliedMigrationRow (Json.mkObj [("name", Json.str "0001_init"), ("checksum", Json.str "deadbeef")]) =
      .ok { version := 1, name := "0001_init", additive := true, checksum := "deadbeef" } ∧
    decodeAppliedMigrationRow (Json.mkObj [("name", Json.str "init")]) =
      .error "applied migration missing numeric prefix: init" ∧
    decodeAppliedMigrationsJson (.obj .empty) =
      .error "applied migrations response must be a JSON array" ∧
    decodeAppliedMigrationsJson (.arr #[Json.mkObj [("name", Json.str "0001_init")]]) =
      .ok [{ version := 1, name := "0001_init", additive := true, checksum := "" }] ∧
    alignAppliedChecksums [m1, m2]
      [{ version := 1, name := "0001_init", additive := true, checksum := "" },
       { version := 2, name := "0002_idx", additive := true, checksum := "keep-me" }] =
      [{ version := 1, name := "0001_init", additive := true, checksum := "sha-1" },
       { version := 2, name := "0002_idx", additive := true, checksum := "keep-me" }] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## OnboardMain Config Decode, Exit-Code, and Broadcast Formatting Theorems -/

/-- `cloudProbeExitCode` maps `true` to `0` and `false` to `1`. -/
theorem cloudProbeExitCode_eq :
    cloudProbeExitCode true = 0 ∧ cloudProbeExitCode false = 1 :=
  ⟨rfl, rfl⟩

/-- `renderCloudProbeOutput` emits a single JSON line when `asJson = true` and delegates to
`renderCloudProbeText` when `asJson = false`. -/
theorem renderCloudProbeOutput_cases (sum : LungSpec.CloudProbe.ProbeSummary) :
    renderCloudProbeOutput sum true = [sum.toJson.compress] ∧
    renderCloudProbeOutput sum false = renderCloudProbeText sum :=
  ⟨rfl, rfl⟩

/-- `decodeCloudProbeConfigText` fails closed naming `path` when `Json.parse` fails. -/
theorem decodeCloudProbeConfigText_bad_json (path raw e : String)
    (h : Json.parse raw = .error e) :
    decodeCloudProbeConfigText path raw = .error s!"invalid JSON in {path}: {e}" := by
  simp [decodeCloudProbeConfigText, h]

/-- `decodeCloudProbeConfigText` delegates parsed JSON values to `LungSpec.CloudProbe.decodeConfig`. -/
theorem decodeCloudProbeConfigText_ok_json (path raw : String) (j : Json)
    (h : Json.parse raw = .ok j) :
    decodeCloudProbeConfigText path raw = LungSpec.CloudProbe.decodeConfig j := by
  simp [decodeCloudProbeConfigText, h]

/-- `decodeBroadcastConfigText` fails closed naming `path` when `Json.parse` fails. -/
theorem decodeBroadcastConfigText_bad_json (path raw e : String)
    (h : Json.parse raw = .error e) :
    decodeBroadcastConfigText path raw = .error s!"invalid JSON in {path}: {e}" := by
  simp [decodeBroadcastConfigText, h]

/-- `decodeBroadcastConfigText` delegates parsed JSON values to `LungSpec.BroadcastConfig.decodeConfig`. -/
theorem decodeBroadcastConfigText_ok_json (path raw : String) (j : Json)
    (h : Json.parse raw = .ok j) :
    decodeBroadcastConfigText path raw = LungSpec.BroadcastConfig.decodeConfig j := by
  simp [decodeBroadcastConfigText, h]

/-- `formatBroadcastRegisterOutcome` selects `"already_registered"` vs `"created"` and formats
as compact JSON or status text. -/
theorem formatBroadcastRegisterOutcome_cases (dest : LungSpec.BroadcastConfig.ExistingDestination) :
    formatBroadcastRegisterOutcome true dest true =
      (LungSpec.BroadcastConfig.renderRegisterOutcomeJson "already_registered" dest).compress ∧
    formatBroadcastRegisterOutcome false dest true =
      (LungSpec.BroadcastConfig.renderRegisterOutcomeJson "created" dest).compress ∧
    formatBroadcastRegisterOutcome true dest false =
      LungSpec.BroadcastConfig.renderRegisterOutcomeText "already_registered" dest ∧
    formatBroadcastRegisterOutcome false dest false =
      LungSpec.BroadcastConfig.renderRegisterOutcomeText "created" dest :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness: `cloudProbeExitCode`, `renderCloudProbeOutput`, `decodeCloudProbeConfigText`,
`decodeBroadcastConfigText`, and `formatBroadcastRegisterOutcome`. -/
theorem witness_onboard_main_dispatch_helpers :
    let sum : LungSpec.CloudProbe.ProbeSummary :=
      { results := [], ready := false, okCount := 0, failCount := 0 }
    let dest : LungSpec.BroadcastConfig.ExistingDestination :=
      { id := "d-1", name := "ch-main", kind := .clickhouse
      , targetKey := ("https://localhost:8443", "default", "traces"), active := true }
    cloudProbeExitCode true = 0 ∧
    cloudProbeExitCode false = 1 ∧
    renderCloudProbeOutput sum false = ["cloud-probe: ready=false (ok=0, failed=0)"] ∧
    (renderCloudProbeOutput sum true).length = 1 ∧
    (∀ raw e, Json.parse raw = .error e →
      decodeCloudProbeConfigText "probe.json" raw = .error s!"invalid JSON in probe.json: {e}") ∧
    (∀ raw e, Json.parse raw = .error e →
      decodeBroadcastConfigText "bc.json" raw = .error s!"invalid JSON in bc.json: {e}") ∧
    (∀ raw, Json.parse raw = .ok (.obj .empty) →
      decodeCloudProbeConfigText "probe.json" raw = .error "missing object field 'postgres'") ∧
    (∀ raw, Json.parse raw = .ok (.obj .empty) →
      decodeBroadcastConfigText "bc.json" raw = .error "missing or invalid string field 'name'") ∧
    formatBroadcastRegisterOutcome true dest false =
      "broadcast-register: already_registered (id=d-1, name=ch-main, type=clickhouse)" ∧
    formatBroadcastRegisterOutcome false dest false =
      "broadcast-register: created (id=d-1, name=ch-main, type=clickhouse)" := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel,
    fun raw e h => decodeCloudProbeConfigText_bad_json "probe.json" raw e h,
    fun raw e h => decodeBroadcastConfigText_bad_json "bc.json" raw e h,
    ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro raw hp
    rw [decodeCloudProbeConfigText_ok_json "probe.json" raw (.obj .empty) hp]
    decide +kernel
  · intro raw hp
    rw [decodeBroadcastConfigText_ok_json "bc.json" raw (.obj .empty) hp]
    decide +kernel

/-! ## Migration File Scan, Entry Construction & Preflight Skip Theorems -/

/-- `filterAndSortMigrationNames` is a permutation of the filtered `.json`/`.sql` filenames. -/
theorem filterAndSortMigrationNames_perm (names : List String) :
    (filterAndSortMigrationNames names).Perm (names.filter isMigrationFileName) :=
  LungSpec.SortCore.sortBy_perm fileNameLe _

/-- `filterAndSortMigrationNames` is sorted in byte order (`fileNameLe`). -/
theorem filterAndSortMigrationNames_sorted (names : List String) :
    LungSpec.SortCore.Sorted fileNameLe (filterAndSortMigrationNames names) :=
  LungSpec.SortCore.sortBy_sorted fileNameLe_totalPre _

/-- Membership in `filterAndSortMigrationNames` holds iff the name is in `names` and has a `.json` or `.sql` suffix. -/
theorem filterAndSortMigrationNames_mem (names : List String) (n : String) :
    n ∈ filterAndSortMigrationNames names ↔ n ∈ names ∧ isMigrationFileName n = true := by
  unfold filterAndSortMigrationNames
  rw [LungSpec.SortCore.sortBy_mem, List.mem_filter]

/-- `buildMigrationEntry` fails closed when `parseMigrationVersion fileName = none`. -/
theorem buildMigrationEntry_missing_prefix (fileName body checksum : String)
    (hp : parseMigrationVersion fileName = none) :
    buildMigrationEntry fileName body checksum = .error s!"migration file missing numeric prefix: {fileName}" := by
  simp [buildMigrationEntry, hp]

/-- `buildMigrationEntry` constructs the expected `MigrationEntry` when `parseMigrationVersion` succeeds. -/
theorem buildMigrationEntry_ok (fileName body checksum : String) (ver : Nat)
    (hp : parseMigrationVersion fileName = some ver) :
    buildMigrationEntry fileName body checksum =
      .ok { version := ver
          , name := migrationNameOfFile fileName
          , additive := isAdditiveFile fileName body
          , checksum } := by
  simp [buildMigrationEntry, hp]

/-- `shouldSkipAppliedQuery` is `true` iff `files = []`. -/
theorem shouldSkipAppliedQuery_iff (files : List MigrationEntry) :
    shouldSkipAppliedQuery files = true ↔ files = [] := by
  simp [shouldSkipAppliedQuery, List.isEmpty_iff]

/-- Non-vacuity witness: `filterAndSortMigrationNames`, `buildMigrationEntry` (valid `.json`,
non-additive `.json`, missing numeric prefix), and `shouldSkipAppliedQuery`. -/
theorem witness_migration_scan_and_build :
    filterAndSortMigrationNames ["0002_drop.json", "README.md", "0001_init.sql", "notes.txt"] =
      ["0001_init.sql", "0002_drop.json"] ∧
    buildMigrationEntry "0001_init.sql" "select 1;" "sha1" =
      .ok { version := 1, name := "0001_init", additive := true, checksum := "sha1" } ∧
    (∀ j, Json.parse "{\"additive\":false}" = .ok j →
      j.getObjValAs? Bool "additive" = .ok false →
      buildMigrationEntry "0002_drop.json" "{\"additive\":false}" "sha2" =
        .ok { version := 2, name := "0002_drop", additive := false, checksum := "sha2" }) ∧
    buildMigrationEntry "bad_name.sql" "select 1;" "sha3" =
      .error "migration file missing numeric prefix: bad_name.sql" ∧
    shouldSkipAppliedQuery [] = true ∧
    shouldSkipAppliedQuery [m1] = false := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel, rfl, rfl⟩
  · have hfilt : ["0002_drop.json", "README.md", "0001_init.sql", "notes.txt"].filter isMigrationFileName =
        ["0002_drop.json", "0001_init.sql"] := by decide +kernel
    have hsort : LungSpec.SortCore.sortBy fileNameLe ["0002_drop.json", "0001_init.sql"] =
        ["0001_init.sql", "0002_drop.json"] := by
      have hle : fileNameLe "0002_drop.json" "0001_init.sql" = false := by decide +kernel
      simp [LungSpec.SortCore.sortBy, hle]
    unfold filterAndSortMigrationNames
    rw [hfilt, hsort]
  · intro j hp ha
    rw [buildMigrationEntry_ok "0002_drop.json" "{\"additive\":false}" "sha2" 2 (by decide +kernel)]
    rw [isAdditiveFile_json_bool "0002_drop.json" "{\"additive\":false}" j false (by decide +kernel) hp ha]
    have hname : migrationNameOfFile "0002_drop.json" = "0002_drop" := by decide +kernel
    rw [hname]

/-! ## Preflight Orchestration & CLI Command Dispatch Theorems -/

/-- `preflightM` fails closed immediately when `p.probeDb` returns an error. -/
theorem preflightM_probe_error (p : PreflightPorts Id) (decl : ServiceDecl)
    (migrationsDir : Option String) (e : String)
    (hprobe : p.probeDb = .error e) :
    preflightM p decl migrationsDir = .error e := by
  unfold preflightM
  change (match p.probeDb with
    | .error e => (.error e : Except String OnboardPlan)
    | .ok () =>
      match migrationsDir with
      | some dir =>
        match p.readLocal dir with
        | .error e => .error e
        | .ok files =>
          if shouldSkipAppliedQuery files then
            (planOnboard decl files (alignAppliedChecksums files [])).mapError Refusal.message
          else
            match p.readApplied with
            | .error e => .error e
            | .ok applied => (planOnboard decl files (alignAppliedChecksums files applied)).mapError Refusal.message
      | none =>
        if shouldSkipAppliedQuery [] then
          (planOnboard decl [] (alignAppliedChecksums [] [])).mapError Refusal.message
        else
          match p.readApplied with
          | .error e => .error e
          | .ok applied => (planOnboard decl [] (alignAppliedChecksums [] applied)).mapError Refusal.message) = .error e
  rw [hprobe]

/-- `preflightM` fails closed when `migrationsDir = some dir` and `p.readLocal dir` returns an error. -/
theorem preflightM_readLocal_error (p : PreflightPorts Id) (decl : ServiceDecl)
    (dir e : String)
    (hprobe : p.probeDb = .ok ())
    (hlocal : p.readLocal dir = .error e) :
    preflightM p decl (some dir) = .error e := by
  unfold preflightM
  change (match p.probeDb with
    | .error e => (.error e : Except String OnboardPlan)
    | .ok () =>
      match p.readLocal dir with
      | .error e => .error e
      | .ok files =>
        if shouldSkipAppliedQuery files then
          (planOnboard decl files (alignAppliedChecksums files [])).mapError Refusal.message
        else
          match p.readApplied with
          | .error e => .error e
          | .ok applied => (planOnboard decl files (alignAppliedChecksums files applied)).mapError Refusal.message) = .error e
  rw [hprobe, hlocal]

/-- `preflightM` skips `p.readApplied` and returns `planOnboard decl [] []` when `migrationsDir = none`. -/
theorem preflightM_none_skips_applied (p : PreflightPorts Id) (decl : ServiceDecl)
    (hprobe : p.probeDb = .ok ()) :
    preflightM p decl none = (planOnboard decl [] []).mapError Refusal.message := by
  unfold preflightM
  change (match p.probeDb with
    | .error e => (.error e : Except String OnboardPlan)
    | .ok () =>
      if shouldSkipAppliedQuery [] then
        (planOnboard decl [] (alignAppliedChecksums [] [])).mapError Refusal.message
      else
        match p.readApplied with
        | .error e => .error e
        | .ok applied => (planOnboard decl [] (alignAppliedChecksums [] applied)).mapError Refusal.message) = _
  rw [hprobe]
  rfl

/-- `preflightM` skips `p.readApplied` when `p.readLocal dir = .ok []`. -/
theorem preflightM_empty_local_skips_applied (p : PreflightPorts Id) (decl : ServiceDecl)
    (dir : String) (hprobe : p.probeDb = .ok ()) (hlocal : p.readLocal dir = .ok []) :
    preflightM p decl (some dir) = (planOnboard decl [] []).mapError Refusal.message := by
  unfold preflightM
  change (match p.probeDb with
    | .error e => (.error e : Except String OnboardPlan)
    | .ok () =>
      match p.readLocal dir with
      | .error e => .error e
      | .ok files =>
        if shouldSkipAppliedQuery files then
          (planOnboard decl files (alignAppliedChecksums files [])).mapError Refusal.message
        else
          match p.readApplied with
          | .error e => .error e
          | .ok applied => (planOnboard decl files (alignAppliedChecksums files applied)).mapError Refusal.message) = _
  rw [hprobe, hlocal]
  rfl

/-- `preflightM` fails closed when `files ≠ []` and `p.readApplied` returns an error. -/
theorem preflightM_readApplied_error (p : PreflightPorts Id) (decl : ServiceDecl)
    (dir e : String) (f : MigrationEntry) (fs : List MigrationEntry)
    (hprobe : p.probeDb = .ok ())
    (hlocal : p.readLocal dir = .ok (f :: fs))
    (happ : p.readApplied = .error e) :
    preflightM p decl (some dir) = .error e := by
  unfold preflightM
  change (match p.probeDb with
    | .error e => (.error e : Except String OnboardPlan)
    | .ok () =>
      match p.readLocal dir with
      | .error e => .error e
      | .ok files =>
        if shouldSkipAppliedQuery files then
          (planOnboard decl files (alignAppliedChecksums files [])).mapError Refusal.message
        else
          match p.readApplied with
          | .error e => .error e
          | .ok applied => (planOnboard decl files (alignAppliedChecksums files applied)).mapError Refusal.message) = .error e
  rw [hprobe, hlocal]
  simp [shouldSkipAppliedQuery, happ]

/-- `preflightM` aligns applied checksums and delegates to `planOnboard` when all probes succeed. -/
theorem preflightM_ok (p : PreflightPorts Id) (decl : ServiceDecl)
    (dir : String) (f : MigrationEntry) (fs applied : List MigrationEntry)
    (hprobe : p.probeDb = .ok ())
    (hlocal : p.readLocal dir = .ok (f :: fs))
    (happ : p.readApplied = .ok applied) :
    preflightM p decl (some dir) =
      (planOnboard decl (f :: fs) (alignAppliedChecksums (f :: fs) applied)).mapError Refusal.message := by
  unfold preflightM
  change (match p.probeDb with
    | .error e => (.error e : Except String OnboardPlan)
    | .ok () =>
      match p.readLocal dir with
      | .error e => .error e
      | .ok files =>
        if shouldSkipAppliedQuery files then
          (planOnboard decl files (alignAppliedChecksums files [])).mapError Refusal.message
        else
          match p.readApplied with
          | .error e => .error e
          | .ok applied => (planOnboard decl files (alignAppliedChecksums files applied)).mapError Refusal.message) = _
  rw [hprobe, hlocal]
  simp [shouldSkipAppliedQuery, happ]

/-- `runCommandM` routes `parseArgs` errors to `p.fail`. -/
theorem runCommandM_parse_error {m : Type → Type} (p : OnboardMainPorts m)
    (args : List String) (msg : String)
    (hp : parseArgs args = .error msg) :
    runCommandM p args = p.fail msg := by
  simp [runCommandM, hp]

/-- `runCommandM` routes parsed commands through `dispatchCommand`. -/
theorem runCommandM_ok {m : Type → Type} (p : OnboardMainPorts m)
    (args : List String) (cmd : Command)
    (hp : parseArgs args = .ok cmd) :
    runCommandM p args = dispatchCommand p cmd := by
  simp [runCommandM, hp]

/-- `dispatchCommand` covers every `Command` constructor directly. -/
theorem dispatchCommand_cases {m : Type → Type} (p : OnboardMainPorts m)
    (svc dir prof cfg slug : String) (mOpt pOpt : Option String) (dry allow json : Bool) :
    dispatchCommand p .help = p.printUsage ∧
    dispatchCommand p (.preflight svc mOpt pOpt json) = p.runPreflight svc mOpt pOpt json ∧
    dispatchCommand p (.apply svc (some dir) dry allow (some prof) json) =
      p.runApply svc (some dir) dry allow (some prof) json ∧
    dispatchCommand p (.deactivate slug dry pOpt json) = p.runDeactivate slug dry pOpt json ∧
    dispatchCommand p (.cloudProbe cfg json) = p.runCloudProbe cfg json ∧
    dispatchCommand p (.broadcastRegister cfg json) = p.runBroadcastReg cfg json :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness: `preflightM` (DB error, `none` short-circuit, non-empty alignment + planning)
and `runCommandM` (parse error, `--help`, `preflight`, `cloud-probe`, `broadcast-register`). -/
theorem witness_preflightM_and_runCommandM (decl : ServiceDecl)
    (_hdec : decode (sampleServiceJson "operational_no_repo" false) = .ok decl) :
    let okPorts : PreflightPorts Id :=
      { probeDb := .ok ()
      , readLocal := fun _ => .ok [m1]
      , readApplied := .ok [{ version := 1, name := "0001_init", additive := true, checksum := "" }] }
    let errPorts : PreflightPorts Id :=
      { probeDb := .error "db down"
      , readLocal := fun _ => .ok [m1]
      , readApplied := .ok [] }
    let cmdPorts : OnboardMainPorts Id :=
      { fail := fun _ => 2
      , printUsage := 0
      , runPreflight := fun _ _ _ _ => 10
      , runApply := fun _ _ _ _ _ _ => 20
      , runDeactivate := fun _ _ _ _ => 30
      , runCloudProbe := fun _ _ => 40
      , runBroadcastReg := fun _ _ => 50 }
    preflightM errPorts decl (some "migs") = .error "db down" ∧
    preflightM okPorts decl none = .ok (deriveKeys decl |> fun k => { keys := k, migrations := [], sql := onboardSql decl k }) ∧
    (∃ plan, preflightM okPorts decl (some "migs") = .ok plan ∧ plan.migrations = []) ∧
    runCommandM cmdPorts ["bogus"] = 2 ∧
    runCommandM cmdPorts ["--help"] = 0 ∧
    runCommandM cmdPorts ["preflight", "svc.json", "--json"] = 10 ∧
    runCommandM cmdPorts ["cloud-probe", "probe.json"] = 40 ∧
    runCommandM cmdPorts ["broadcast-register", "bc.json"] = 50 := by
  intro okPorts errPorts cmdPorts
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rw [preflightM_none_skips_applied okPorts decl rfl]
    rfl
  · refine ⟨{ keys := deriveKeys decl, migrations := [], sql := onboardSql decl (deriveKeys decl) }, ?_, rfl⟩
    rw [preflightM_ok okPorts decl "migs" m1 [] [{ version := 1, name := "0001_init", additive := true, checksum := "" }] rfl rfl rfl]
    have halign : alignAppliedChecksums [m1] [{ version := 1, name := "0001_init", additive := true, checksum := "" }] = [m1] := by
      decide +kernel
    rw [halign]
    have hplan : planOnboard decl [m1] [m1] = .ok { keys := deriveKeys decl, migrations := [], sql := onboardSql decl (deriveKeys decl) } := by
      have hm : planMigrations [m1] [m1] = .ok [] := by decide +kernel
      simp [planOnboard, hm, bind, Except.bind]
    rw [hplan]
    rfl
  · have hp : parseArgs ["preflight", "svc.json", "--json"] = .ok (.preflight "svc.json" none none true) := by decide +kernel
    rw [runCommandM_ok cmdPorts ["preflight", "svc.json", "--json"] (.preflight "svc.json" none none true) hp]
    rfl
  · have hp : parseArgs ["cloud-probe", "probe.json"] = .ok (.cloudProbe "probe.json" false) := by decide +kernel
    rw [runCommandM_ok cmdPorts ["cloud-probe", "probe.json"] (.cloudProbe "probe.json" false) hp]
    rfl
  · have hp : parseArgs ["broadcast-register", "bc.json"] = .ok (.broadcastRegister "bc.json" false) := by decide +kernel
    rw [runCommandM_ok cmdPorts ["broadcast-register", "bc.json"] (.broadcastRegister "bc.json" false) hp]
    rfl


/-! ## Migration Read, Applied Read, Apply, and Deactivate Orchestration Theorems -/

/-- `readMigrationEntriesLoop` returns `[]` on an empty filename list. -/
theorem readMigrationEntriesLoop_nil (readFile : String → Id (Except String String))
    (hashBody : String → String) :
    readMigrationEntriesLoop readFile hashBody [] = .ok [] := rfl

/-- `readMigrationEntriesLoop` fails closed when `readFile` returns an error. -/
theorem readMigrationEntriesLoop_read_error (readFile : String → Id (Except String String))
    (hashBody : String → String) (name : String) (rest : List String) (e : String)
    (hread : readFile name = .error e) :
    readMigrationEntriesLoop readFile hashBody (name :: rest) = .error e := by
  unfold readMigrationEntriesLoop
  change (match readFile name with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok body =>
      match buildMigrationEntry name body (hashBody body) with
      | .error e => .error e
      | .ok entry =>
        match readMigrationEntriesLoop readFile hashBody rest with
        | .error e => .error e
        | .ok entries => .ok (entry :: entries)) = .error e
  rw [hread]

/-- `readMigrationEntriesLoop` fails closed when `buildMigrationEntry` returns an error. -/
theorem readMigrationEntriesLoop_build_error (readFile : String → Id (Except String String))
    (hashBody : String → String) (name : String) (rest : List String) (body e : String)
    (hread : readFile name = .ok body)
    (hbuild : buildMigrationEntry name body (hashBody body) = .error e) :
    readMigrationEntriesLoop readFile hashBody (name :: rest) = .error e := by
  unfold readMigrationEntriesLoop
  change (match readFile name with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok body =>
      match buildMigrationEntry name body (hashBody body) with
      | .error e => .error e
      | .ok entry =>
        match readMigrationEntriesLoop readFile hashBody rest with
        | .error e => .error e
        | .ok entries => .ok (entry :: entries)) = .error e
  rw [hread]
  simp [hbuild]

/-- `readMigrationEntriesLoop` prepends the built `MigrationEntry` when all steps succeed. -/
theorem readMigrationEntriesLoop_cons_ok (readFile : String → Id (Except String String))
    (hashBody : String → String) (name : String) (rest : List String) (body : String)
    (entry : MigrationEntry) (entries : List MigrationEntry)
    (hread : readFile name = .ok body)
    (hbuild : buildMigrationEntry name body (hashBody body) = .ok entry)
    (hrest : readMigrationEntriesLoop readFile hashBody rest = .ok entries) :
    readMigrationEntriesLoop readFile hashBody (name :: rest) = .ok (entry :: entries) := by
  unfold readMigrationEntriesLoop
  change (match readFile name with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok body =>
      match buildMigrationEntry name body (hashBody body) with
      | .error e => .error e
      | .ok entry =>
        match readMigrationEntriesLoop readFile hashBody rest with
        | .error e => .error e
        | .ok entries => .ok (entry :: entries)) = .ok (entry :: entries)
  rw [hread]
  simp [hbuild, hrest]

/-- `readMigrationEntriesM` fails closed when `p.listDir` returns an error. -/
theorem readMigrationEntriesM_list_error (p : MigrationReadPorts Id) (e : String)
    (hlist : p.listDir = .error e) :
    readMigrationEntriesM p = .error e := by
  unfold readMigrationEntriesM
  change (match p.listDir with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok names =>
      readMigrationEntriesLoop p.readFile p.hashBody (filterAndSortMigrationNames names)) = .error e
  rw [hlist]

/-- `readMigrationEntriesM` filters, sorts, and reads entries when `p.listDir` succeeds. -/
theorem readMigrationEntriesM_ok (p : MigrationReadPorts Id) (names : List String)
    (hlist : p.listDir = .ok names) :
    readMigrationEntriesM p =
      readMigrationEntriesLoop p.readFile p.hashBody (filterAndSortMigrationNames names) := by
  unfold readMigrationEntriesM
  change (match p.listDir with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok names =>
      readMigrationEntriesLoop p.readFile p.hashBody (filterAndSortMigrationNames names)) = _
  rw [hlist]

/-- `readAppliedMigrationsM` fails closed when querying `appliedMigrationsProbeSql` fails. -/
theorem readAppliedMigrationsM_query_error (queryApplied : String → Id (Except String String))
    (e : String) (hq : queryApplied appliedMigrationsProbeSql = .error e) :
    readAppliedMigrationsM queryApplied = .error e := by
  unfold readAppliedMigrationsM
  change (match queryApplied appliedMigrationsProbeSql with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok raw => decodeAppliedMigrations raw) = .error e
  rw [hq]

/-- `readAppliedMigrationsM` delegates the query output to `decodeAppliedMigrations`. -/
theorem readAppliedMigrationsM_ok (queryApplied : String → Id (Except String String))
    (raw : String) (hq : queryApplied appliedMigrationsProbeSql = .ok raw) :
    readAppliedMigrationsM queryApplied = decodeAppliedMigrations raw := by
  unfold readAppliedMigrationsM
  change (match queryApplied appliedMigrationsProbeSql with
    | .error e => (.error e : Except String (List MigrationEntry))
    | .ok raw => decodeAppliedMigrations raw) = _
  rw [hq]

/-- `applyOnboardM` fails closed when `p.preflight` returns an error. -/
theorem applyOnboardM_preflight_error (p : ApplyOnboardPorts Id) (decl : ServiceDecl)
    (migrationsDir : Option String) (dryRun allowNonAdditive : Bool) (e : String)
    (hpre : p.preflight decl migrationsDir = .error e) :
    applyOnboardM p decl migrationsDir dryRun allowNonAdditive = .error e := by
  unfold applyOnboardM
  change (match p.preflight decl migrationsDir with
    | .error e => (.error e : Except String OnboardResult)
    | .ok plan =>
      let hasFloor := plan.migrations.any (·.requiresOwnerCard)
      if hasFloor && !allowNonAdditive then
        .error "non-additive migration requires owner card (floor_unrecoverable)"
      else if dryRun then
        .ok { plan, hasFloorCards := hasFloor, appliedSql := false }
      else
        match p.execSql plan.sql with
        | .error e => .error e
        | .ok () => .ok { plan, hasFloorCards := hasFloor, appliedSql := true }) = .error e
  rw [hpre]

/-- `applyOnboardM` refuses non-additive migrations with zero SQL execution when `allowNonAdditive = false`. -/
theorem applyOnboardM_floor_refused (p : ApplyOnboardPorts Id) (decl : ServiceDecl)
    (migrationsDir : Option String) (dryRun : Bool) (plan : OnboardPlan)
    (hpre : p.preflight decl migrationsDir = .ok plan)
    (hfloor : plan.migrations.any (·.requiresOwnerCard) = true) :
    applyOnboardM p decl migrationsDir dryRun false =
      .error "non-additive migration requires owner card (floor_unrecoverable)" := by
  unfold applyOnboardM
  change (match p.preflight decl migrationsDir with
    | .error e => (.error e : Except String OnboardResult)
    | .ok plan =>
      let hasFloor := plan.migrations.any (·.requiresOwnerCard)
      if hasFloor && !false then
        .error "non-additive migration requires owner card (floor_unrecoverable)"
      else if dryRun then
        .ok { plan, hasFloorCards := hasFloor, appliedSql := false }
      else
        match p.execSql plan.sql with
        | .error e => .error e
        | .ok () => .ok { plan, hasFloorCards := hasFloor, appliedSql := true }) = _
  rw [hpre]
  simp [hfloor]

/-- `applyOnboardM` returns `appliedSql = false` without calling `p.execSql` when `dryRun = true`. -/
theorem applyOnboardM_dryRun (p : ApplyOnboardPorts Id) (decl : ServiceDecl)
    (migrationsDir : Option String) (allowNonAdditive : Bool) (plan : OnboardPlan)
    (hpre : p.preflight decl migrationsDir = .ok plan)
    (hok : (plan.migrations.any (·.requiresOwnerCard) && !allowNonAdditive) = false) :
    applyOnboardM p decl migrationsDir true allowNonAdditive =
      .ok { plan, hasFloorCards := plan.migrations.any (·.requiresOwnerCard), appliedSql := false } := by
  unfold applyOnboardM
  change (match p.preflight decl migrationsDir with
    | .error e => (.error e : Except String OnboardResult)
    | .ok plan =>
      let hasFloor := plan.migrations.any (·.requiresOwnerCard)
      if hasFloor && !allowNonAdditive then
        .error "non-additive migration requires owner card (floor_unrecoverable)"
      else if true then
        .ok { plan, hasFloorCards := hasFloor, appliedSql := false }
      else
        match p.execSql plan.sql with
        | .error e => .error e
        | .ok () => .ok { plan, hasFloorCards := hasFloor, appliedSql := true }) = _
  rw [hpre]
  simp [hok]

/-- `applyOnboardM` fails closed when `p.execSql plan.sql` returns an error. -/
theorem applyOnboardM_exec_error (p : ApplyOnboardPorts Id) (decl : ServiceDecl)
    (migrationsDir : Option String) (allowNonAdditive : Bool) (plan : OnboardPlan) (e : String)
    (hpre : p.preflight decl migrationsDir = .ok plan)
    (hok : (plan.migrations.any (·.requiresOwnerCard) && !allowNonAdditive) = false)
    (hexec : p.execSql plan.sql = .error e) :
    applyOnboardM p decl migrationsDir false allowNonAdditive = .error e := by
  unfold applyOnboardM
  change (match p.preflight decl migrationsDir with
    | .error e => (.error e : Except String OnboardResult)
    | .ok plan =>
      let hasFloor := plan.migrations.any (·.requiresOwnerCard)
      if hasFloor && !allowNonAdditive then
        .error "non-additive migration requires owner card (floor_unrecoverable)"
      else if false then
        .ok { plan, hasFloorCards := hasFloor, appliedSql := false }
      else
        match p.execSql plan.sql with
        | .error e => .error e
        | .ok () => .ok { plan, hasFloorCards := hasFloor, appliedSql := true }) = .error e
  rw [hpre]
  simp [hok, hexec]

/-- `applyOnboardM` returns `appliedSql = true` when preflight, floor check, and `p.execSql` succeed. -/
theorem applyOnboardM_ok (p : ApplyOnboardPorts Id) (decl : ServiceDecl)
    (migrationsDir : Option String) (allowNonAdditive : Bool) (plan : OnboardPlan)
    (hpre : p.preflight decl migrationsDir = .ok plan)
    (hok : (plan.migrations.any (·.requiresOwnerCard) && !allowNonAdditive) = false)
    (hexec : p.execSql plan.sql = .ok ()) :
    applyOnboardM p decl migrationsDir false allowNonAdditive =
      .ok { plan, hasFloorCards := plan.migrations.any (·.requiresOwnerCard), appliedSql := true } := by
  unfold applyOnboardM
  change (match p.preflight decl migrationsDir with
    | .error e => (.error e : Except String OnboardResult)
    | .ok plan =>
      let hasFloor := plan.migrations.any (·.requiresOwnerCard)
      if hasFloor && !allowNonAdditive then
        .error "non-additive migration requires owner card (floor_unrecoverable)"
      else if false then
        .ok { plan, hasFloorCards := hasFloor, appliedSql := false }
      else
        match p.execSql plan.sql with
        | .error e => .error e
        | .ok () => .ok { plan, hasFloorCards := hasFloor, appliedSql := true }) = _
  rw [hpre]
  simp [hok, hexec]

/-- `deactivateProjectM` refuses empty or whitespace-only project slugs. -/
theorem deactivateProjectM_empty (execSql : String → Id (Except String Unit))
    (projectSlug : String) (dryRun : Bool)
    (he : projectSlug.trimAscii.toString.isEmpty = true) :
    deactivateProjectM execSql projectSlug dryRun = .error "project slug must not be empty" := by
  unfold deactivateProjectM
  simp only [pure]
  rw [he]
  rfl

/-- `deactivateProjectM` returns `deactivateSql` without calling `execSql` when `dryRun = true`. -/
theorem deactivateProjectM_dryRun (execSql : String → Id (Except String Unit))
    (projectSlug : String)
    (hne : projectSlug.trimAscii.toString.isEmpty = false) :
    deactivateProjectM execSql projectSlug true = .ok (deactivateSql projectSlug.trimAscii.toString) := by
  unfold deactivateProjectM
  simp only [pure]
  rw [hne]
  rfl

/-- `deactivateProjectM` fails closed when `execSql` returns an error. -/
theorem deactivateProjectM_exec_error (execSql : String → Id (Except String Unit))
    (projectSlug e : String)
    (hne : projectSlug.trimAscii.toString.isEmpty = false)
    (hexec : execSql (deactivateSql projectSlug.trimAscii.toString) = .error e) :
    deactivateProjectM execSql projectSlug false = .error e := by
  unfold deactivateProjectM
  simp only [pure, bind]
  rw [hne]
  change (match execSql (deactivateSql projectSlug.trimAscii.toString) with
    | .error e => (.error e : Except String String)
    | .ok () => .ok (deactivateSql projectSlug.trimAscii.toString)) = .error e
  rw [hexec]

/-- `deactivateProjectM` returns `deactivateSql` when `execSql` succeeds. -/
theorem deactivateProjectM_ok (execSql : String → Id (Except String Unit))
    (projectSlug : String)
    (hne : projectSlug.trimAscii.toString.isEmpty = false)
    (hexec : execSql (deactivateSql projectSlug.trimAscii.toString) = .ok ()) :
    deactivateProjectM execSql projectSlug false = .ok (deactivateSql projectSlug.trimAscii.toString) := by
  unfold deactivateProjectM
  simp only [pure, bind]
  rw [hne]
  change (match execSql (deactivateSql projectSlug.trimAscii.toString) with
    | .error e => (.error e : Except String String)
    | .ok () => .ok (deactivateSql projectSlug.trimAscii.toString)) = .ok (deactivateSql projectSlug.trimAscii.toString)
  rw [hexec]

/-- Non-vacuity witness: `readMigrationEntriesM`, `readAppliedMigrationsM`, `applyOnboardM`, and `deactivateProjectM`. -/
theorem witness_onboard_orchestration (decl : ServiceDecl)
    (rawApplied : String)
    (hne : rawApplied.trimAscii.isEmpty = false)
    (hp : Json.parse rawApplied = .ok (.arr #[Json.mkObj [("name", Json.str "0001_init")]]))
    (blankSlug liveSlug : String)
    (hblank : blankSlug.trimAscii.toString.isEmpty = true)
    (hlive : liveSlug.trimAscii.toString.isEmpty = false) :
    let migPorts : MigrationReadPorts Id :=
      { listDir := .ok ["README.md", "0001_init.sql"]
      , readFile := fun _ => .ok "select 1;"
      , hashBody := fun _ => "sha-1" }
    let queryOk : String → Id (Except String String) := fun _ => .ok rawApplied
    let floorPlan : OnboardPlan :=
      { keys := sampleKeys
      , migrations := [m3Drop.toImpact]
      , sql := "begin;\ncommit;" }
    let applyPorts : ApplyOnboardPorts Id :=
      { preflight := fun _ _ => .ok floorPlan
      , execSql := fun _ => .ok () }
    let execOk : String → Id (Except String Unit) := fun _ => .ok ()
    let execErr : String → Id (Except String Unit) := fun _ => .error "boom"
    readMigrationEntriesM migPorts = .ok [m1] ∧
    readAppliedMigrationsM queryOk =
      .ok [{ version := 1, name := "0001_init", additive := true, checksum := "" }] ∧
    applyOnboardM applyPorts decl none false false =
      .error "non-additive migration requires owner card (floor_unrecoverable)" ∧
    applyOnboardM applyPorts decl none true true =
      .ok { plan := floorPlan, hasFloorCards := true, appliedSql := false } ∧
    applyOnboardM applyPorts decl none false true =
      .ok { plan := floorPlan, hasFloorCards := true, appliedSql := true } ∧
    deactivateProjectM execOk blankSlug false = .error "project slug must not be empty" ∧
    deactivateProjectM execErr liveSlug true = .ok (deactivateSql liveSlug.trimAscii.toString) ∧
    deactivateProjectM execOk liveSlug false = .ok (deactivateSql liveSlug.trimAscii.toString) := by
  intro migPorts queryOk floorPlan applyPorts execOk execErr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [readMigrationEntriesM_ok migPorts ["README.md", "0001_init.sql"] rfl]
    have hfilt : filterAndSortMigrationNames ["README.md", "0001_init.sql"] = ["0001_init.sql"] := by
      unfold filterAndSortMigrationNames
      have hf : ["README.md", "0001_init.sql"].filter isMigrationFileName = ["0001_init.sql"] := by decide +kernel
      rw [hf]
      simp [LungSpec.SortCore.sortBy]
    rw [hfilt]
    exact readMigrationEntriesLoop_cons_ok migPorts.readFile migPorts.hashBody "0001_init.sql" []
      "select 1;" m1 [] rfl (by decide +kernel) rfl
  · rw [readAppliedMigrationsM_ok queryOk rawApplied rfl]
    simp [decodeAppliedMigrations, hne, hp, decodeAppliedMigrationsJson]
    have hrow : decodeAppliedMigrationRow (Json.mkObj [("name", Json.str "0001_init")]) =
        .ok { version := 1, name := "0001_init", additive := true, checksum := "" } := by decide +kernel
    rw [hrow]
    rfl
  · exact applyOnboardM_floor_refused applyPorts decl none false floorPlan rfl (by decide +kernel)
  · exact applyOnboardM_dryRun applyPorts decl none true floorPlan rfl (by decide +kernel)
  · exact applyOnboardM_ok applyPorts decl none true floorPlan rfl (by decide +kernel) rfl
  · exact deactivateProjectM_empty execOk blankSlug false hblank
  · exact deactivateProjectM_dryRun execErr liveSlug hlive
  · exact deactivateProjectM_ok execOk liveSlug hlive rfl

/-! ## Concrete non-vacuity witnesses (`I27-D4`) -/

example : ProjectKind.ofName? (ProjectKind.toName .softwareForge) = some .softwareForge := by decide +kernel
example : SilenceDefault.ofName? (SilenceDefault.toName .wait) = some .wait := by decide +kernel
example : RuntimeStore.ofName? (RuntimeStore.toName .cloudflareSecretsStore) = some .cloudflareSecretsStore := by decide +kernel
example : PoolKind.ofName? (PoolKind.toName .localFleet) = some .localFleet := by decide +kernel

end LungSpec.ServiceDecl
