import LeanJson.Compat

/-! # LungSpec.LandAuthPort: two-phase <=600s single-repo landing token isolation (I-15 S3, **unwired**)

Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).
Companion to `docs/studies/cloud-parity/inventory.md` (§2 item 5) and `slices.md` (§1 S3, §2).

Specifies the two-phase landing authentication contract for cloud workers:
* **Two-phase separation (`Phase.worker` vs `Phase.lander`)**:
  The worker phase has **no push token** (`worker_has_no_push_token`). Only the separate lander
  phase may request a short-lived landing token from the credential broker.
* **No inline PEM / root secret (`refuses_inline_pem`)**:
  `AppConfig.pemSecretRef` must be a secret-store reference, never an inline PEM private key or
  token literal. Inline secrets are refused fail-closed.
* **Bounded lifetime (`ttl_bounded_600`)**:
  Every minted landing token has `0 < ttlSeconds ≤ 600` (≤10 minutes, single landing).
* **Single-repo narrowest scope (`single_repo_scoped`, `narrow_permissions_required`)**:
  Scoped to one repository (`repo`) with `Contents: RW` and `Metadata: RO` only (`extraScopes = []`).
* **Fail-closed on broker unavailability (`broker_unreachable_noAccess`)**:
  Unreachable or refusing broker maps to `"noAccess"`, never a fallback to a shared key.

Generic: no machine, network address, project, forge, or person is named. -/

namespace LungSpec.LandAuthPort

open LeanJson.Compat

/-- Maximum lifetime (in seconds) of a single-landing installation token (10 minutes). -/
def maxLandingTokenTtlSeconds : Nat := 600

/-- Execution phase in the two-phase cloud worker/lander split. -/
inductive Phase where
  | worker
  | lander
  deriving DecidableEq, Repr

/-- Typed refusals for landing authentication (fail closed). -/
inductive LandAuthRefusal where
  | workerPhaseForbidden
  | inlinePemForbidden
  | emptyField (field : String)
  | zeroTtl
  | ttlExceedsLimit (requested maxAllowed : Nat)
  | invalidPermissions
  | multiRepoForbidden
  | brokerUnavailable (detail : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Check whether a string looks like an inline PEM private key or token literal. -/
def looksLikeInlineSecret (s : String) : Bool :=
  s.startsWith "-----BEGIN " ||
  s.startsWith "ghp_" ||
  s.startsWith "ghs_" ||
  s.startsWith "github_pat_" ||
  s.startsWith "sk-" ||
  s.startsWith "cfk_" ||
  s.startsWith "glpat-"

/-- App credential reference configuration (holds secret-store references only, never PEM bytes). -/
structure AppConfig where
  appId          : String
  installationId : String
  pemSecretRef   : String
  botIdentity    : String
  brokerEndpoint : String
  deriving DecidableEq, Repr

/-- Request to mint a short-lived, single-repo landing token. -/
structure LandTokenRequest where
  phase       : Phase
  project     : String
  runId       : String
  repo        : String
  ttlSeconds  : Nat
  contentsRW  : Bool
  metadataRO  : Bool
  extraScopes : List String := []
  deriving DecidableEq, Repr

/-- Minted short-lived landing token metadata (held only by the lander phase). -/
structure LandToken where
  repo        : String
  ttlSeconds  : Nat
  contentsRW  : Bool
  metadataRO  : Bool
  botIdentity : String
  runId       : String
  deriving DecidableEq, Repr

/-- Outcome of contacting the credential broker for a landing token. -/
inductive LandAuthOutcome where
  | granted (token : LandToken)
  | blockedNoAccess (detail : String)
  deriving DecidableEq, Repr

/-- Abstract port contract for two-phase landing authentication. -/
structure LandAuthPort (m : Type → Type) where
  mintLandingToken : AppConfig → LandTokenRequest → m (Except LandAuthRefusal LandToken)

/-- Validate `AppConfig`, refusing inline PEMs/tokens and empty fields. -/
def validateConfig (cfg : AppConfig) : Except LandAuthRefusal AppConfig :=
  if looksLikeInlineSecret cfg.pemSecretRef then
    .error .inlinePemForbidden
  else if cfg.appId.isEmpty then
    .error (.emptyField "appId")
  else if cfg.installationId.isEmpty then
    .error (.emptyField "installationId")
  else if cfg.pemSecretRef.isEmpty then
    .error (.emptyField "pemSecretRef")
  else if cfg.botIdentity.isEmpty then
    .error (.emptyField "botIdentity")
  else if cfg.brokerEndpoint.isEmpty then
    .error (.emptyField "brokerEndpoint")
  else
    .ok cfg

/-- Validate and construct a single-repo, ≤600s landing token in the `.lander` phase only. -/
def mintRequest (cfg : AppConfig) (req : LandTokenRequest) : Except LandAuthRefusal LandToken := do
  let validCfg ← validateConfig cfg
  match req.phase with
  | .worker => .error .workerPhaseForbidden
  | .lander =>
    if req.project.isEmpty then
      .error (.emptyField "project")
    else if req.runId.isEmpty then
      .error (.emptyField "runId")
    else if req.repo.isEmpty then
      .error (.emptyField "repo")
    else if req.repo.toList.any (fun c => c == ',' || c == ' ') then
      .error .multiRepoForbidden
    else if req.ttlSeconds == 0 then
      .error .zeroTtl
    else if maxLandingTokenTtlSeconds < req.ttlSeconds then
      .error (.ttlExceedsLimit req.ttlSeconds maxLandingTokenTtlSeconds)
    else if !req.contentsRW || !req.metadataRO || !req.extraScopes.isEmpty then
      .error .invalidPermissions
    else
      .ok { repo        := req.repo
            ttlSeconds  := req.ttlSeconds
            contentsRW  := true
            metadataRO  := true
            botIdentity := validCfg.botIdentity
            runId       := req.runId }

/-- Map a `LandAuthOutcome` to an infrastructure block kind (`"noAccess"` on refusal/unreachable). -/
def brokerBlockKind : LandAuthOutcome → Option String
  | .granted _ => none
  | .blockedNoAccess _ => some "noAccess"

/-- Encode a `LandTokenRequest` as JSON for the credential broker HTTP port. -/
def LandTokenRequest.toJson (cfg : AppConfig) (req : LandTokenRequest) : Json :=
  Json.mkObj
    [ ("app_id", Json.str cfg.appId)
    , ("installation_id", Json.str cfg.installationId)
    , ("project", Json.str req.project)
    , ("run_id", Json.str req.runId)
    , ("repository", Json.str req.repo)
    , ("ttl_seconds", (req.ttlSeconds : Json))
    , ("permissions", Json.mkObj
        [ ("contents", Json.str (if req.contentsRW then "write" else "none"))
        , ("metadata", Json.str (if req.metadataRO then "read" else "none")) ]) ]

/-! ## Theorems -/

/-- **Two-phase isolation (`worker_has_no_push_token`)**: the `.worker` phase can never mint a
landing token; with a valid `AppConfig` it is always refused with `.workerPhaseForbidden`. -/
theorem worker_has_no_push_token (cfg : AppConfig) (req : LandTokenRequest)
    (hphase : req.phase = .worker) :
    ∃ e, mintRequest cfg req = .error e := by
  unfold mintRequest
  cases hv : validateConfig cfg with
  | error e => exact ⟨e, by simp [bind, Except.bind]⟩
  | ok c => exact ⟨.workerPhaseForbidden, by simp [hphase, bind, Except.bind]⟩

/-- When `validateConfig cfg = .ok cfg`, `.worker` phase is refused specifically with `.workerPhaseForbidden`. -/
theorem worker_refused_explicitly (cfg : AppConfig) (req : LandTokenRequest)
    (hcfg : validateConfig cfg = .ok cfg) (hphase : req.phase = .worker) :
    mintRequest cfg req = .error .workerPhaseForbidden := by
  simp [mintRequest, hcfg, hphase, bind, Except.bind]

/-- **No inline PEM (`refuses_inline_pem`)**: any `AppConfig` whose `pemSecretRef` looks like an
inline PEM or token literal is refused with `.inlinePemForbidden` by both `validateConfig` and `mintRequest`. -/
theorem refuses_inline_pem (cfg : AppConfig) (req : LandTokenRequest)
    (hpem : looksLikeInlineSecret cfg.pemSecretRef = true) :
    validateConfig cfg = .error .inlinePemForbidden ∧
    mintRequest cfg req = .error .inlinePemForbidden := by
  have hv : validateConfig cfg = .error .inlinePemForbidden := by
    simp [validateConfig, hpem]
  exact ⟨hv, by simp [mintRequest, hv, bind, Except.bind]⟩

private theorem mintRequest_ok_inv {cfg : AppConfig} {req : LandTokenRequest} {tok : LandToken}
    (h : mintRequest cfg req = .ok tok) :
    req.phase = .lander ∧
    !req.repo.isEmpty = true ∧
    0 < req.ttlSeconds ∧
    req.ttlSeconds ≤ maxLandingTokenTtlSeconds ∧
    req.contentsRW = true ∧
    req.metadataRO = true ∧
    req.extraScopes = [] ∧
    tok = { repo        := req.repo
            ttlSeconds  := req.ttlSeconds
            contentsRW  := true
            metadataRO  := true
            botIdentity := cfg.botIdentity
            runId       := req.runId } := by
  unfold mintRequest at h
  cases hv : validateConfig cfg with
  | error e => simp [hv, bind, Except.bind] at h
  | ok vc =>
    have hvc : vc = cfg := by
      unfold validateConfig at hv
      repeat (split at hv <;> try cases hv)
      rfl
    subst hvc
    simp only [hv, bind, Except.bind] at h
    cases hp : req.phase with
    | worker => simp [hp] at h
    | lander =>
      rw [hp] at h
      dsimp only at h
      repeat (split at h <;> try cases h)
      rename_i hproj hrun hrepo hmulti hzero httl hperm
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq,
        List.isEmpty_iff] at hzero httl hperm
      have hpos : 0 < req.ttlSeconds := Nat.pos_of_ne_zero hzero
      have hle : req.ttlSeconds ≤ maxLandingTokenTtlSeconds := Nat.le_of_not_lt httl
      exact ⟨rfl, by simp [hrepo], hpos, hle, hperm.1.1, hperm.1.2, hperm.2, rfl⟩

/-- **Bounded lifetime (`ttl_bounded_600`)**: every minted token has `0 < ttlSeconds ≤ 600`. -/
theorem ttl_bounded_600 (cfg : AppConfig) (req : LandTokenRequest) (tok : LandToken)
    (h : mintRequest cfg req = .ok tok) :
    0 < tok.ttlSeconds ∧ tok.ttlSeconds ≤ 600 := by
  obtain ⟨_, _, hpos, hle, _, _, _, rfl⟩ := mintRequest_ok_inv h
  exact ⟨hpos, hle⟩

/-- **Single-repo & narrowest scope (`single_repo_scoped`)**: every minted token is bound to
`req.repo` (non-empty) with `contentsRW = true` and `metadataRO = true`. -/
theorem single_repo_scoped (cfg : AppConfig) (req : LandTokenRequest) (tok : LandToken)
    (h : mintRequest cfg req = .ok tok) :
    tok.repo = req.repo ∧ !tok.repo.isEmpty = true ∧ tok.contentsRW = true ∧ tok.metadataRO = true := by
  obtain ⟨_, hne, _, _, _, _, _, rfl⟩ := mintRequest_ok_inv h
  exact ⟨rfl, hne, rfl, rfl⟩

/-- **Narrow permissions required**: omitting `contentsRW`, `metadataRO`, or adding `extraScopes`
never mints a token. -/
theorem narrow_permissions_required (cfg : AppConfig) (req : LandTokenRequest)
    (hbad : req.contentsRW = false ∨ req.metadataRO = false ∨ !req.extraScopes.isEmpty = true) :
    ∀ tok, mintRequest cfg req ≠ .ok tok := by
  intro tok hok
  obtain ⟨_, _, _, _, hcw, hmr, hes, _⟩ := mintRequest_ok_inv hok
  rcases hbad with h | h | h
  · rw [h] at hcw; cases hcw
  · rw [h] at hmr; cases hmr
  · rw [hes] at h; simp at h

/-- **Fail closed on broker unavailability**: `blockedNoAccess` maps to `"noAccess"`. -/
theorem broker_unreachable_noAccess (detail : String) :
    brokerBlockKind (.blockedNoAccess detail) = some "noAccess" := rfl

/-! ## Non-vacuity witnesses -/

private def sampleConfig : AppConfig :=
  { appId := "app-12345"
  , installationId := "inst-67890"
  , pemSecretRef := "secrets-store:forge-app-pem"
  , botIdentity := "forge-lander[bot]"
  , brokerEndpoint := "broker-endpoint" }

private def sampleLanderReq : LandTokenRequest :=
  { phase := .lander
  , project := "proj-a"
  , runId := "run-42"
  , repo := "org/repo-a"
  , ttlSeconds := 600
  , contentsRW := true
  , metadataRO := true
  , extraScopes := [] }

private def sampleWorkerReq : LandTokenRequest :=
  { sampleLanderReq with phase := .worker }

-- Witness: valid .lander request mints a 600s single-repo token.
example :
    mintRequest sampleConfig sampleLanderReq =
      .ok { repo := "org/repo-a"
            ttlSeconds := 600
            contentsRW := true
            metadataRO := true
            botIdentity := "forge-lander[bot]"
            runId := "run-42" } := by decide +kernel

-- Witness: .worker phase is refused with .workerPhaseForbidden.
example :
    mintRequest sampleConfig sampleWorkerReq = .error .workerPhaseForbidden := by decide +kernel

-- Witness: inline PEM in pemSecretRef is refused with .inlinePemForbidden.
example :
    mintRequest { sampleConfig with pemSecretRef := "-----BEGIN RSA PRIVATE KEY-----
..." } sampleLanderReq =
      .error .inlinePemForbidden := by decide +kernel

-- Witness: TTL > 600s is refused.
example :
    mintRequest sampleConfig { sampleLanderReq with ttlSeconds := 601 } =
      .error (.ttlExceedsLimit 601 600) := by decide +kernel

-- Witness: extraScopes is refused.
example :
    mintRequest sampleConfig { sampleLanderReq with extraScopes := ["admin:write"] } =
      .error .invalidPermissions := by decide +kernel

-- Witness: multi-repo string is refused.
example :
    mintRequest sampleConfig { sampleLanderReq with repo := "org/a,org/b" } =
      .error .multiRepoForbidden := by decide +kernel

-- Witness: broker unavailability maps to "noAccess".
example :
    brokerBlockKind (.blockedNoAccess "timeout") = some "noAccess" := rfl

end LungSpec.LandAuthPort
