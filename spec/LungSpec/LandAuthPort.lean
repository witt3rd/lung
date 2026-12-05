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

/-- Minted short-lived landing token together with its validated `LandToken` metadata. -/
structure IssuedToken where
  token     : String
  metadata  : LandToken
  expiresAt : String := ""
  deriving DecidableEq

instance : Repr IssuedToken where
  reprPrec t _ :=
    s!"IssuedToken(repo={t.metadata.repo}, ttl={t.metadata.ttlSeconds}, expiresAt={t.expiresAt}, token=<redacted>)"

/-- Map a `LandAuthOutcome` to an infrastructure block kind (`"noAccess"` on refusal/unreachable). -/
def brokerBlockKind : LandAuthOutcome → Option String
  | .granted _ => none
  | .blockedNoAccess _ => some "noAccess"

/-- Trim leading/trailing whitespace and trailing `/` characters from an endpoint URL. -/
def trimSlash (s : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip s.trimAscii.toString.toList.reverse).reverse

/-- Broker endpoint URL for `POST /v1/github/mint`. -/
def mintUrl (cfg : AppConfig) : String :=
  s!"{trimSlash cfg.brokerEndpoint}/v1/github/mint"

/-- Authorization header for the credential broker bearer token. -/
def bearerHeaders (bearer : String) : String :=
  s!"Authorization: Bearer {bearer.trimAscii.toString}"

/-- Human-readable refusal description (never embeds any secret value). -/
def refusalMessage : LandAuthRefusal → String
  | .workerPhaseForbidden => "worker phase is forbidden from minting landing tokens"
  | .inlinePemForbidden => "inline PEM or token literal is forbidden in pemSecretRef"
  | .emptyField f => s!"empty required field: {f}"
  | .zeroTtl => "ttlSeconds must be positive"
  | .ttlExceedsLimit req maxAllowed => s!"ttlSeconds {req} exceeds limit {maxAllowed}"
  | .invalidPermissions => "landing token requires contentsRW=true, metadataRO=true, extraScopes=[]"
  | .multiRepoForbidden => "landing token must be scoped to a single repository"
  | .brokerUnavailable detail => s!"credential broker unavailable: {detail}"

/-- Map a mint result to `LandAuthOutcome`. -/
def toOutcome : Except LandAuthRefusal IssuedToken → LandAuthOutcome
  | .ok issued => .granted issued.metadata
  | .error r => .blockedNoAccess (refusalMessage r)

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

/-- Pre-flight validated broker HTTP call plan (contains no raw PEMs; bearer checked non-empty). -/
structure MintCallPlan where
  expected : LandToken
  url      : String
  headers  : String
  body     : String
  deriving DecidableEq, Repr

/-- Pure pre-flight validation and request construction for `POST /v1/github/mint`.
Refuses `.worker` phase, inline secrets, invalid TTL/scopes, and empty bearer tokens
before any HTTP transport call is made. -/
def prepareMintCall (bearer : String) (cfg : AppConfig) (req : LandTokenRequest) :
    Except LandAuthRefusal MintCallPlan := do
  let expected ← mintRequest cfg req
  if bearer.trimAscii.toString.isEmpty then
    .error (.brokerUnavailable "empty broker bearer token")
  else
    .ok { expected := expected
          url      := mintUrl cfg
          headers  := bearerHeaders bearer
          body     := (LandTokenRequest.toJson cfg req).compress }

/-- Decode a broker `POST /v1/github/mint` JSON response, failing closed on any invalid or
out-of-bounds payload. -/
def decodeMintResponse (expected : LandToken) (raw : String) :
    Except LandAuthRefusal IssuedToken := do
  let j ← match Json.parse raw with
    | .ok j => .ok j
    | .error e => .error (.brokerUnavailable s!"invalid JSON response: {e}")
  let okFlag := (j.getObjValAs? Bool "ok").toOption.getD false
  if !okFlag then
    .error (.brokerUnavailable "broker mint response ok != true")
  else
    let tok ← match j.getObjValAs? String "token" with
      | .ok t => if t.isEmpty then .error (.brokerUnavailable "empty token in broker response") else .ok t
      | .error e => .error (.brokerUnavailable s!"missing token in broker response: {e}")
    let ttl := (j.getObjValAs? Nat "ttl_seconds").toOption.getD expected.ttlSeconds
    if ttl == 0 || maxLandingTokenTtlSeconds < ttl then
      .error (.brokerUnavailable s!"broker returned out-of-bounds ttl_seconds: {ttl}")
    else
      let exp := (j.getObjValAs? String "expires_at").toOption.getD ""
      .ok { token := tok
            metadata := { expected with ttlSeconds := ttl }
            expiresAt := exp }


/-- Trim leading and trailing whitespace (kernel-reducible). -/
private def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Monadic HTTP transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> m String`). -/
abbrev TransportM (m : Type → Type) := String → String → String → String → String → UInt32 → m String

/-- Catch exceptions from a monadic transport `tr`, mapping any thrown error to
`Except.error (toString e)`. -/
def transportCatchM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m)
    (method url headers ctype body : String) (timeoutMs : UInt32) : m (Except String String) :=
  tryCatch (do pure (.ok (← tr method url headers ctype body timeoutMs)))
    (fun e => pure (.error (toString e)))

/-- Monadic landing-token mint orchestration over a non-throwing transport `tr : m (Except String String)`:
runs `prepareMintCall bearer cfg req` pre-flight, posts `plan.body` to `plan.url` on `.ok`,
maps transport errors to `.brokerUnavailable`, and decodes the response via `decodeMintResponse`. -/
def mintM {m : Type → Type} [Monad m]
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearer : String) (cfg : AppConfig) (req : LandTokenRequest)
    (timeoutMs : UInt32 := 15000) : m (Except LandAuthRefusal IssuedToken) := do
  match prepareMintCall bearer cfg req with
  | .error r => pure (.error r)
  | .ok plan =>
    match ← tr "POST" plan.url plan.headers "application/json" plan.body timeoutMs with
    | .error err => pure (.error (.brokerUnavailable err))
    | .ok resp => pure (decodeMintResponse plan.expected resp)

/-- Monadic landing-token mint orchestration over a throwing transport `tr : TransportM m`,
catching transport exceptions via `transportCatchM`. -/
def mintWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (bearer : String) (cfg : AppConfig) (req : LandTokenRequest)
    (timeoutMs : UInt32 := 15000) : m (Except LandAuthRefusal IssuedToken) :=
  mintM (transportCatchM tr) bearer cfg req timeoutMs

/-- Construct a `LandAuthPort m` over a non-throwing transport `tr` using `bearer`. -/
def portM {m : Type → Type} [Monad m]
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearer : String) (timeoutMs : UInt32 := 15000) : LandAuthPort m where
  mintLandingToken cfg req := do
    match ← mintM tr bearer cfg req timeoutMs with
    | .ok issued => pure (.ok issued.metadata)
    | .error r => pure (.error r)

/-- Construct a `LandAuthPort m` over a throwing transport `tr : TransportM m` using `bearer`. -/
def portWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (bearer : String) (timeoutMs : UInt32 := 15000) : LandAuthPort m :=
  portM (transportCatchM tr) bearer timeoutMs

/-- Validate `bearerEnv` as a non-empty environment variable name (fail closed). -/
def validateBearerEnvName (bearerEnv : String) : Except LandAuthRefusal String :=
  if (trimWs bearerEnv).isEmpty then
    .error (.emptyField "bearerEnv")
  else
    .ok bearerEnv

/-- Validate the value read from `getEnv bearerEnv` (fail closed on unset or blank). -/
def validateBearerEnvValue (bearerEnv : String) (val : Option String) : Except LandAuthRefusal String :=
  match val with
  | none => .error (.brokerUnavailable s!"unset bearer env var: {bearerEnv}")
  | some tok =>
    if (trimWs tok).isEmpty then
      .error (.brokerUnavailable s!"empty bearer env var: {bearerEnv}")
    else
      .ok tok

/-- Resolve the broker bearer token from `bearerEnv` via `getEnv` and construct a `LandAuthPort m`,
failing closed without calling `getEnv` if `bearerEnv` is blank, and failing closed to
`.brokerUnavailable` if the environment variable is unset or blank. -/
def portFromEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearerEnv : String) (timeoutMs : UInt32 := 15000) :
    m (Except LandAuthRefusal (LandAuthPort m)) := do
  match validateBearerEnvName bearerEnv with
  | .error r => pure (.error r)
  | .ok envName =>
    match validateBearerEnvValue envName (← getEnv envName) with
    | .error r => pure (.error r)
    | .ok tok => pure (.ok (portM tr tok timeoutMs))

/-- Resolve the broker bearer token from `bearerEnv` via `getEnv` over a throwing transport
`tr : TransportM m`, catching transport exceptions via `transportCatchM`. -/
def portFromEnvWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String))
    (tr : TransportM m)
    (bearerEnv : String) (timeoutMs : UInt32 := 15000) :
    m (Except LandAuthRefusal (LandAuthPort m)) :=
  portFromEnvM getEnv (transportCatchM tr) bearerEnv timeoutMs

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

/-- **Pre-flight bearer fail-closed**: an empty or whitespace-only bearer token is always
refused by `prepareMintCall` (either by `mintRequest` or with `.brokerUnavailable`). -/
theorem prepareMintCall_empty_bearer (bearer : String) (cfg : AppConfig) (req : LandTokenRequest)
    (hb : bearer.trimAscii.isEmpty = true) :
    ∃ e, prepareMintCall bearer cfg req = .error e := by
  unfold prepareMintCall
  cases hm : mintRequest cfg req with
  | error e => exact ⟨e, by simp [bind, Except.bind]⟩
  | ok tok => exact ⟨.brokerUnavailable "empty broker bearer token", by simp [hb, bind, Except.bind]⟩

/-- **Pre-flight URL & expected-token invariant**: when `prepareMintCall` succeeds, the
resulting `MintCallPlan` uses `mintUrl cfg`, `bearerHeaders bearer`, and a valid `expected`
token with `0 < expected.ttlSeconds ≤ 600`. -/
theorem prepareMintCall_ok_inv (bearer : String) (cfg : AppConfig) (req : LandTokenRequest)
    (plan : MintCallPlan) (h : prepareMintCall bearer cfg req = .ok plan) :
    plan.url = mintUrl cfg ∧
    plan.headers = bearerHeaders bearer ∧
    plan.body = (LandTokenRequest.toJson cfg req).compress ∧
    0 < plan.expected.ttlSeconds ∧
    plan.expected.ttlSeconds ≤ maxLandingTokenTtlSeconds := by
  unfold prepareMintCall at h
  cases hm : mintRequest cfg req with
  | error e => simp [hm, bind, Except.bind] at h
  | ok tok =>
    simp only [hm, bind, Except.bind] at h
    split at h
    · cases h
    · cases h
      obtain ⟨hpos, hle⟩ := ttl_bounded_600 cfg req tok hm
      exact ⟨rfl, rfl, rfl, hpos, hle⟩

/-- **Decode fail-closed & TTL invariant**: every `IssuedToken` returned by `decodeMintResponse`
has a non-empty token string, `0 < metadata.ttlSeconds ≤ 600`, and preserves `expected.repo`. -/
theorem decodeMintResponse_ok_inv (expected : LandToken) (raw : String) (issued : IssuedToken)
    (h : decodeMintResponse expected raw = .ok issued) :
    !issued.token.isEmpty = true ∧
    0 < issued.metadata.ttlSeconds ∧
    issued.metadata.ttlSeconds ≤ maxLandingTokenTtlSeconds ∧
    issued.metadata.repo = expected.repo := by
  unfold decodeMintResponse at h
  cases hp : Json.parse raw with
  | error e => simp [hp, bind, Except.bind] at h
  | ok j =>
    simp only [hp, bind, Except.bind] at h
    cases hok : !(j.getObjValAs? Bool "ok").toOption.getD false with
    | true => simp [hok] at h
    | false =>
      simp only [hok] at h
      cases htok : j.getObjValAs? String "token" with
      | error e => simp [htok] at h
      | ok t =>
        simp only [htok] at h
        cases hte : t.isEmpty with
        | true => simp [hte] at h
        | false =>
          simp only [hte] at h
          cases httl : ((j.getObjValAs? Nat "ttl_seconds").toOption.getD expected.ttlSeconds == 0 ||
              decide (maxLandingTokenTtlSeconds <
                (j.getObjValAs? Nat "ttl_seconds").toOption.getD expected.ttlSeconds)) with
          | true => simp [httl] at h
          | false =>
            simp only [httl] at h
            cases h
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at httl
            have hnz : (j.getObjValAs? Nat "ttl_seconds").toOption.getD expected.ttlSeconds ≠ 0 := by
              intro hz; simp [hz] at httl
            have hpos : 0 < ((j.getObjValAs? Nat "ttl_seconds").toOption.getD expected.ttlSeconds) :=
              Nat.pos_of_ne_zero hnz
            have hle : (j.getObjValAs? Nat "ttl_seconds").toOption.getD expected.ttlSeconds ≤
                maxLandingTokenTtlSeconds := Nat.le_of_not_lt httl.2
            exact ⟨by simp [hte], hpos, hle, rfl⟩

/-- **`toOutcome` error maps to `"noAccess"`**: any refusal turned into an outcome via
`toOutcome` carries `refusalMessage r` and maps to `brokerBlockKind = some "noAccess"`. -/
theorem toOutcome_error_noAccess (r : LandAuthRefusal) :
    toOutcome (.error r) = .blockedNoAccess (refusalMessage r) ∧
    brokerBlockKind (toOutcome (.error r)) = some "noAccess" := ⟨rfl, rfl⟩

/-- **`mintUrl` ends with `/v1/github/mint` and uses `trimSlash`**. -/
theorem mintUrl_suffix (cfg : AppConfig) :
    mintUrl cfg = s!"{trimSlash cfg.brokerEndpoint}/v1/github/mint" := rfl

/-- **`trimSlash` strips trailing slashes via `trimSlash.strip`**. -/
theorem trimSlash_strip_slash (cs : List Char) :
    trimSlash.strip ('/' :: cs) = trimSlash.strip cs := rfl


/-- **Pre-flight refusal short-circuits `mintM`**: when `prepareMintCall` returns `.error r`,
`mintM` returns `pure (.error r)` without invoking the transport. -/
theorem mintM_preflight_error {m : Type → Type} [Monad m]
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearer : String) (cfg : AppConfig) (req : LandTokenRequest) (timeoutMs : UInt32)
    (r : LandAuthRefusal) (h : prepareMintCall bearer cfg req = .error r) :
    mintM tr bearer cfg req timeoutMs = pure (.error r) := by
  simp [mintM, h]

/-- **Two-phase isolation in `mintM`**: a `.worker` phase request is always refused pre-flight
without invoking the transport. -/
theorem mintM_worker_forbidden {m : Type → Type} [Monad m]
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearer : String) (cfg : AppConfig) (req : LandTokenRequest) (timeoutMs : UInt32)
    (hphase : req.phase = .worker) :
    ∃ r, mintM tr bearer cfg req timeoutMs = pure (.error r) := by
  have hmint : ∃ e, mintRequest cfg req = .error e := worker_has_no_push_token cfg req hphase
  obtain ⟨e, he⟩ := hmint
  have hprep : prepareMintCall bearer cfg req = .error e := by
    simp [prepareMintCall, he, bind, Except.bind]
  exact ⟨e, mintM_preflight_error tr bearer cfg req timeoutMs e hprep⟩

/-- **Transport failure fails closed in `mintM`**: when `prepareMintCall` succeeds and the
transport returns `.error err`, `mintM` returns `pure (.error (.brokerUnavailable err))`. -/
theorem mintM_transport_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearer : String) (cfg : AppConfig) (req : LandTokenRequest) (timeoutMs : UInt32)
    (plan : MintCallPlan) (err : String)
    (hp : prepareMintCall bearer cfg req = .ok plan)
    (htr : tr "POST" plan.url plan.headers "application/json" plan.body timeoutMs = pure (.error err)) :
    mintM tr bearer cfg req timeoutMs = pure (.error (.brokerUnavailable err)) := by
  simp [mintM, hp, htr]

/-- **`mintM` decodes transport response**: when `prepareMintCall` succeeds and the transport
returns `.ok resp`, `mintM` returns `pure (decodeMintResponse plan.expected resp)`. -/
theorem mintM_transport_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearer : String) (cfg : AppConfig) (req : LandTokenRequest) (timeoutMs : UInt32)
    (plan : MintCallPlan) (resp : String)
    (hp : prepareMintCall bearer cfg req = .ok plan)
    (htr : tr "POST" plan.url plan.headers "application/json" plan.body timeoutMs = pure (.ok resp)) :
    mintM tr bearer cfg req timeoutMs = pure (decodeMintResponse plan.expected resp) := by
  simp [mintM, hp, htr]

/-- **Blank `bearerEnv` refused by `validateBearerEnvName`**. -/
theorem validateBearerEnvName_blank (bearerEnv : String)
    (hb : (trimWs bearerEnv).isEmpty = true) :
    validateBearerEnvName bearerEnv = .error (.emptyField "bearerEnv") := by
  simp [validateBearerEnvName, hb]

/-- **Unset env var refused by `validateBearerEnvValue`**. -/
theorem validateBearerEnvValue_none (envName : String) :
    validateBearerEnvValue envName none = .error (.brokerUnavailable s!"unset bearer env var: {envName}") := rfl

/-- **Blank env var value refused by `validateBearerEnvValue`**. -/
theorem validateBearerEnvValue_blank (envName tok : String)
    (hb : (trimWs tok).isEmpty = true) :
    validateBearerEnvValue envName (some tok) = .error (.brokerUnavailable s!"empty bearer env var: {envName}") := by
  simp [validateBearerEnvValue, hb]

/-- **Non-blank env var value accepted by `validateBearerEnvValue`**. -/
theorem validateBearerEnvValue_ok (envName tok : String)
    (hb : (trimWs tok).isEmpty = false) :
    validateBearerEnvValue envName (some tok) = .ok tok := by
  simp [validateBearerEnvValue, hb]

/-- **Blank `bearerEnv` short-circuits `portFromEnvM`** without calling `getEnv`. -/
theorem portFromEnvM_blank_envName {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearerEnv : String) (timeoutMs : UInt32)
    (hb : (trimWs bearerEnv).isEmpty = true) :
    portFromEnvM getEnv tr bearerEnv timeoutMs = pure (.error (.emptyField "bearerEnv")) := by
  simp [portFromEnvM, validateBearerEnvName_blank bearerEnv hb]

/-- **Unset/blank env var fails closed in `portFromEnvM`**. -/
theorem portFromEnvM_bad_value {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearerEnv envName : String) (val : Option String) (r : LandAuthRefusal) (timeoutMs : UInt32)
    (hn : validateBearerEnvName bearerEnv = .ok envName)
    (hg : getEnv envName = pure val)
    (hv : validateBearerEnvValue envName val = .error r) :
    portFromEnvM getEnv tr bearerEnv timeoutMs = pure (.error r) := by
  simp [portFromEnvM, hn, hg, hv]

/-- **Valid env var constructs `portM` in `portFromEnvM`**. -/
theorem portFromEnvM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (tr : String → String → String → String → String → UInt32 → m (Except String String))
    (bearerEnv envName tok : String) (val : Option String) (timeoutMs : UInt32)
    (hn : validateBearerEnvName bearerEnv = .ok envName)
    (hg : getEnv envName = pure val)
    (hv : validateBearerEnvValue envName val = .ok tok) :
    portFromEnvM getEnv tr bearerEnv timeoutMs = pure (.ok (portM tr tok timeoutMs)) := by
  simp [portFromEnvM, hn, hg, hv]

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

-- Witness: empty bearer is refused by prepareMintCall (via theorem).
example (b : String) (hb : b.trimAscii.isEmpty = true) :
    ∃ e, prepareMintCall b sampleConfig sampleLanderReq = .error e :=
  prepareMintCall_empty_bearer b sampleConfig sampleLanderReq hb

-- Witness: mintRequest succeeds on valid config & lander request (non-vacuity for prepareMintCall_ok_inv).
example :
    (mintRequest sampleConfig sampleLanderReq).isOk = true := by decide +kernel

-- Witness: toOutcome maps refusal to blockedNoAccess "noAccess".
example :
    brokerBlockKind (toOutcome (.error .workerPhaseForbidden)) = some "noAccess" := rfl

-- Witness: refusalMessage produces non-empty text for workerPhaseForbidden.
example :
    refusalMessage .workerPhaseForbidden = "worker phase is forbidden from minting landing tokens" := rfl


-- Witness: `mintM` over `Id` maps a valid `.lander` request and mock transport response to `decodeMintResponse` (non-vacuity for `mintM_transport_ok`).
example :
    ∀ plan, prepareMintCall "bearer-secret" sampleConfig sampleLanderReq = .ok plan →
    mintM (m := Id)
      (fun _ _ _ _ _ _ => .ok "{\"ok\":true,\"token\":\"tok-1\",\"ttl_seconds\":600}")
      "bearer-secret" sampleConfig sampleLanderReq 15000 =
      decodeMintResponse plan.expected "{\"ok\":true,\"token\":\"tok-1\",\"ttl_seconds\":600}" := by
  intro plan hplan
  exact mintM_transport_ok (m := Id)
    (fun _ _ _ _ _ _ => .ok "{\"ok\":true,\"token\":\"tok-1\",\"ttl_seconds\":600}")
    "bearer-secret" sampleConfig sampleLanderReq 15000 plan
    "{\"ok\":true,\"token\":\"tok-1\",\"ttl_seconds\":600}" hplan rfl

-- Witness: `mintM` over `Id` refuses `.worker` phase without touching transport.
example :
    mintM (m := Id)
      (fun _ _ _ _ _ _ => .error "should-not-run")
      "bearer-secret" sampleConfig sampleWorkerReq 15000 =
      .error .workerPhaseForbidden := by
  have hp : prepareMintCall "bearer-secret" sampleConfig sampleWorkerReq = .error .workerPhaseForbidden := by
    decide +kernel
  exact mintM_preflight_error _ _ _ _ _ _ hp

-- Witness: `validateBearerEnvName` rejects blank env var names.
example :
    validateBearerEnvName "   " = .error (.emptyField "bearerEnv") := by decide +kernel

-- Witness: `validateBearerEnvValue` rejects `none` and blank strings, accepts non-blank.
example :
    validateBearerEnvValue "TOK_ENV" none = .error (.brokerUnavailable "unset bearer env var: TOK_ENV") := rfl
example :
    validateBearerEnvValue "TOK_ENV" (some "  ") = .error (.brokerUnavailable "empty bearer env var: TOK_ENV") := by decide +kernel
example :
    validateBearerEnvValue "TOK_ENV" (some "bearer-123") = .ok "bearer-123" := by decide +kernel

-- Witness: `portFromEnvM` over `Id` fails closed on blank env var name and unset value.
example :
    (portFromEnvM (m := Id) (fun _ => some "bearer-123")
      (fun _ _ _ _ _ _ => .ok "{}") "  " 15000).isOk = false := by decide +kernel
example :
    (portFromEnvM (m := Id) (fun _ => none)
      (fun _ _ _ _ _ _ => .ok "{}") "TOK_ENV" 15000).isOk = false := by decide +kernel

end LungSpec.LandAuthPort
