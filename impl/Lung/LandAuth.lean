import LeanJson.Compat
import LungSpec.LandAuthPort
import Lung.Http

/-! # `Lung.LandAuth`: thin broker HTTP I/O port over `LungSpec.LandAuthPort` (I-15 S3, **unwired**)

Thin I/O boundary over `Lung.httpRequest` (`substrate/http.c`) calling the credential broker's
`POST /v1/github/mint` endpoint for the `.lander` phase of two-phase landing authentication:
* **Spec-enforced pre-flight (`LungSpec.LandAuthPort.mintRequest`)**: validates `AppConfig` and
  `LandTokenRequest` before any HTTP call, refusing `.worker` phase (`workerPhaseForbidden`),
  inline PEM/token literals (`inlinePemForbidden`), `ttlSeconds = 0` or `> 600`, multi-repo
  strings, and non-minimal permissions without touching the network.
* **Fail-closed HTTP & response decode**: requires a non-empty bearer token, posts
  `LandTokenRequest.toJson` to `<brokerEndpoint>/v1/github/mint`, and maps any transport error,
  non-2xx status, invalid JSON, `ok != true`, missing token, or out-of-bounds TTL to
  `LandAuthRefusal.brokerUnavailable` (`LandAuthOutcome.blockedNoAccess`, `"noAccess"`).
* **Port binding**: `portWith` / `port` implement `LungSpec.LandAuthPort.LandAuthPort IO`.
* **`selfTest`**: offline conformance suite over a mock `Transport` (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: no machine, network address, project, forge, or person is named. -/

namespace Lung.LandAuth

open LeanJson.Compat
open LungSpec.LandAuthPort

/-- Transport seam (`method -> url -> headers -> ctype -> body -> timeoutMs -> IO String`)
so offline conformance suites and live broker callers exercise the exact same boundary. -/
abbrev Transport := String → String → String → String → String → UInt32 → IO String

/-- The real HTTP/1.1 + TLS transport (`substrate/http.c`). -/
def httpTransport : Transport := fun method url headers ctype body timeoutMs =>
  Lung.httpRequest method url "" headers ctype body timeoutMs

/-- Minted short-lived landing token together with its validated `LandToken` metadata. -/
structure IssuedToken where
  token     : String
  metadata  : LandToken
  expiresAt : String := ""
  deriving DecidableEq

instance : Repr IssuedToken where
  reprPrec t _ :=
    s!"IssuedToken(repo={t.metadata.repo}, ttl={t.metadata.ttlSeconds}, expiresAt={t.expiresAt}, token=<redacted>)"

private def trimSlash (s : String) : String :=
  let rec strip (cs : List Char) : List Char :=
    match cs with
    | '/' :: rest => strip rest
    | other => other
  String.ofList (strip s.trimAscii.toString.toList.reverse).reverse

/-- Broker endpoint URL for `POST /v1/github/mint`. -/
def mintUrl (cfg : AppConfig) : String :=
  s!"{trimSlash cfg.brokerEndpoint}/v1/github/mint"

private def bearerHeaders (bearer : String) : String :=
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

/-- Map a `mintWith` result to `LungSpec.LandAuthPort.LandAuthOutcome`. -/
def toOutcome : Except LandAuthRefusal IssuedToken → LandAuthOutcome
  | .ok issued => .granted issued.metadata
  | .error r => .blockedNoAccess (refusalMessage r)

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

/-- Request a short-lived single-repo landing token from `<brokerEndpoint>/v1/github/mint`
over `tr`. Enforces `LungSpec.LandAuthPort.mintRequest` before any HTTP call. -/
def mintWith (tr : Transport) (bearer : String) (cfg : AppConfig) (req : LandTokenRequest)
    (timeoutMs : UInt32 := 15000) : IO (Except LandAuthRefusal IssuedToken) := do
  match mintRequest cfg req with
  | .error r => pure (.error r)
  | .ok expected =>
    if bearer.trimAscii.toString.isEmpty then
      pure (.error (.brokerUnavailable "empty broker bearer token"))
    else
      let url := mintUrl cfg
      let hdrs := bearerHeaders bearer
      let body := (LandTokenRequest.toJson cfg req).compress
      try
        let resp ← tr "POST" url hdrs "application/json" body timeoutMs
        pure (decodeMintResponse expected resp)
      catch e =>
        pure (.error (.brokerUnavailable (toString e)))

/-- Request a short-lived single-repo landing token over the real HTTP/TLS substrate (`Lung.httpRequest`). -/
def mint (bearer : String) (cfg : AppConfig) (req : LandTokenRequest)
    (timeoutMs : UInt32 := 15000) : IO (Except LandAuthRefusal IssuedToken) :=
  mintWith httpTransport bearer cfg req timeoutMs

/-- Construct a `LungSpec.LandAuthPort.LandAuthPort IO` over `tr` using `bearer`. -/
def portWith (tr : Transport) (bearer : String) (timeoutMs : UInt32 := 15000) : LandAuthPort IO where
  mintLandingToken cfg req := do
    match ← mintWith tr bearer cfg req timeoutMs with
    | .ok issued => pure (.ok issued.metadata)
    | .error r => pure (.error r)

/-- Construct a `LungSpec.LandAuthPort.LandAuthPort IO` over `Lung.httpRequest` using `bearer`. -/
def port (bearer : String) (timeoutMs : UInt32 := 15000) : LandAuthPort IO :=
  portWith httpTransport bearer timeoutMs

/-- Resolve the broker bearer token from `bearerEnv` and construct a `LandAuthPort IO`, failing
closed to `.brokerUnavailable` if the environment variable is unset or empty. -/
def portFromEnvWith (tr : Transport) (bearerEnv : String) (timeoutMs : UInt32 := 15000) :
    IO (Except LandAuthRefusal (LandAuthPort IO)) := do
  if bearerEnv.trimAscii.toString.isEmpty then
    return .error (.emptyField "bearerEnv")
  match ← IO.getEnv bearerEnv with
  | none => pure (.error (.brokerUnavailable s!"unset bearer env var: {bearerEnv}"))
  | some tok =>
    if tok.trimAscii.toString.isEmpty then
      pure (.error (.brokerUnavailable s!"empty bearer env var: {bearerEnv}"))
    else
      pure (.ok (portWith tr tok timeoutMs))

/-- Resolve the broker bearer token from `bearerEnv` over the real HTTP/TLS substrate. -/
def portFromEnv (bearerEnv : String) (timeoutMs : UInt32 := 15000) :
    IO (Except LandAuthRefusal (LandAuthPort IO)) :=
  portFromEnvWith httpTransport bearerEnv timeoutMs

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Offline conformance suite for `Lung.LandAuth` over a mock HTTP `Transport`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[land-auth] {m}"
    badR.modify (· + 1)

  let cfg : AppConfig :=
    { appId := "12345"
    , installationId := "67890"
    , pemSecretRef := "secrets-store:forge-app-pem"
    , botIdentity := "forge-lander[bot]"
    , brokerEndpoint := "http://127.0.0.1:8787/" }

  let req : LandTokenRequest :=
    { phase := .lander
    , project := "proj-a"
    , runId := "run-42"
    , repo := "repo-a"
    , ttlSeconds := 600
    , contentsRW := true
    , metadataRO := true
    , extraScopes := [] }

  let callsR ← IO.mkRef (0 : Nat)
  let lastReqR ← IO.mkRef ("", "", "", "")
  let nextRespR ← IO.mkRef (Except.ok "{\"ok\":true,\"token\":\"tok-ephemeral-1\",\"ttl_seconds\":600,\"expires_at\":\"2026-11-23T00:10:00Z\"}" : Except String String)
  let mockTr : Transport := fun method url headers _ctype body _tmo => do
    callsR.modify (· + 1)
    lastReqR.set (method, url, headers, body)
    match ← nextRespR.get with
    | .ok s => pure s
    | .error err => throw (IO.userError err)

  -- 1. Worker phase is refused pre-flight without touching Transport
  match ← mintWith mockTr "bearer-secret" cfg { req with phase := .worker } with
  | .error .workerPhaseForbidden => pure ()
  | other => note s!"worker phase expected workerPhaseForbidden, got {repr other}"

  -- 2. Inline PEM / token literal is refused pre-flight without touching Transport
  match ← mintWith mockTr "bearer-secret" { cfg with pemSecretRef := "-----BEGIN RSA PRIVATE KEY-----\nabc" } req with
  | .error .inlinePemForbidden => pure ()
  | other => note s!"inline PEM expected inlinePemForbidden, got {repr other}"

  match ← mintWith mockTr "bearer-secret" { cfg with pemSecretRef := ("ghp_" ++ "testtoken") } req with
  | .error .inlinePemForbidden => pure ()
  | other => note s!"inline token expected inlinePemForbidden, got {repr other}"

  -- 3. TTL = 0, TTL > 600, multi-repo, and extraScopes are refused pre-flight
  match ← mintWith mockTr "bearer-secret" cfg { req with ttlSeconds := 0 } with
  | .error .zeroTtl => pure ()
  | other => note s!"zero ttl expected zeroTtl, got {repr other}"

  match ← mintWith mockTr "bearer-secret" cfg { req with ttlSeconds := 601 } with
  | .error (.ttlExceedsLimit 601 600) => pure ()
  | other => note s!"ttl 601 expected ttlExceedsLimit, got {repr other}"

  match ← mintWith mockTr "bearer-secret" cfg { req with repo := "org/a,org/b" } with
  | .error .multiRepoForbidden => pure ()
  | other => note s!"multi-repo expected multiRepoForbidden, got {repr other}"

  match ← mintWith mockTr "bearer-secret" cfg { req with extraScopes := ["admin:write"] } with
  | .error .invalidPermissions => pure ()
  | other => note s!"extraScopes expected invalidPermissions, got {repr other}"

  -- 4. Empty bearer fails closed without touching Transport
  match ← mintWith mockTr "   " cfg req with
  | .error (.brokerUnavailable _) => pure ()
  | other => note s!"empty bearer expected brokerUnavailable, got {repr other}"

  unless (← callsR.get) == 0 do
    note s!"pre-flight refusals must not invoke Transport (calls={← callsR.get})"

  -- 5. Valid .lander request hits POST /v1/github/mint and returns IssuedToken + LandAuthPort.mintLandingToken
  match ← mintWith mockTr "bearer-secret" cfg req with
  | .ok issued =>
    unless issued.token == "tok-ephemeral-1" && issued.metadata.ttlSeconds == 600 &&
        issued.metadata.repo == "repo-a" && issued.metadata.contentsRW && issued.metadata.metadataRO &&
        issued.metadata.botIdentity == "forge-lander[bot]" && issued.expiresAt == "2026-11-23T00:10:00Z" do
      note s!"unexpected issued token: {repr issued}"
    let (m, u, h, b) ← lastReqR.get
    unless m == "POST" && u == "http://127.0.0.1:8787/v1/github/mint" do
      note s!"unexpected method/url: {m} {u}"
    unless h == "Authorization: Bearer bearer-secret" do
      note s!"unexpected auth header: {h}"
    unless hasSub b "\"app_id\":\"12345\"" && hasSub b "\"installation_id\":\"67890\"" &&
        hasSub b "\"repository\":\"repo-a\"" && hasSub b "\"ttl_seconds\":600" do
      note s!"unexpected JSON body: {b}"
  | .error e => note s!"valid lander mintWith failed: {repr e}"

  let p := portWith mockTr "bearer-secret"
  match ← p.mintLandingToken cfg req with
  | .ok tok =>
    unless tok.repo == "repo-a" && tok.ttlSeconds == 600 && tok.contentsRW && tok.metadataRO do
      note s!"portWith returned unexpected metadata: {repr tok}"
  | .error e => note s!"portWith failed: {repr e}"

  -- 6. Broker unreachable / bad JSON / ok=false / missing token / ttl>600 fail closed to brokerUnavailable -> "noAccess"
  nextRespR.set (.error "lung:http502:-1:upstream_unreachable")
  let rUnreach ← mintWith mockTr "bearer-secret" cfg req
  unless brokerBlockKind (toOutcome rUnreach) == some "noAccess" do
    note s!"unreachable expected noAccess, got {repr rUnreach}"

  nextRespR.set (.ok "not-json")
  let rBadJson ← mintWith mockTr "bearer-secret" cfg req
  unless brokerBlockKind (toOutcome rBadJson) == some "noAccess" do
    note s!"bad JSON expected noAccess, got {repr rBadJson}"

  nextRespR.set (.ok "{\"ok\":false}")
  let rNotOk ← mintWith mockTr "bearer-secret" cfg req
  unless brokerBlockKind (toOutcome rNotOk) == some "noAccess" do
    note s!"ok=false expected noAccess, got {repr rNotOk}"

  nextRespR.set (.ok "{\"ok\":true,\"token\":\"\"}")
  let rEmptyTok ← mintWith mockTr "bearer-secret" cfg req
  unless brokerBlockKind (toOutcome rEmptyTok) == some "noAccess" do
    note s!"empty token expected noAccess, got {repr rEmptyTok}"

  nextRespR.set (.ok "{\"ok\":true,\"token\":\"tok-2\",\"ttl_seconds\":601}")
  let rOverTtl ← mintWith mockTr "bearer-secret" cfg req
  unless brokerBlockKind (toOutcome rOverTtl) == some "noAccess" do
    note s!"ttl 601 in response expected noAccess, got {repr rOverTtl}"

  -- 7. portFromEnvWith fails closed on unset env var
  match ← portFromEnvWith mockTr "LUNG_MISSING_BROKER_BEARER_XYZ" with
  | .error (.brokerUnavailable _) => pure ()
  | .error e => note s!"unset env expected brokerUnavailable, got {repr e}"
  | .ok _ => note "unset env expected error, got ok"

  let bad ← badR.get
  if bad == 0 then IO.println "land-auth conformance: ok"; return 0 else return 1

end Lung.LandAuth
