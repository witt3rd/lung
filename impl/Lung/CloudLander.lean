import LeanJson.Compat
import VbmOrchestrator
import LungSpec.LandAuthPort
import LungSpec.OrchestrateLanderRead
import LungSpec.LanderSteps
import Lung.LandAuth
import Lung.OrchestrateLander

/-! # `Lung.CloudLander`: thin two-phase cloud lander adapter (I-15 S3, **unwired**)

Composes `Lung.LandAuth` and `Lung.OrchestrateLander` to enforce two-phase landing
authentication for cloud workers:
* **Phase 1 (`validateWith` / `validatePort`)**: runs `land-direct --validate COMMIT` without
  minting or exposing any push token, explicitly unsetting `tokenEnvVar`, `GITHUB_TOKEN`, and
  `GH_TOKEN` in the child process environment.
* **Phase 2 (`pushWith` / `pushPort`)**: requests a single-repo, ≤600s (`Contents: RW`,
  `Metadata: RO`) GitHub App installation token via `Lung.LandAuth.mintWith` in `.lander` phase
  only, injects it into the child lander's environment (never argv), sets bot commit identity
  (`GIT_AUTHOR_NAME` / `GIT_COMMITTER_NAME`), and redacts the token from any error output.
* **Fail closed**: any `LandAuthRefusal`, missing bearer env var, or spawn error maps to a typed
  `VbmOrchestrator.Event` (`validated (.unavailable _)` or `pushed (.refused _)`), never falling
  back to ambient credentials.
* **`selfTest`**: offline conformance suite over mock `Transport` and `SpawnRunner` seams
  (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `OrchestrateMain.lean` do not import this module yet; wiring follows in
a later slice per decision 0081). Generic: no machine, network address, project, forge, or person
is named. -/

namespace Lung.CloudLander

open LeanJson.Compat VbmOrchestrator
open LungSpec.LandAuthPort
open LungSpec.OrchestrateLanderRead

/-- Injectable process-runner seam for `IO.Process.SpawnArgs`. -/
abbrev SpawnRunner := IO.Process.SpawnArgs → IO IO.Process.Output

/-- Default process runner backed by `IO.Process.output`. -/
def ioSpawnRunner : SpawnRunner := IO.Process.output

/-- Injectable log-reader seam for `--validate` failure logs. -/
abbrev LogReader := String → IO (Option String)

/-- Configuration for two-phase cloud landing (all data; zero secrets). -/
structure Config where
  appConfig    : AppConfig
  project      : String
  runId        : String
  repo         : String
  ttlSeconds   : Nat := maxLandingTokenTtlSeconds
  botEmail     : String := ""
  command      : Array String := defaultCommandArgs
  tokenEnvVar  : String := "LUNG_LAND_TOKEN"
  bearerEnvVar : String := "LUNG_BROKER_TOKEN"
  timeoutMs    : UInt32 := 15000
  deriving DecidableEq, Repr

/-- Environment overrides for Phase 1 (`--validate`): explicitly strip push tokens. -/
def validateEnv (cfg : Config) : Array (String × Option String) :=
  #[ (cfg.tokenEnvVar, none)
   , ("GITHUB_TOKEN", none)
   , ("GH_TOKEN", none) ]

/-- Environment overrides for Phase 2 (`--push`): pass minted short-lived token and bot identity. -/
def pushEnv (cfg : Config) (issued : Lung.LandAuth.IssuedToken) : Array (String × Option String) :=
  let base : Array (String × Option String) :=
    #[ (cfg.tokenEnvVar, some issued.token)
     , ("GIT_AUTHOR_NAME", some issued.metadata.botIdentity)
     , ("GIT_COMMITTER_NAME", some issued.metadata.botIdentity) ]
  if cfg.botEmail.trimAscii.toString.isEmpty then base
  else base ++ #[ ("GIT_AUTHOR_EMAIL", some cfg.botEmail)
                , ("GIT_COMMITTER_EMAIL", some cfg.botEmail) ]

/-- Redact a non-empty secret token from text so it never appears in a `PushResult` or log. -/
def redactToken (tok s : String) : String :=
  if tok.isEmpty then s else s.replace tok "<redacted>"

/-- Construct the `.lander`-phase single-repo `LandTokenRequest` for `cfg`. -/
def landerTokenRequest (cfg : Config) : LandTokenRequest :=
  { phase       := .lander
  , project     := cfg.project
  , runId       := cfg.runId
  , repo        := cfg.repo
  , ttlSeconds  := cfg.ttlSeconds
  , contentsRW  := true
  , metadataRO  := true
  , extraScopes := [] }

/-- Phase 1 (`validate`): run `land-direct --validate COMMIT` without any push token. -/
def validateWith (runner : SpawnRunner) (logReader : LogReader) (cfg : Config)
    (dir commit : String) : IO Event := do
  let baseSa := landerSpawnArgs dir (validateArgs commit) cfg.command
  let sa : IO.Process.SpawnArgs := { baseSa with env := validateEnv cfg }
  try
    let out ← runner sa
    let res := outputSummary out
    let log ← match LungSpec.LanderSteps.logPathOf res.1 with
      | some p => logReader p
      | none => pure none
    pure (validateEvent res log)
  catch e =>
    pure (.validated (.unavailable (toString e)))

/-- Phase 1 (`validate`) over `IO.Process.output` and `Lung.OrchestrateLander.readLogOpt`. -/
def validatePort (cfg : Config) (dir commit : String) : IO Event :=
  validateWith ioSpawnRunner Lung.OrchestrateLander.readLogOpt cfg dir commit

/-- Phase 2 (`push`): mint a ≤600s single-repo landing token in `.lander` phase, then run
`land-direct --push SHA` with that token in the child environment only. -/
def pushWith (tr : Lung.LandAuth.Transport) (runner : SpawnRunner) (bearer : String)
    (cfg : Config) (dir sha : String) : IO Event := do
  match ← Lung.LandAuth.mintWith tr bearer cfg.appConfig (landerTokenRequest cfg) cfg.timeoutMs with
  | .error refusal =>
    pure (.pushed (.refused (Lung.LandAuth.refusalMessage refusal)))
  | .ok issued =>
    let baseSa := landerSpawnArgs dir (pushArgs sha) cfg.command
    let sa : IO.Process.SpawnArgs := { baseSa with env := pushEnv cfg issued }
    try
      let out ← runner sa
      let safeOut : IO.Process.Output :=
        { exitCode := out.exitCode
        , stdout   := redactToken issued.token out.stdout
        , stderr   := redactToken issued.token out.stderr }
      pure (pushEvent (outputSummary safeOut))
    catch e =>
      pure (.pushed (.refused (redactToken issued.token (toString e))))

/-- Phase 2 (`push`) resolving the broker bearer token from `cfg.bearerEnvVar`. Fails closed
if the env var is unset or empty. -/
def pushFromEnvWith (tr : Lung.LandAuth.Transport) (runner : SpawnRunner)
    (cfg : Config) (dir sha : String) : IO Event := do
  let envName := cfg.bearerEnvVar.trimAscii.toString
  if envName.isEmpty then
    return .pushed (.refused (Lung.LandAuth.refusalMessage (.emptyField "bearerEnvVar")))
  match ← IO.getEnv envName with
  | none =>
    pure (.pushed (.refused (Lung.LandAuth.refusalMessage (.brokerUnavailable s!"unset bearer env var: {envName}"))))
  | some bearer =>
    if bearer.trimAscii.toString.isEmpty then
      pure (.pushed (.refused (Lung.LandAuth.refusalMessage (.brokerUnavailable s!"empty bearer env var: {envName}"))))
    else
      pushWith tr runner bearer cfg dir sha

/-- Phase 2 (`push`) over `Lung.httpRequest` and `IO.Process.output` using `cfg.bearerEnvVar`. -/
def pushPort (cfg : Config) (dir sha : String) : IO Event :=
  pushFromEnvWith Lung.LandAuth.httpTransport ioSpawnRunner cfg dir sha

private def sameEvent (a b : Event) : Bool := toString (repr a) == toString (repr b)
private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Offline conformance suite for `Lung.CloudLander` over mock `Transport` and `SpawnRunner`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[cloud-lander] {m}"
    badR.modify (· + 1)

  let appCfg : AppConfig :=
    { appId          := "12345"
    , installationId := "67890"
    , pemSecretRef   := "secrets-store:forge-app-pem"
    , botIdentity    := "forge-lander[bot]"
    , brokerEndpoint := "http://127.0.0.1:8787" }

  let cfg : Config :=
    { appConfig := appCfg
    , project   := "proj-a"
    , runId     := "run-42"
    , repo      := "org/repo-a"
    , botEmail  := "lander@example.invalid" }

  let httpCallsR ← IO.mkRef (0 : Nat)
  let nextHttpR ← IO.mkRef
    (Except.ok "{\"ok\":true,\"token\":\"ephem-push-tok-99\",\"ttl_seconds\":600}" : Except String String)
  let mockTr : Lung.LandAuth.Transport := fun _m _u _h _c _b _t => do
    httpCallsR.modify (· + 1)
    match ← nextHttpR.get with
    | .ok s => pure s
    | .error e => throw (IO.userError e)

  let spawnCallsR ← IO.mkRef (0 : Nat)
  let lastSpawnR ← IO.mkRef (none : Option IO.Process.SpawnArgs)
  let nextOutR ← IO.mkRef
    ({ exitCode := 0
     , stdout   := "{\"sha\":\"abc123\",\"commits\":1,\"tier1_seconds\":1,\"result\":\"validated\",\"exit\":0}\n"
     , stderr   := "" } : IO.Process.Output)
  let mockRunner : SpawnRunner := fun sa => do
    spawnCallsR.modify (· + 1)
    lastSpawnR.set (some sa)
    nextOutR.get

  let noLogs : LogReader := fun _ => pure none

  -- 1. Phase 1 (validateWith) never mints a push token and strips push token env vars
  let evVal ← validateWith mockRunner noLogs cfg "/tmp/wt" "deadbeef"
  unless sameEvent evVal (.validated (.passed "abc123")) do
    note s!"validateWith expected passed abc123, got {repr evVal}"
  unless (← httpCallsR.get) == 0 do
    note s!"validateWith must not call broker (httpCalls={← httpCallsR.get})"
  match ← lastSpawnR.get with
  | none => note "validateWith did not invoke SpawnRunner"
  | some sa =>
    unless sa.args == #["--validate", "deadbeef"] && sa.cwd == some "/tmp/wt" do
      note s!"unexpected validate args/cwd: {repr sa.args} {repr sa.cwd}"
    unless sa.env.contains ("LUNG_LAND_TOKEN", none) &&
        sa.env.contains ("GITHUB_TOKEN", none) && sa.env.contains ("GH_TOKEN", none) do
      note s!"validateWith must unset push tokens in child env: {repr sa.env}"

  -- 2. Phase 2 (pushWith) mints <=600s single-repo token and passes it in env (never argv)
  nextOutR.set
    { exitCode := 0
    , stdout   := "{\"sha\":\"abc123\",\"commits\":1,\"tier1_seconds\":null,\"result\":\"landed\",\"exit\":0}\n"
    , stderr   := "" }
  let evPush ← pushWith mockTr mockRunner "broker-bearer" cfg "/tmp/wt" "abc123"
  unless sameEvent evPush (.pushed (.landed "abc123")) do
    note s!"pushWith expected landed abc123, got {repr evPush}"
  unless (← httpCallsR.get) == 1 do
    note s!"pushWith expected 1 broker call, got {← httpCallsR.get}"
  match ← lastSpawnR.get with
  | none => note "pushWith did not invoke SpawnRunner"
  | some sa =>
    unless sa.args == #["--push", "abc123"] do
      note s!"pushWith args must not carry token: {repr sa.args}"
    unless sa.env.contains ("LUNG_LAND_TOKEN", some "ephem-push-tok-99") &&
        sa.env.contains ("GIT_AUTHOR_NAME", some "forge-lander[bot]") &&
        sa.env.contains ("GIT_COMMITTER_EMAIL", some "lander@example.invalid") do
      note s!"pushWith env missing minted token or bot identity: {repr sa.env}"

  -- 3. Minted token is redacted if echoed in lander stderr/reason on failure
  nextOutR.set
    { exitCode := 1
    , stdout   := "{\"sha\":null,\"commits\":1,\"tier1_seconds\":null,\"result\":\"error\",\"exit\":1,\"reason\":\"auth failed for ephem-push-tok-99\"}\n"
    , stderr   := "fatal: token ephem-push-tok-99 rejected" }
  let evLeak ← pushWith mockTr mockRunner "broker-bearer" cfg "/tmp/wt" "abc123"
  let leakStr := toString (repr evLeak)
  if hasSub leakStr "ephem-push-tok-99" then
    note s!"pushWith leaked minted token in event: {leakStr}"

  -- 4. Pre-flight / broker failure fails closed to Event.pushed (.refused _) without spawning lander
  let prevSpawns ← spawnCallsR.get
  let evBadTtl ← pushWith mockTr mockRunner "broker-bearer" { cfg with ttlSeconds := 601 } "/tmp/wt" "abc123"
  match evBadTtl with
  | .pushed (.refused _) => pure ()
  | other => note s!"ttl>600 expected pushed refused, got {repr other}"

  nextHttpR.set (.error "broker timeout")
  let evBrokerErr ← pushWith mockTr mockRunner "broker-bearer" cfg "/tmp/wt" "abc123"
  match evBrokerErr with
  | .pushed (.refused _) => pure ()
  | other => note s!"broker error expected pushed refused, got {repr other}"

  let evMissingEnv ← pushFromEnvWith mockTr mockRunner
    { cfg with bearerEnvVar := "LUNG_MISSING_CLOUD_LANDER_BEARER_XYZ" } "/tmp/wt" "abc123"
  match evMissingEnv with
  | .pushed (.refused _) => pure ()
  | other => note s!"missing bearer env expected pushed refused, got {repr other}"

  unless (← spawnCallsR.get) == prevSpawns do
    note s!"refused push must not spawn lander (spawns={← spawnCallsR.get}, prev={prevSpawns})"

  let bad ← badR.get
  if bad == 0 then IO.println "cloud-lander conformance: ok"; return 0 else return 1

end Lung.CloudLander
