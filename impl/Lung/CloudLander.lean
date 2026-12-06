import LeanJson.Compat
import VbmOrchestrator
import LungSpec.LandAuthPort
import LungSpec.OrchestrateLanderRead
import LungSpec.CloudLanderPlan
import Lung.LandAuth
import Lung.OrchestrateLander

/-! # `Lung.CloudLander`: thin two-phase cloud lander adapter (I-15 S3, **unwired**)

Composes `Lung.LandAuth`, `Lung.OrchestrateLander`, and `LungSpec.CloudLanderPlan` to enforce
two-phase landing authentication for cloud workers. Every pure decision (environment overrides,
token redaction, `.lander` token request construction, and bearer env validation) lives in
`LungSpec.CloudLanderPlan`; this module only runs processes, reads env/logs, and calls the broker.
* **`selfTest`**: offline conformance suite over mock `Transport` and `SpawnRunner` seams
  (auto-registered in `lung-check`).

Generic: no machine, network address, project, forge, or person is named. -/

namespace Lung.CloudLander

open LeanJson.Compat VbmOrchestrator
open LungSpec.LandAuthPort
open LungSpec.OrchestrateLanderRead
open LungSpec.CloudLanderPlan

export LungSpec.CloudLanderPlan (Config validateEnv redactToken landerTokenRequest)

/-- Injectable process-runner seam for `IO.Process.SpawnArgs`. -/
abbrev SpawnRunner := IO.Process.SpawnArgs → IO IO.Process.Output

/-- Injectable log-reader seam for `--validate` failure logs. -/
abbrev LogReader := String → IO (Option String)

/-- Environment overrides for Phase 2 (`--push`): pass minted short-lived token and bot identity. -/
abbrev pushEnv (cfg : Config) (issued : Lung.LandAuth.IssuedToken) : Array (String × Option String) :=
  LungSpec.CloudLanderPlan.pushEnvIssued cfg issued

/-- Phase 1 (`validate`): run `land-direct --validate COMMIT` without any push token. -/
abbrev validateWith (runner : SpawnRunner) (logReader : LogReader) (cfg : Config)
    (dir commit : String) : IO Event :=
  validateWithM runner logReader cfg dir commit

/-- Phase 1 (`validate`) over `IO.Process.output` and `IO.FS.readFile`. -/
abbrev validatePort (cfg : Config) (dir commit : String) : IO Event :=
  validatePortM IO.Process.output (fun s => IO.FS.readFile s) cfg dir commit

/-- Phase 2 (`push`): mint a ≤600s single-repo landing token in `.lander` phase, then run
`land-direct --push SHA` with that token in the child environment only. -/
abbrev pushWith (tr : Lung.LandAuth.Transport) (runner : SpawnRunner) (bearer : String)
    (cfg : Config) (dir sha : String) : IO Event :=
  pushWithTransportM tr runner bearer cfg dir sha

/-- Phase 2 (`push`) resolving the broker bearer token from `cfg.bearerEnvVar`. Fails closed
if the env var is unset or empty. -/
abbrev pushFromEnvWith (tr : Lung.LandAuth.Transport) (runner : SpawnRunner)
    (cfg : Config) (dir sha : String) : IO Event :=
  pushFromEnvTransportM (fun k => IO.getEnv k) tr runner cfg dir sha

/-- Phase 2 (`push`) over `Lung.httpRequest` and `IO.Process.output` using `cfg.bearerEnvVar`. -/
abbrev pushPort (cfg : Config) (dir sha : String) : IO Event :=
  pushPortM (fun m u a h c b t => Lung.httpRequest m u a h c b t) (fun k => IO.getEnv k)
    IO.Process.output cfg dir sha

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
    unless validateSpawnArgsOk sa "/tmp/wt" "deadbeef" do
      note s!"unexpected validate args/cwd/env: {repr sa.args} {repr sa.cwd} {repr sa.env}"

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
    unless pushSpawnArgsOk sa "abc123" "ephem-push-tok-99" "forge-lander[bot]" "lander@example.invalid" do
      note s!"pushWith args/env invalid: {repr sa.args} {repr sa.env}"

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
  unless isPushedRefused evBadTtl do
    note s!"ttl>600 expected pushed refused, got {repr evBadTtl}"

  nextHttpR.set (.error "broker timeout")
  let evBrokerErr ← pushWith mockTr mockRunner "broker-bearer" cfg "/tmp/wt" "abc123"
  unless isPushedRefused evBrokerErr do
    note s!"broker error expected pushed refused, got {repr evBrokerErr}"

  let evMissingEnv ← pushFromEnvWith mockTr mockRunner
    { cfg with bearerEnvVar := "LUNG_MISSING_CLOUD_LANDER_BEARER_XYZ" } "/tmp/wt" "abc123"
  unless isPushedRefused evMissingEnv do
    note s!"missing bearer env expected pushed refused, got {repr evMissingEnv}"

  unless (← spawnCallsR.get) == prevSpawns do
    note s!"refused push must not spawn lander (spawns={← spawnCallsR.get}, prev={prevSpawns})"

  let bad ← badR.get
  if bad == 0 then IO.println "cloud-lander conformance: ok"; return 0 else return 1

end Lung.CloudLander
