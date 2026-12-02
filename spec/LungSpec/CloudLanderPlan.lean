import VbmOrchestrator
import LungSpec.LandAuthPort
import LungSpec.OrchestrateLanderRead

/-! # `LungSpec.CloudLanderPlan`: pure two-phase cloud lander plan & redaction (I-03 / I-15 S3)

Specifies all pure decisions of `impl/Lung/CloudLander.lean` as proved functions:
* **Phase 1 environment (`validateEnv`, `validateSpawnArgs`)**: strips `cfg.tokenEnvVar`,
  `GITHUB_TOKEN`, and `GH_TOKEN` (`none`) and never injects any credential value
  (`validateEnv_no_some`, `validateEnv_strips_tokenEnvVar`, `validateEnv_strips_github_token`,
  `validateEnv_strips_gh_token`).
* **Phase 2 environment (`pushEnv`, `pushSpawnArgs`)**: injects the minted token in `cfg.tokenEnvVar`
  and bot identity in `GIT_AUTHOR_NAME` / `GIT_COMMITTER_NAME` (plus email when non-blank), and
  never puts the token in process argv (`pushEnv_carries_token`, `pushSpawnArgs_args`).
* **Token redaction (`redactToken`, `redactOutput`, `pushEventOfOutput`, `pushExceptionEvent`)**:
  replaces any non-empty token with `"<redacted>"` across stdout, stderr, and exception text while
  preserving `exitCode` (`redactToken_empty`, `redactToken_nonempty`, `redactOutput_exitCode`).
* **`.lander` token request (`landerTokenRequest`)**: always `.lander` phase with `contentsRW = true`,
  `metadataRO = true`, and `extraScopes = []` (`landerTokenRequest_phase`,
  `landerTokenRequest_narrow_scopes`).
* **Bearer-env validation (`bearerEnvName`, `bearerFromEnvValue`)**: fails closed to typed
  `LandAuthRefusal` on blank `bearerEnvVar`, unset env var, or blank env value (`bearerEnvName_blank`,
  `bearerFromEnvValue_none`, `bearerFromEnvValue_blank`, `bearerFromEnvValue_ok`).

What is **not** proved: that `IO.getEnv` or `IO.Process.output` behaves faithfully at the OS boundary. -/

namespace LungSpec.CloudLanderPlan

open VbmOrchestrator
open LungSpec.LandAuthPort
open LungSpec.OrchestrateLanderRead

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

/-- Trim leading and trailing whitespace (kernel-reducible). -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Environment overrides for Phase 1 (`--validate`): explicitly strip push tokens. -/
def validateEnv (cfg : Config) : Array (String × Option String) :=
  #[ (cfg.tokenEnvVar, none)
   , ("GITHUB_TOKEN", none)
   , ("GH_TOKEN", none) ]

/-- Environment overrides for Phase 2 (`--push`): pass minted short-lived token and bot identity. -/
def pushEnv (cfg : Config) (botIdentity token : String) : Array (String × Option String) :=
  let base : Array (String × Option String) :=
    #[ (cfg.tokenEnvVar, some token)
     , ("GIT_AUTHOR_NAME", some botIdentity)
     , ("GIT_COMMITTER_NAME", some botIdentity) ]
  if blank cfg.botEmail then base
  else base ++ #[ ("GIT_AUTHOR_EMAIL", some cfg.botEmail)
                , ("GIT_COMMITTER_EMAIL", some cfg.botEmail) ]

/-- Redact a non-empty secret token from text so it never appears in a `PushResult` or log. -/
def redactToken (tok s : String) : String :=
  if tok.isEmpty then s else s.replace tok "<redacted>"

/-- Redact a non-empty secret token from both `stdout` and `stderr` of a process output. -/
def redactOutput (tok : String) (out : IO.Process.Output) : IO.Process.Output :=
  { exitCode := out.exitCode
  , stdout   := redactToken tok out.stdout
  , stderr   := redactToken tok out.stderr }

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

/-- Process spawn arguments for Phase 1 (`--validate COMMIT`), stripping push tokens from env. -/
def validateSpawnArgs (cfg : Config) (dir commit : String) : IO.Process.SpawnArgs :=
  { landerSpawnArgs dir (validateArgs commit) cfg.command with env := validateEnv cfg }

/-- Process spawn arguments for Phase 2 (`--push SHA`), passing the minted token in env only. -/
def pushSpawnArgs (cfg : Config) (dir sha botIdentity token : String) : IO.Process.SpawnArgs :=
  { landerSpawnArgs dir (pushArgs sha) cfg.command with env := pushEnv cfg botIdentity token }

/-- Validate `cfg.bearerEnvVar` as a non-blank environment variable name (fail closed). -/
def bearerEnvName (cfg : Config) : Except LandAuthRefusal String :=
  let envName := trimWs cfg.bearerEnvVar
  if envName.isEmpty then
    .error (.emptyField "bearerEnvVar")
  else
    .ok envName

/-- Validate the value read from `IO.getEnv envName` (fail closed on unset or blank). -/
def bearerFromEnvValue (envName : String) (val : Option String) : Except LandAuthRefusal String :=
  match val with
  | none => .error (.brokerUnavailable s!"unset bearer env var: {envName}")
  | some bearer =>
    if blank bearer then
      .error (.brokerUnavailable s!"empty bearer env var: {envName}")
    else
      .ok bearer

/-- Map a Phase 2 process output to `Event.pushed` after redacting `tok`. -/
def pushEventOfOutput (tok : String) (out : IO.Process.Output) : Event :=
  pushEvent (outputSummary (redactOutput tok out))

/-- Map a Phase 2 spawn exception message to `Event.pushed (.refused _)` after redacting `tok`. -/
def pushExceptionEvent (tok err : String) : Event :=
  .pushed (.refused (redactToken tok err))

/-! ## Theorems -/

theorem validateEnv_strips_tokenEnvVar (cfg : Config) :
    (cfg.tokenEnvVar, none) ∈ (validateEnv cfg).toList := by
  simp [validateEnv]

theorem validateEnv_strips_github_token (cfg : Config) :
    ("GITHUB_TOKEN", none) ∈ (validateEnv cfg).toList := by
  simp [validateEnv]

theorem validateEnv_strips_gh_token (cfg : Config) :
    ("GH_TOKEN", none) ∈ (validateEnv cfg).toList := by
  simp [validateEnv]

/-- Phase 1 (`validateEnv`) never sets any environment variable to `some _`. -/
theorem validateEnv_no_some (cfg : Config) :
    ∀ kv ∈ (validateEnv cfg).toList, kv.2 = none := by
  intro kv hkv
  simp [validateEnv] at hkv
  rcases hkv with rfl | rfl | rfl <;> rfl

theorem pushEnv_carries_token (cfg : Config) (botIdentity token : String) :
    (cfg.tokenEnvVar, some token) ∈ (pushEnv cfg botIdentity token).toList := by
  unfold pushEnv
  split <;> simp

theorem pushEnv_carries_botIdentity (cfg : Config) (botIdentity token : String) :
    ("GIT_AUTHOR_NAME", some botIdentity) ∈ (pushEnv cfg botIdentity token).toList ∧
    ("GIT_COMMITTER_NAME", some botIdentity) ∈ (pushEnv cfg botIdentity token).toList := by
  unfold pushEnv
  split <;> simp

theorem pushEnv_email_blank (cfg : Config) (botIdentity token : String)
    (h : blank cfg.botEmail = true) :
    (pushEnv cfg botIdentity token).size = 3 := by
  simp [pushEnv, h]

theorem pushEnv_email_present (cfg : Config) (botIdentity token : String)
    (h : blank cfg.botEmail = false) :
    ("GIT_AUTHOR_EMAIL", some cfg.botEmail) ∈ (pushEnv cfg botIdentity token).toList ∧
    ("GIT_COMMITTER_EMAIL", some cfg.botEmail) ∈ (pushEnv cfg botIdentity token).toList := by
  simp [pushEnv, h]

theorem redactToken_empty (s : String) : redactToken "" s = s := rfl

theorem redactToken_nonempty (tok s : String) (h : tok.isEmpty = false) :
    redactToken tok s = s.replace tok "<redacted>" := by
  simp [redactToken, h]

theorem redactOutput_exitCode (tok : String) (out : IO.Process.Output) :
    (redactOutput tok out).exitCode = out.exitCode := rfl

theorem redactOutput_stdout (tok : String) (out : IO.Process.Output) :
    (redactOutput tok out).stdout = redactToken tok out.stdout := rfl

theorem redactOutput_stderr (tok : String) (out : IO.Process.Output) :
    (redactOutput tok out).stderr = redactToken tok out.stderr := rfl

theorem landerTokenRequest_phase (cfg : Config) :
    (landerTokenRequest cfg).phase = .lander := rfl

theorem landerTokenRequest_narrow_scopes (cfg : Config) :
    (landerTokenRequest cfg).contentsRW = true ∧
    (landerTokenRequest cfg).metadataRO = true ∧
    (landerTokenRequest cfg).extraScopes = [] := ⟨rfl, rfl, rfl⟩

theorem landerTokenRequest_repo (cfg : Config) :
    (landerTokenRequest cfg).repo = cfg.repo := rfl

theorem landerTokenRequest_ttl (cfg : Config) :
    (landerTokenRequest cfg).ttlSeconds = cfg.ttlSeconds := rfl

theorem validateSpawnArgs_args (cfg : Config) (dir commit : String) :
    (validateSpawnArgs cfg dir commit).args = argvOf cfg.command (validateArgs commit) := rfl

theorem validateSpawnArgs_env (cfg : Config) (dir commit : String) :
    (validateSpawnArgs cfg dir commit).env = validateEnv cfg := rfl

theorem pushSpawnArgs_args (cfg : Config) (dir sha botIdentity token : String) :
    (pushSpawnArgs cfg dir sha botIdentity token).args = argvOf cfg.command (pushArgs sha) := rfl

theorem pushSpawnArgs_env (cfg : Config) (dir sha botIdentity token : String) :
    (pushSpawnArgs cfg dir sha botIdentity token).env = pushEnv cfg botIdentity token := rfl

theorem bearerEnvName_blank (cfg : Config)
    (h : (trimWs cfg.bearerEnvVar).isEmpty = true) :
    bearerEnvName cfg = .error (.emptyField "bearerEnvVar") := by
  simp [bearerEnvName, h]

theorem bearerEnvName_nonblank (cfg : Config)
    (h : (trimWs cfg.bearerEnvVar).isEmpty = false) :
    bearerEnvName cfg = .ok (trimWs cfg.bearerEnvVar) := by
  simp [bearerEnvName, h]

theorem bearerFromEnvValue_none (envName : String) :
    bearerFromEnvValue envName none = .error (.brokerUnavailable s!"unset bearer env var: {envName}") := rfl

theorem bearerFromEnvValue_blank (envName val : String)
    (h : blank val = true) :
    bearerFromEnvValue envName (some val) = .error (.brokerUnavailable s!"empty bearer env var: {envName}") := by
  simp [bearerFromEnvValue, h]

theorem bearerFromEnvValue_ok (envName val : String)
    (h : blank val = false) :
    bearerFromEnvValue envName (some val) = .ok val := by
  simp [bearerFromEnvValue, h]

theorem pushEventOfOutput_eq (tok : String) (out : IO.Process.Output) :
    pushEventOfOutput tok out = pushEvent (outputSummary (redactOutput tok out)) := rfl

theorem pushExceptionEvent_eq (tok err : String) :
    pushExceptionEvent tok err = .pushed (.refused (redactToken tok err)) := rfl

/-! ## Non-vacuity witnesses -/

private def sampleAppConfig : AppConfig :=
  { appId          := "12345"
  , installationId := "67890"
  , pemSecretRef   := "secrets-store:forge-app-pem"
  , botIdentity    := "forge-lander[bot]"
  , brokerEndpoint := "http://127.0.0.1:8787" }

private def sampleConfig : Config :=
  { appConfig := sampleAppConfig
  , project   := "proj-a"
  , runId     := "run-42"
  , repo      := "org/repo-a"
  , botEmail  := "lander@example.invalid" }

example : (pushEnv { sampleConfig with botEmail := "  " } "bot" "tok").size = 3 := by decide +kernel
example : ("GIT_AUTHOR_EMAIL", some "lander@example.invalid") ∈
    (pushEnv sampleConfig "bot" "tok").toList := by decide +kernel
example : redactToken "" "auth failed" = "auth failed" := rfl
example : bearerEnvName { sampleConfig with bearerEnvVar := "   " } =
    .error (.emptyField "bearerEnvVar") := by decide +kernel
example : bearerEnvName sampleConfig = .ok "LUNG_BROKER_TOKEN" := by decide +kernel
example : bearerFromEnvValue "LUNG_BROKER_TOKEN" (some "  ") =
    .error (.brokerUnavailable "empty bearer env var: LUNG_BROKER_TOKEN") := by decide +kernel
example : bearerFromEnvValue "LUNG_BROKER_TOKEN" (some "secret") = .ok "secret" := by decide +kernel

end LungSpec.CloudLanderPlan
