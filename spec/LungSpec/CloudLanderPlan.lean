import VbmOrchestrator
import LungSpec.LandAuthPort
import LungSpec.OrchestrateLanderRead
import LungSpec.LanderSteps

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
* **Monadic orchestration (`validateM`, `pushM`, `pushFromEnvM`)**: generic over any monad `m`
  and effect ports (`runSpawn`, `readLog`, `mint`, `getEnv`). `validateM` runs `validateSpawnArgs`,
  reads the log only when `LanderSteps.logPathOf` names one (`validateM_ok_nolog`,
  `validateM_ok_log`), and maps spawn failure to `.validated (.unavailable _)`
  (`validateM_err`). `pushM` refuses without spawning when `mint` returns `.error`
  (`pushM_mint_error`), runs `pushSpawnArgs` on `.ok`, and redacts the minted token across both
  output and spawn failure (`pushM_spawn_ok`, `pushM_spawn_err`). `pushFromEnvM` fails closed
  without reading env or minting on blank `bearerEnvVar` (`pushFromEnvM_blank_envName`) and
  without minting on unset/blank bearer env value (`pushFromEnvM_missing_bearer`,
  `pushFromEnvM_ok`).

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

/-! ## Monadic orchestration over effect ports -/

/-- Phase 1 (`validate`) orchestration over `runSpawn` and `readLog` effect ports:
runs `validateSpawnArgs`, reads the failure log only when `LanderSteps.logPathOf` names one,
and maps spawn failure to `.validated (.unavailable _)`. -/
def validateM {m : Type → Type} [Monad m]
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (readLog : String → m (Option String))
    (cfg : Config) (dir commit : String) : m Event := do
  match ← runSpawn (validateSpawnArgs cfg dir commit) with
  | .error err => pure (.validated (.unavailable err))
  | .ok out =>
    let res := outputSummary out
    let log ← match LungSpec.LanderSteps.logPathOf res.1 with
      | some p => readLog p
      | none => pure none
    pure (validateEvent res log)

/-- Phase 2 (`push`) orchestration over `mint` and `runSpawn` effect ports:
mints a `.lander` token via `landerTokenRequest cfg`; on refusal returns `.pushed (.refused _)`
without spawning; on success runs `pushSpawnArgs` and redacts the minted token across both
process output and spawn failure. -/
def pushM {m : Type → Type} [Monad m]
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (bearer : String) (cfg : Config) (dir sha : String) : m Event := do
  match ← mint bearer cfg.appConfig (landerTokenRequest cfg) cfg.timeoutMs with
  | .error refusal =>
    pure (.pushed (.refused (refusalMessage refusal)))
  | .ok issued =>
    let sa := pushSpawnArgs cfg dir sha issued.metadata.botIdentity issued.token
    match ← runSpawn sa with
    | .ok out => pure (pushEventOfOutput issued.token out)
    | .error err => pure (pushExceptionEvent issued.token err)

/-- Catch exceptions from a monadic process runner, mapping any thrown error to
`Except.error (toString e)`. -/
def runSpawnCatchM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (sa : IO.Process.SpawnArgs) : m (Except String IO.Process.Output) :=
  tryCatch (do pure (.ok (← runner sa))) (fun e => pure (.error (toString e)))

/-- Phase 1 (`validate`) orchestration over a throwing `runner` and `readLog` effect ports,
catching spawn exceptions via `runSpawnCatchM`. -/
def validateWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (readLog : String → m (Option String))
    (cfg : Config) (dir commit : String) : m Event :=
  validateM (runSpawnCatchM runner) readLog cfg dir commit

/-- Phase 2 (`push`) orchestration over `mint` and a throwing `runner`,
catching spawn exceptions via `runSpawnCatchM`. -/
def pushWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (bearer : String) (cfg : Config) (dir sha : String) : m Event :=
  pushM mint (runSpawnCatchM runner) bearer cfg dir sha

/-- Phase 2 (`push`) resolving the broker bearer token from `cfg.bearerEnvVar` via `getEnv`,
failing closed without minting or spawning if `bearerEnvVar` is blank or the env var is
unset/blank. -/
def pushFromEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cfg : Config) (dir sha : String) : m Event := do
  match bearerEnvName cfg with
  | .error r => pure (.pushed (.refused (refusalMessage r)))
  | .ok envName =>
    let val ← getEnv envName
    match bearerFromEnvValue envName val with
    | .error r => pure (.pushed (.refused (refusalMessage r)))
    | .ok bearer => pushM mint runSpawn bearer cfg dir sha

/-- Phase 2 (`push`) resolving the broker bearer token from `cfg.bearerEnvVar` via `getEnv`
and catching exceptions from `runner` via `runSpawnCatchM`. -/
def pushFromEnvWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String))
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (cfg : Config) (dir sha : String) : m Event :=
  pushFromEnvM getEnv mint (runSpawnCatchM runner) cfg dir sha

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

/-- When spawning `validateSpawnArgs` fails, `validateM` does not read any log and returns
`.validated (.unavailable err)`. -/
theorem validateM_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (readLog : String → m (Option String))
    (cfg : Config) (dir commit err : String) :
    validateM (fun _ => pure (.error err)) readLog cfg dir commit =
      pure (.validated (.unavailable err)) := by
  simp [validateM]

/-- When `outputSummary out` names no log path (`LanderSteps.logPathOf = none`), `validateM`
skips `readLog` and returns `validateEvent (outputSummary out) none`. -/
theorem validateM_ok_nolog {m : Type → Type} [Monad m] [LawfulMonad m]
    (readLog : String → m (Option String))
    (cfg : Config) (dir commit : String) (out : IO.Process.Output)
    (h : LungSpec.LanderSteps.logPathOf (outputSummary out).1 = none) :
    validateM (fun _ => pure (.ok out)) readLog cfg dir commit =
      pure (validateEvent (outputSummary out) none) := by
  simp [validateM, h]

/-- When `outputSummary out` names a log path `p`, `validateM` reads `p` and passes its result
to `validateEvent`. -/
theorem validateM_ok_log {m : Type → Type} [Monad m] [LawfulMonad m]
    (readLog : String → m (Option String))
    (cfg : Config) (dir commit p : String) (out : IO.Process.Output)
    (h : LungSpec.LanderSteps.logPathOf (outputSummary out).1 = some p) :
    validateM (fun _ => pure (.ok out)) readLog cfg dir commit =
      (do let log ← readLog p; pure (validateEvent (outputSummary out) log)) := by
  simp [validateM, h]

/-- When `mint` refuses, `pushM` fails closed to `.pushed (.refused (refusalMessage r))`
without calling `runSpawn`. -/
theorem pushM_mint_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (bearer : String) (cfg : Config) (dir sha : String) (r : LandAuthRefusal) :
    pushM (fun _ _ _ _ => pure (.error r)) runSpawn bearer cfg dir sha =
      pure (.pushed (.refused (refusalMessage r))) := by
  simp [pushM]

/-- When `mint` returns `issued` and `runSpawn` returns `out`, `pushM` returns
`pushEventOfOutput issued.token out` (redacting the minted token). -/
theorem pushM_spawn_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (issued : IssuedToken) (out : IO.Process.Output)
    (bearer : String) (cfg : Config) (dir sha : String) :
    pushM (m := m) (fun _ _ _ _ => pure (.ok issued)) (fun _ => pure (.ok out)) bearer cfg dir sha =
      pure (pushEventOfOutput issued.token out) := by
  simp [pushM]

/-- When `mint` returns `issued` and `runSpawn` fails with `err`, `pushM` returns
`pushExceptionEvent issued.token err` (redacting the minted token). -/
theorem pushM_spawn_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (issued : IssuedToken) (err : String)
    (bearer : String) (cfg : Config) (dir sha : String) :
    pushM (m := m) (fun _ _ _ _ => pure (.ok issued)) (fun _ => pure (.error err)) bearer cfg dir sha =
      pure (pushExceptionEvent issued.token err) := by
  simp [pushM]

/-- When `bearerEnvVar` is blank, `pushFromEnvM` fails closed without calling `getEnv`,
`mint`, or `runSpawn`. -/
theorem pushFromEnvM_blank_envName {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String))
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cfg : Config) (dir sha : String)
    (h : (trimWs cfg.bearerEnvVar).isEmpty = true) :
    pushFromEnvM getEnv mint runSpawn cfg dir sha =
      pure (.pushed (.refused (refusalMessage (.emptyField "bearerEnvVar")))) := by
  simp [pushFromEnvM, bearerEnvName_blank cfg h]

/-- When `getEnv` returns `none` or blank for a valid `bearerEnvVar`, `pushFromEnvM` fails closed
without calling `mint` or `runSpawn`. -/
theorem pushFromEnvM_missing_bearer {m : Type → Type} [Monad m] [LawfulMonad m]
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cfg : Config) (dir sha : String) (val : Option String) (r : LandAuthRefusal)
    (hn : (trimWs cfg.bearerEnvVar).isEmpty = false)
    (hb : bearerFromEnvValue (trimWs cfg.bearerEnvVar) val = .error r) :
    pushFromEnvM (fun _ => pure val) mint runSpawn cfg dir sha =
      pure (.pushed (.refused (refusalMessage r))) := by
  simp [pushFromEnvM, bearerEnvName_nonblank cfg hn, hb]

/-- When `bearerEnvVar` and its `getEnv` value are both valid, `pushFromEnvM` delegates
to `pushM` with the resolved bearer token. -/
theorem pushFromEnvM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runSpawn : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cfg : Config) (dir sha bearer : String)
    (hn : (trimWs cfg.bearerEnvVar).isEmpty = false)
    (hb : bearerFromEnvValue (trimWs cfg.bearerEnvVar) (some bearer) = .ok bearer) :
    pushFromEnvM (fun _ => pure (some bearer)) mint runSpawn cfg dir sha =
      pushM mint runSpawn bearer cfg dir sha := by
  simp [pushFromEnvM, bearerEnvName_nonblank cfg hn, hb]

/-- When `runner sa` succeeds with `out`, `runSpawnCatchM` returns `.ok out`. -/
theorem runSpawnCatchM_ok {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m]
    [MonadExcept ε m] [ToString ε]
    (runner : IO.Process.SpawnArgs → m IO.Process.Output) (sa : IO.Process.SpawnArgs)
    (out : IO.Process.Output)
    (htry : ∀ h : ε → m (Except String IO.Process.Output),
      tryCatch (do pure (Except.ok (← runner sa))) h = pure (Except.ok out)) :
    runSpawnCatchM (ε := ε) runner sa = pure (.ok out) :=
  htry _

/-- When `runner` throws `err` (in `Except`), `runSpawnCatchM` catches it as `.error (toString err)`. -/
theorem runSpawnCatchM_throw {ε : Type} [ToString ε]
    (err : ε) (sa : IO.Process.SpawnArgs) :
    runSpawnCatchM (m := Except ε) (ε := ε) (fun _ => throw err) sa =
      pure (.error (toString err)) := by
  simp [runSpawnCatchM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind]

/-- When `runner` throws `err` (in `Except`), `validateWithM` maps it to `.validated (.unavailable (toString err))`. -/
theorem validateWithM_throw {ε : Type} [ToString ε]
    (readLog : String → Except ε (Option String))
    (cfg : Config) (dir commit : String) (err : ε) :
    validateWithM (m := Except ε) (ε := ε) (fun _ => throw err) readLog cfg dir commit =
      pure (.validated (.unavailable (toString err))) := by
  simp [validateWithM, runSpawnCatchM_throw, validateM, pure, Except.pure, bind, Except.bind]

/-- When `mint` refuses in `pushWithM`, it fails closed without calling `runner`. -/
theorem pushWithM_mint_error {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m]
    [MonadExcept ε m] [ToString ε]
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (bearer : String) (cfg : Config) (dir sha : String) (r : LandAuthRefusal) :
    pushWithM (ε := ε) (fun _ _ _ _ => pure (.error r)) runner bearer cfg dir sha =
      pure (.pushed (.refused (refusalMessage r))) :=
  pushM_mint_error (runSpawnCatchM (ε := ε) runner) bearer cfg dir sha r

/-- When `mint` returns `issued` and `runner` throws `err` (in `Except`), `pushWithM` redacts
`issued.token` from `toString err`. -/
theorem pushWithM_throw {ε : Type} [ToString ε]
    (issued : IssuedToken) (err : ε) (bearer : String) (cfg : Config) (dir sha : String) :
    pushWithM (m := Except ε) (ε := ε)
      (fun _ _ _ _ => pure (.ok issued)) (fun _ => throw err) bearer cfg dir sha =
      pure (pushExceptionEvent issued.token (toString err)) := by
  simp [pushWithM, runSpawnCatchM_throw, pushM, pure, Except.pure, bind, Except.bind]

/-- When `bearerEnvVar` is blank, `pushFromEnvWithM` fails closed without calling `getEnv`,
`mint`, or `runner`. -/
theorem pushFromEnvWithM_blank_envName {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m]
    [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String))
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (cfg : Config) (dir sha : String)
    (h : (trimWs cfg.bearerEnvVar).isEmpty = true) :
    pushFromEnvWithM (ε := ε) getEnv mint runner cfg dir sha =
      pure (.pushed (.refused (refusalMessage (.emptyField "bearerEnvVar")))) :=
  pushFromEnvM_blank_envName getEnv mint (runSpawnCatchM (ε := ε) runner) cfg dir sha h

/-- When `getEnv` returns `none` or blank for a valid `bearerEnvVar`, `pushFromEnvWithM` fails
closed without calling `mint` or `runner`. -/
theorem pushFromEnvWithM_missing_bearer {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m]
    [MonadExcept ε m] [ToString ε]
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (cfg : Config) (dir sha : String) (val : Option String) (r : LandAuthRefusal)
    (hn : (trimWs cfg.bearerEnvVar).isEmpty = false)
    (hb : bearerFromEnvValue (trimWs cfg.bearerEnvVar) val = .error r) :
    pushFromEnvWithM (ε := ε) (fun _ => pure val) mint runner cfg dir sha =
      pure (.pushed (.refused (refusalMessage r))) :=
  pushFromEnvM_missing_bearer mint (runSpawnCatchM (ε := ε) runner) cfg dir sha val r hn hb

/-- When `bearerEnvVar` and its `getEnv` value are both valid, `pushFromEnvWithM` delegates
to `pushWithM` with the resolved bearer token. -/
theorem pushFromEnvWithM_ok {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m]
    [MonadExcept ε m] [ToString ε]
    (mint : String → AppConfig → LandTokenRequest → UInt32 → m (Except LandAuthRefusal IssuedToken))
    (runner : IO.Process.SpawnArgs → m IO.Process.Output)
    (cfg : Config) (dir sha bearer : String)
    (hn : (trimWs cfg.bearerEnvVar).isEmpty = false)
    (hb : bearerFromEnvValue (trimWs cfg.bearerEnvVar) (some bearer) = .ok bearer) :
    pushFromEnvWithM (ε := ε) (fun _ => pure (some bearer)) mint runner cfg dir sha =
      pushWithM (ε := ε) mint runner bearer cfg dir sha :=
  pushFromEnvM_ok mint (runSpawnCatchM (ε := ε) runner) cfg dir sha bearer hn hb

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

example : Id.run (validateM (m := Id) (fun _ => .error "no binary") (fun _ => none) sampleConfig "/wt" "abc") =
    .validated (.unavailable "no binary") := rfl
example : Id.run (pushM (m := Id) (fun _ _ _ _ => .error .workerPhaseForbidden)
    (fun _ => .error "should not run") "b" sampleConfig "/wt" "sha") =
    .pushed (.refused "worker phase is forbidden from minting landing tokens") := rfl
example : Id.run (pushFromEnvM (m := Id) (fun _ => none)
    (fun _ _ _ _ => .error .workerPhaseForbidden) (fun _ => .error "should not run")
    sampleConfig "/wt" "sha") =
    .pushed (.refused "credential broker unavailable: unset bearer env var: LUNG_BROKER_TOKEN") := rfl
example : validateWithM (m := Except String) (ε := String) (fun _ => throw "spawn boom")
    (fun _ => pure none) sampleConfig "/wt" "abc" =
    .ok (.validated (.unavailable "spawn boom")) := rfl
example : pushFromEnvWithM (m := Except String) (ε := String) (fun _ => pure none)
    (fun _ _ _ _ => pure (.error .workerPhaseForbidden)) (fun _ => throw "should not run")
    sampleConfig "/wt" "sha" =
    .ok (.pushed (.refused "credential broker unavailable: unset bearer env var: LUNG_BROKER_TOKEN")) := rfl

end LungSpec.CloudLanderPlan
