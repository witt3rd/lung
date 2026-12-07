import LeanJson.Compat
import LungSpec.Jail

/-! # LungSpec.JailPort: host bwrap+systemd vs cloud microVM isolation port (I-15 S3, **unwired**)

Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).
Companion to `docs/studies/cloud-parity/inventory.md` (§2 row 2, §3) and `docs/decisions/0070`.

Specifies the pure isolation port contract across the two worker execution backends:
* **Host adapter (`JailBackend.hostBwrap`)**:
  Delegates workspace mounts, read-only protected paths, hidden `$HOME`/`oauthDir`, and network
  unsharing to the host `bwrap` jail policy (`HostJailPolicy`) inside a `systemd --user` cgroup
  slice (`systemdSlice`, e.g. `lung-pool.slice`).
* **Cloud adapter (`JailBackend.cloudMicroVm`)**:
  Runs the agent as an unprivileged user inside an ephemeral Firecracker microVM (`MicroVmSpec`)
  holding only per-run short-lived scoped tokens—never a GitHub push token (`cloud_forbids_push_token`),
  never root secrets (`cloud_forbids_root_secrets`), and never as `root` (`cloud_forbids_root_user`).
* **Fail-closed validation (`validateConfig`, `admitRun`)**:
  Every invalid or non-compliant configuration is refused with a typed `JailRefusal`.

Generic: no machine, network address, project, forge, cloud vendor, or person is named. -/

namespace LungSpec.JailPort

open LeanJson.Compat

/-- Execution isolation backend for worker tool runs. -/
inductive JailBackend where
  | hostBwrap
  | cloudMicroVm
  deriving DecidableEq, Repr

/-- Host `bwrap` + `systemd --user` jail policy parameters. -/
structure HostJailPolicy where
  store        : String
  workdir      : String
  systemdSlice : String
  protect      : List String := []
  network      : Bool := false
  oauthDir     : String := ""
  workReadOnly : Bool := false
  deriving DecidableEq, Repr

/-- Cloud ephemeral Firecracker microVM isolation parameters. -/
structure MicroVmSpec where
  vmId             : String
  imageDigest      : String
  unprivilegedUser : String
  nestedBwrap      : Bool := false
  hasPushToken     : Bool := false
  hasRootSecrets   : Bool := false
  scopedTokenRefs  : List String := []
  wallSeconds      : Nat
  deriving DecidableEq, Repr

/-- Unified jail configuration over host `bwrap` or cloud `microVM`. -/
inductive JailConfig where
  | host (policy : HostJailPolicy)
  | cloud (vm : MicroVmSpec)
  deriving DecidableEq, Repr

/-- Typed fail-closed refusals for jail configuration and execution. -/
inductive JailRefusal where
  | emptyField (field : String)
  | rootUserForbidden
  | pushTokenForbiddenInCloudVm
  | rootSecretsForbiddenInCloudVm
  | zeroWallSeconds
  | backendUnavailable (detail : String)
  | executionFailed (detail : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Request to execute a command inside the configured jail. -/
structure JailRunRequest where
  command : String
  args    : List String := []
  workdir : String
  deriving DecidableEq, Repr

/-- Outcome of a jailed command execution. -/
structure JailRunResult where
  exitCode      : Nat
  stdout        : String
  stderr        : String
  teardownClean : Bool
  deriving DecidableEq, Repr

/-- Normalized isolation guarantees established by validating a `JailConfig`. -/
structure IsolationGuarantees where
  backend               : JailBackend
  processBoundary       : String
  unprivileged          : Bool
  homeHidden            : Bool
  networkUnshared       : Bool
  pushTokenPresent      : Bool
  rootSecretsPresent    : Bool
  delegatesToHostPolicy : Option HostJailPolicy
  protectedPaths        : List String
  systemdSlice          : Option String
  deriving DecidableEq, Repr

/-- Abstract port contract for running commands inside an isolated worker jail. -/
structure JailPort (m : Type → Type) where
  run      : JailConfig → JailRunRequest → m (Except JailRefusal JailRunResult)
  teardown : JailConfig → m (Except JailRefusal Unit)

/-- Validate a `HostJailPolicy` and lift it into `IsolationGuarantees`. -/
def validateHost (p : HostJailPolicy) : Except JailRefusal IsolationGuarantees :=
  if p.store.isEmpty then
    .error (.emptyField "store")
  else if p.workdir.isEmpty then
    .error (.emptyField "workdir")
  else if p.systemdSlice.isEmpty then
    .error (.emptyField "systemdSlice")
  else
    .ok { backend               := .hostBwrap
          processBoundary       := "bwrap+systemd"
          unprivileged          := true
          homeHidden            := true
          networkUnshared       := !p.network
          pushTokenPresent      := false
          rootSecretsPresent    := false
          delegatesToHostPolicy := some p
          protectedPaths        := p.protect
          systemdSlice          := some p.systemdSlice }

/-- Validate a `MicroVmSpec`, refusing `root`, push tokens, root secrets, and zero wallSeconds. -/
def validateCloud (vm : MicroVmSpec) : Except JailRefusal IsolationGuarantees :=
  if vm.vmId.isEmpty then
    .error (.emptyField "vmId")
  else if vm.imageDigest.isEmpty then
    .error (.emptyField "imageDigest")
  else if vm.unprivilegedUser.isEmpty then
    .error (.emptyField "unprivilegedUser")
  else if vm.unprivilegedUser == "root" then
    .error .rootUserForbidden
  else if vm.hasPushToken then
    .error .pushTokenForbiddenInCloudVm
  else if vm.hasRootSecrets then
    .error .rootSecretsForbiddenInCloudVm
  else if vm.wallSeconds == 0 then
    .error .zeroWallSeconds
  else
    .ok { backend               := .cloudMicroVm
          processBoundary       := "firecracker-microvm"
          unprivileged          := true
          homeHidden            := true
          networkUnshared       := false
          pushTokenPresent      := false
          rootSecretsPresent    := false
          delegatesToHostPolicy := none
          protectedPaths        := []
          systemdSlice          := none }

/-- Validate either backend's configuration fail-closed. -/
def validateConfig : JailConfig → Except JailRefusal IsolationGuarantees
  | .host p  => validateHost p
  | .cloud v => validateCloud v

/-- Validate both `JailConfig` and `JailRunRequest` before any execution port call. -/
def admitRun (cfg : JailConfig) (req : JailRunRequest) : Except JailRefusal IsolationGuarantees := do
  let g ← validateConfig cfg
  if req.command.isEmpty then
    .error (.emptyField "command")
  else if req.workdir.isEmpty then
    .error (.emptyField "workdir")
  else
    .ok g

/-- Whether a `JailConfig` runs the code guest directly inside the microVM boundary without nested `bwrap`. -/
def usesDirectGuest : JailConfig → Bool
  | .host _  => false
  | .cloud v => !v.nestedBwrap

/-- Validate `cfg` and `req` fail-closed and decide whether to run the code guest directly without nested `bwrap`. -/
def planGuestSpawn (cfg : JailConfig) (req : JailRunRequest) : Except JailRefusal Bool := do
  let _ ← admitRun cfg req
  pure (usesDirectGuest cfg)

/-- Convenience wrapper for `planGuestSpawn` taking raw command, args, and workdir strings. -/
def planGuestSpawnFor (cfg : JailConfig) (command : String) (args : List String) (workdir : String) :
    Except JailRefusal Bool :=
  planGuestSpawn cfg { command, args, workdir }

/-- Environment overrides for running the code guest directly inside an ephemeral cloud microVM. -/
def guestEnvList (store agentsSeen pathExtra pathVal : String) : List (String × Option String) :=
  let base : List (String × Option String) :=
    [ ("PYTHONUNBUFFERED", some "1")
    , ("LANG", some "C.UTF-8")
    , ("LUNG_PY_STORE", some store)
    , ("LUNG_AGENTS_SEEN", some agentsSeen)
    , ("GIT_CONFIG_GLOBAL", some "/dev/null")
    , ("GIT_OPTIONAL_LOCKS", some "0")
    , ("GIT_TERMINAL_PROMPT", some "0") ]
  if pathExtra.isEmpty then base else base ++ [("PATH", some pathVal)]

/-- Adapter configuration for host `bwrap+systemd` and cloud `microVM` execution. -/
structure AdapterConfig where
  home         : String := "/tmp"
  systemdCmd   : String := "systemd-run"
  bwrapCmd     : String := "bwrap"
  cloudExecCmd : String := "cloud-vm-exec"
  deriving DecidableEq, Repr

/-- Convert `HostJailPolicy` to `LungSpec.Jail.Policy` (plumbing only). -/
def toJailPolicy (p : HostJailPolicy) : LungSpec.Jail.Policy :=
  { store := p.store
  , workdir := p.workdir
  , workReadOnly := p.workReadOnly
  , protect := p.protect
  , network := p.network
  , oauthDir := p.oauthDir }

/-- Build the `systemd-run --user --scope` + `bwrap` command and argv for a host run. -/
def hostRunCmd (acfg : AdapterConfig) (p : HostJailPolicy) (req : JailRunRequest) :
    String × Array String :=
  let bwrapArgs := LungSpec.Jail.argv (toJailPolicy p) acfg.home
  let scopeArgs :=
    ["--user", "--scope", "--quiet", s!"--slice={p.systemdSlice}", "--", acfg.bwrapCmd] ++
      bwrapArgs ++ ["--", req.command] ++ req.args
  (acfg.systemdCmd, scopeArgs.toArray)

/-- Build the cloud microVM execution command and argv for a cloud run. -/
def cloudRunCmd (acfg : AdapterConfig) (vm : MicroVmSpec) (req : JailRunRequest) :
    String × Array String :=
  let vmArgs :=
    ["run", "--vm-id", vm.vmId, "--image", vm.imageDigest,
      "--user", vm.unprivilegedUser, "--wall-seconds", toString vm.wallSeconds,
      "--workdir", req.workdir] ++
      (if vm.nestedBwrap then ["--nested-bwrap"] else []) ++
      (vm.scopedTokenRefs.flatMap fun ref => ["--token-ref", ref]) ++
      ["--", req.command] ++ req.args
  (acfg.cloudExecCmd, vmArgs.toArray)

/-- Build the teardown command and argv for either backend. -/
def teardownCmd (acfg : AdapterConfig) : JailConfig → String × Array String
  | .host p => ("systemctl", #["--user", "reset-failed", p.systemdSlice])
  | .cloud vm => (acfg.cloudExecCmd, #["teardown", "--vm-id", vm.vmId])

/-- Human-readable refusal message for `JailRefusal`. -/
def JailRefusal.message : JailRefusal → String
  | .emptyField f => s!"empty required field: {f}"
  | .rootUserForbidden => "root user is forbidden in cloud microVM"
  | .pushTokenForbiddenInCloudVm => "push token is forbidden in cloud microVM"
  | .rootSecretsForbiddenInCloudVm => "root secrets are forbidden in cloud microVM"
  | .zeroWallSeconds => "wallSeconds must be positive"
  | .backendUnavailable detail => s!"jail backend unavailable: {detail}"
  | .executionFailed detail => s!"jail execution failed: {detail}"

/-- Construct an optional cloud `JailConfig` from environment values (`LUNG_MICROVM_ID` presence selects cloud).
Invalid or missing required fields remain empty/0 so `validateCloud` / `admitRun` fails closed. -/
def cloudConfigOfEnv (vmId imageDigest user wallSecStr : Option String)
    (nestedBwrap hasPushToken hasRootSecrets : Bool) : Option JailConfig :=
  match vmId with
  | some id =>
    if id.isEmpty then none
    else
      some (.cloud
        { vmId := id
        , imageDigest := imageDigest.getD ""
        , unprivilegedUser := user.getD ""
        , nestedBwrap := nestedBwrap
        , hasPushToken := hasPushToken
        , hasRootSecrets := hasRootSecrets
        , wallSeconds := (wallSecStr.bind String.toNat?).getD 0 })
  | none => none

/-- Check whether an environment variable is present and non-empty via `getEnv`. -/
def nonEmptyEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (k : String) : m Bool := do
  match ← getEnv k with
  | some v => pure (!v.isEmpty)
  | none => pure false

/-- Read optional cloud microVM jail configuration from `getEnv` (`LUNG_MICROVM_ID` presence selects cloud).
Falls back from `LUNG_MICROVM_USER` to `USER`, checks `LUNG_MICROVM_NESTED_BWRAP` presence,
and detects push tokens (`GITHUB_TOKEN`, `GH_TOKEN`, `LUNG_PUSH_TOKEN`) and root secrets
(`DOPPLER_TOKEN`, `LUNG_ADMIN_TOKEN`, `LUNG_SUPABASE_SERVICE_ROLE_KEY`) fail-closed via
`cloudConfigOfEnv`. -/
def cloudConfigFromEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) : m (Option JailConfig) := do
  let vmId ← getEnv "LUNG_MICROVM_ID"
  let imageDigest ← getEnv "LUNG_IMAGE_DIGEST"
  let user ← match ← getEnv "LUNG_MICROVM_USER" with
    | some u => pure (some u)
    | none => getEnv "USER"
  let wallSec ← getEnv "LUNG_MICROVM_WALL_SECONDS"
  let nestedBwrap := (← getEnv "LUNG_MICROVM_NESTED_BWRAP").isSome
  let hasPushToken :=
    (← nonEmptyEnvM getEnv "GITHUB_TOKEN") ||
    (← nonEmptyEnvM getEnv "GH_TOKEN") ||
    (← nonEmptyEnvM getEnv "LUNG_PUSH_TOKEN")
  let hasRootSecrets :=
    (← nonEmptyEnvM getEnv "DOPPLER_TOKEN") ||
    (← nonEmptyEnvM getEnv "LUNG_ADMIN_TOKEN") ||
    (← nonEmptyEnvM getEnv "LUNG_SUPABASE_SERVICE_ROLE_KEY")
  pure (cloudConfigOfEnv vmId imageDigest user wallSec nestedBwrap hasPushToken hasRootSecrets)


/-- Output of an invoked external process at the jail boundary. -/
structure ProcOutput where
  exitCode : Nat
  stdout   : String
  stderr   : String
  deriving DecidableEq, Repr

/-- Monadic process-runner seam (`cmd -> args -> cwd -> m (Except String ProcOutput)`). -/
abbrev ProcRunnerM (m : Type → Type) :=
  String → Array String → Option String → m (Except String ProcOutput)

/-- Build `IO.Process.SpawnArgs` for a jail command invocation. -/
def procSpawnArgs (cmd : String) (args : Array String) (cwd : Option String) :
    IO.Process.SpawnArgs :=
  { cmd, args, cwd := cwd.map System.FilePath.mk }

/-- Convert `IO.Process.Output` into `ProcOutput`. -/
def procOutputOf (out : IO.Process.Output) : ProcOutput :=
  { exitCode := out.exitCode.toNat, stdout := out.stdout, stderr := out.stderr }

/-- Adapt a `SpawnArgs -> m (Except String IO.Process.Output)` runner into `ProcRunnerM m`. -/
def procRunnerWithM {m : Type → Type} [Monad m]
    (runProc : IO.Process.SpawnArgs → m (Except String IO.Process.Output)) : ProcRunnerM m :=
  fun cmd args cwd => do
    match ← runProc (procSpawnArgs cmd args cwd) with
    | .ok out => pure (.ok (procOutputOf out))
    | .error err => pure (.error err)

/-- Invoke `runner` with `(cmd, args, cwd)` and map backend errors / exit status into `Except JailRefusal JailRunResult`. -/
def runCmdWithM {m : Type → Type} [Monad m]
    (runner : ProcRunnerM m) (cmd : String) (args : Array String)
    (cwd : Option String) : m (Except JailRefusal JailRunResult) := do
  match ← runner cmd args cwd with
  | .error err => pure (.error (.backendUnavailable err))
  | .ok out =>
    pure (.ok
      { exitCode := out.exitCode
      , stdout := out.stdout
      , stderr := out.stderr
      , teardownClean := out.exitCode == 0 })

/-- Construct a `JailPort m` over `runner` and `acfg`, enforcing `admitRun` / `validateConfig` fail-closed. -/
def portWithM {m : Type → Type} [Monad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig := {}) : JailPort m where
  run cfg req := do
    match admitRun cfg req with
    | .error r => pure (.error r)
    | .ok _ =>
      let (cmd, args) := match cfg with
        | .host p => hostRunCmd acfg p req
        | .cloud vm => cloudRunCmd acfg vm req
      let cwd := match cfg with
        | .host _ => some req.workdir
        | .cloud _ => none
      runCmdWithM runner cmd args cwd
  teardown cfg := do
    match validateConfig cfg with
    | .error r => pure (.error r)
    | .ok _ =>
      let (cmd, args) := teardownCmd acfg cfg
      match ← runner cmd args none with
      | .error err => pure (.error (.backendUnavailable err))
      | .ok out =>
        if out.exitCode == 0 then pure (.ok ())
        else pure (.error (.executionFailed s!"teardown exited {out.exitCode}: {out.stderr}"))

/-- Validate `cfg` and `(command, args, workdir)` fail-closed for a persistent code-tool guest spawn,
returning `true` for direct microVM execution without nested `bwrap`, `false` for `bwrap`, or invoking
`throwError` with `JailRefusal.message` on refusal. -/
def prepareGuestSpawnM {m : Type → Type} [Monad m]
    (throwError : String → m Bool)
    (cfg : JailConfig) (command : String) (args : List String) (workdir : String) : m Bool := do
  match planGuestSpawnFor cfg command args workdir with
  | .ok direct => pure direct
  | .error r => throwError (JailRefusal.message r)

/-- Default `IO` process runner backed by `IO.Process.output`, mapping exceptions to `Except.error`. -/
def ioProcRunner : ProcRunnerM IO :=
  procRunnerWithM fun sa => do
    try
      pure (.ok (← IO.Process.output sa))
    catch e =>
      pure (.error (toString e))

/-- Construct an `IO` `JailPort` over `IO.Process.output` (`ioProcRunner`). -/
def ioPort (acfg : AdapterConfig := {}) : JailPort IO :=
  portWithM ioProcRunner acfg

/-- Validate `cfg` and `(command, args, workdir)` in `IO` for a persistent code-tool guest spawn,
throwing `IO.userError` on a fail-closed `JailRefusal`. -/
def ioPrepareGuestSpawn (cfg : JailConfig) (command : String) (args : List String) (workdir : String) : IO Bool :=
  prepareGuestSpawnM (fun msg => throw (IO.userError msg)) cfg command args workdir

/-- Read optional cloud microVM jail configuration from the `IO` process environment via `IO.getEnv`. -/
def ioCloudConfigFromEnv : IO (Option JailConfig) :=
  cloudConfigFromEnvM (m := IO) fun k => IO.getEnv k

/-- Environment overrides array for running the code guest directly inside an ephemeral cloud microVM. -/
def guestEnvArray (p : LungSpec.Jail.Policy) : Array (String × Option String) :=
  (guestEnvList p.store p.agentsSeen p.pathExtra (LungSpec.Jail.pathValue p)).toArray

/-- Encode `JailBackend` as JSON. -/
def JailBackend.toJson : JailBackend → Json
  | .hostBwrap    => Json.str "host_bwrap"
  | .cloudMicroVm => Json.str "cloud_microvm"

/-- Encode `IsolationGuarantees` as JSON for boundary adapters and telemetry. -/
def IsolationGuarantees.toJson (g : IsolationGuarantees) : Json :=
  Json.mkObj
    [ ("backend", g.backend.toJson)
    , ("process_boundary", Json.str g.processBoundary)
    , ("unprivileged", Json.bool g.unprivileged)
    , ("home_hidden", Json.bool g.homeHidden)
    , ("network_unshared", Json.bool g.networkUnshared)
    , ("push_token_present", Json.bool g.pushTokenPresent)
    , ("root_secrets_present", Json.bool g.rootSecretsPresent) ]

/-! ## Theorems -/

/-- **Cloud microVM forbids push tokens**: a `MicroVmSpec` with `hasPushToken = true` is never
accepted by `validateConfig`. -/
theorem cloud_forbids_push_token (vm : MicroVmSpec) (hpush : vm.hasPushToken = true) :
    ∀ g, validateConfig (.cloud vm) ≠ .ok g := by
  intro g hok
  simp only [validateConfig, validateCloud] at hok
  repeat (split at hok <;> try cases hok)

/-- When earlier fields are valid, `hasPushToken = true` is refused specifically with
`.pushTokenForbiddenInCloudVm`. -/
theorem cloud_forbids_push_token_explicit (vm : MicroVmSpec)
    (h1 : vm.vmId.isEmpty = false) (h2 : vm.imageDigest.isEmpty = false)
    (h3 : vm.unprivilegedUser.isEmpty = false) (h4 : (vm.unprivilegedUser == "root") = false)
    (hpush : vm.hasPushToken = true) :
    validateConfig (.cloud vm) = .error .pushTokenForbiddenInCloudVm := by
  simp [validateConfig, validateCloud, h1, h2, h3, h4, hpush]

/-- **Cloud microVM forbids root secrets**: a `MicroVmSpec` with `hasRootSecrets = true` is never
accepted by `validateConfig`. -/
theorem cloud_forbids_root_secrets (vm : MicroVmSpec) (hsec : vm.hasRootSecrets = true) :
    ∀ g, validateConfig (.cloud vm) ≠ .ok g := by
  intro g hok
  simp only [validateConfig, validateCloud] at hok
  repeat (split at hok <;> try cases hok)

/-- When earlier fields are valid and `hasPushToken = false`, `hasRootSecrets = true` is refused
specifically with `.rootSecretsForbiddenInCloudVm`. -/
theorem cloud_forbids_root_secrets_explicit (vm : MicroVmSpec)
    (h1 : vm.vmId.isEmpty = false) (h2 : vm.imageDigest.isEmpty = false)
    (h3 : vm.unprivilegedUser.isEmpty = false) (h4 : (vm.unprivilegedUser == "root") = false)
    (hpush : vm.hasPushToken = false) (hsec : vm.hasRootSecrets = true) :
    validateConfig (.cloud vm) = .error .rootSecretsForbiddenInCloudVm := by
  simp [validateConfig, validateCloud, h1, h2, h3, h4, hpush, hsec]

/-- **Cloud microVM forbids root user**: running as `"root"` inside the microVM is never accepted. -/
theorem cloud_forbids_root_user (vm : MicroVmSpec) (hroot : vm.unprivilegedUser = "root") :
    ∀ g, validateConfig (.cloud vm) ≠ .ok g := by
  intro g hok
  simp only [validateConfig, validateCloud] at hok
  repeat (split at hok <;> try cases hok)
  simp_all

/-- **Host adapter delegates to `HostJailPolicy`**: a validated host config records
`.hostBwrap`, delegates to `some p`, preserves `p.protect`, binds `systemdSlice`, and
mirrors `!p.network` and `homeHidden = true`. -/
theorem host_delegates_to_jail_policy (p : HostJailPolicy) (g : IsolationGuarantees)
    (h : validateConfig (.host p) = .ok g) :
    g.backend = .hostBwrap ∧
    g.delegatesToHostPolicy = some p ∧
    g.protectedPaths = p.protect ∧
    g.systemdSlice = some p.systemdSlice ∧
    g.networkUnshared = !p.network ∧
    g.homeHidden = true := by
  simp only [validateConfig, validateHost] at h
  repeat (split at h <;> try cases h)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Global isolation invariant**: any accepted `JailConfig` (host or cloud) is unprivileged,
hides `$HOME`, holds no push token, and holds no root secrets. -/
theorem validated_never_holds_push_or_root_secrets (cfg : JailConfig) (g : IsolationGuarantees)
    (h : validateConfig cfg = .ok g) :
    g.pushTokenPresent = false ∧ g.rootSecretsPresent = false ∧ g.unprivileged = true ∧ g.homeHidden = true := by
  cases cfg with
  | host p =>
    simp only [validateConfig, validateHost] at h
    repeat (split at h <;> try cases h)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cloud vm =>
    simp only [validateConfig, validateCloud] at h
    repeat (split at h <;> try cases h)
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Run admission preserves config validation**: `admitRun cfg req = .ok g` implies
`validateConfig cfg = .ok g`. -/
theorem admitRun_requires_valid_config (cfg : JailConfig) (req : JailRunRequest)
    (g : IsolationGuarantees) (h : admitRun cfg req = .ok g) :
    validateConfig cfg = .ok g := by
  unfold admitRun at h
  cases hv : validateConfig cfg with
  | error e => simp [hv, bind, Except.bind] at h
  | ok g0 =>
    simp only [hv, bind, Except.bind] at h
    repeat (split at h <;> try cases h)
    rfl

/-- **Cloud microVM without nested `bwrap` runs the guest directly inside the microVM boundary.** -/
theorem cloud_no_nested_bwrap_uses_direct (vm : MicroVmSpec) (h : vm.nestedBwrap = false) :
    usesDirectGuest (.cloud vm) = true := by
  simp [usesDirectGuest, h]

/-- **Cloud microVM with `nestedBwrap = true` keeps `bwrap` enabled.** -/
theorem cloud_nested_bwrap_uses_bwrap (vm : MicroVmSpec) (h : vm.nestedBwrap = true) :
    usesDirectGuest (.cloud vm) = false := by
  simp [usesDirectGuest, h]

/-- **Host backend never bypasses `bwrap`.** -/
theorem host_never_uses_direct (p : HostJailPolicy) :
    usesDirectGuest (.host p) = false := rfl

/-- **Guest spawn planning preserves `admitRun`**: `planGuestSpawn cfg req = .ok d` implies `admitRun cfg req` succeeded. -/
theorem planGuestSpawn_requires_admitRun (cfg : JailConfig) (req : JailRunRequest)
    (d : Bool) (h : planGuestSpawn cfg req = .ok d) :
    ∃ g, admitRun cfg req = .ok g := by
  unfold planGuestSpawn at h
  cases ha : admitRun cfg req with
  | error e => simp [ha, bind, Except.bind] at h
  | ok g => exact ⟨g, rfl⟩

/-- **`toJailPolicy` preserves all `HostJailPolicy` fields verbatim.** -/
theorem toJailPolicy_preserves_fields (p : HostJailPolicy) :
    (toJailPolicy p).store = p.store ∧
    (toJailPolicy p).workdir = p.workdir ∧
    (toJailPolicy p).workReadOnly = p.workReadOnly ∧
    (toJailPolicy p).protect = p.protect ∧
    (toJailPolicy p).network = p.network ∧
    (toJailPolicy p).oauthDir = p.oauthDir :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`hostRunCmd` invokes `acfg.systemdCmd`.** -/
theorem hostRunCmd_uses_systemdCmd (acfg : AdapterConfig) (p : HostJailPolicy) (req : JailRunRequest) :
    (hostRunCmd acfg p req).1 = acfg.systemdCmd := rfl

/-- **`hostRunCmd` includes `--user`, `--scope`, the `--slice=` flag, `acfg.bwrapCmd`, and `req.command`.** -/
theorem hostRunCmd_includes_slice_and_bwrap (acfg : AdapterConfig) (p : HostJailPolicy) (req : JailRunRequest) :
    let args := (hostRunCmd acfg p req).2.toList
    "--user" ∈ args ∧ "--scope" ∈ args ∧ s!"--slice={p.systemdSlice}" ∈ args ∧
    acfg.bwrapCmd ∈ args ∧ req.command ∈ args := by
  simp [hostRunCmd]

/-- **`cloudRunCmd` invokes `acfg.cloudExecCmd`.** -/
theorem cloudRunCmd_uses_cloudExecCmd (acfg : AdapterConfig) (vm : MicroVmSpec) (req : JailRunRequest) :
    (cloudRunCmd acfg vm req).1 = acfg.cloudExecCmd := rfl

/-- **`cloudRunCmd` includes `run`, `vmId`, `imageDigest`, `unprivilegedUser`, `workdir`, and `command`.** -/
theorem cloudRunCmd_includes_vm_and_user (acfg : AdapterConfig) (vm : MicroVmSpec) (req : JailRunRequest) :
    let args := (cloudRunCmd acfg vm req).2.toList
    "run" ∈ args ∧ vm.vmId ∈ args ∧ vm.imageDigest ∈ args ∧
    vm.unprivilegedUser ∈ args ∧ req.workdir ∈ args ∧ req.command ∈ args := by
  simp [cloudRunCmd]

/-- **`cloudRunCmd` passes `--nested-bwrap` when `vm.nestedBwrap = true`.** -/
theorem cloudRunCmd_nestedBwrap_flag (acfg : AdapterConfig) (vm : MicroVmSpec) (req : JailRunRequest)
    (h : vm.nestedBwrap = true) :
    "--nested-bwrap" ∈ (cloudRunCmd acfg vm req).2.toList := by
  simp [cloudRunCmd, h]

/-- **`teardownCmd` resets the host systemd slice via `systemctl`.** -/
theorem teardownCmd_host (acfg : AdapterConfig) (p : HostJailPolicy) :
    teardownCmd acfg (.host p) = ("systemctl", #["--user", "reset-failed", p.systemdSlice]) := rfl

/-- **`teardownCmd` tears down the cloud microVM via `acfg.cloudExecCmd`.** -/
theorem teardownCmd_cloud (acfg : AdapterConfig) (vm : MicroVmSpec) :
    teardownCmd acfg (.cloud vm) = (acfg.cloudExecCmd, #["teardown", "--vm-id", vm.vmId]) := rfl


/-- **`runCmdWithM` maps a runner error to `.backendUnavailable`.** -/
theorem runCmdWithM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (runner : ProcRunnerM m) (cmd : String) (args : Array String) (cwd : Option String)
    (err : String) (h : runner cmd args cwd = pure (.error err)) :
    runCmdWithM runner cmd args cwd = pure (.error (.backendUnavailable err)) := by
  simp [runCmdWithM, h]

/-- **`runCmdWithM` preserves process output and sets `teardownClean := (out.exitCode == 0)`.** -/
theorem runCmdWithM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (runner : ProcRunnerM m) (cmd : String) (args : Array String) (cwd : Option String)
    (out : ProcOutput) (h : runner cmd args cwd = pure (.ok out)) :
    runCmdWithM runner cmd args cwd =
      pure (.ok { exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr, teardownClean := out.exitCode == 0 }) := by
  simp [runCmdWithM, h]

/-- **`portWithM.run` refuses invalid configs/requests before touching `runner`.** -/
theorem portWithM_run_refuses_invalid {m : Type → Type} [Monad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig) (cfg : JailConfig) (req : JailRunRequest)
    (r : JailRefusal) (h : admitRun cfg req = .error r) :
    (portWithM runner acfg).run cfg req = pure (.error r) := by
  simp [portWithM, h]

/-- **`portWithM.run` on a valid host config delegates to `hostRunCmd` with `some req.workdir`.** -/
theorem portWithM_run_host_valid {m : Type → Type} [Monad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig) (p : HostJailPolicy) (req : JailRunRequest)
    (g : IsolationGuarantees) (h : admitRun (.host p) req = .ok g) :
    (portWithM runner acfg).run (.host p) req =
      runCmdWithM runner (hostRunCmd acfg p req).1 (hostRunCmd acfg p req).2 (some req.workdir) := by
  simp [portWithM, h]

/-- **`portWithM.run` on a valid cloud config delegates to `cloudRunCmd` with `cwd := none`.** -/
theorem portWithM_run_cloud_valid {m : Type → Type} [Monad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig) (vm : MicroVmSpec) (req : JailRunRequest)
    (g : IsolationGuarantees) (h : admitRun (.cloud vm) req = .ok g) :
    (portWithM runner acfg).run (.cloud vm) req =
      runCmdWithM runner (cloudRunCmd acfg vm req).1 (cloudRunCmd acfg vm req).2 none := by
  simp [portWithM, h]

/-- **`portWithM.teardown` refuses invalid configs before touching `runner`.** -/
theorem portWithM_teardown_refuses_invalid {m : Type → Type} [Monad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig) (cfg : JailConfig)
    (r : JailRefusal) (h : validateConfig cfg = .error r) :
    (portWithM runner acfg).teardown cfg = pure (.error r) := by
  simp [portWithM, h]

/-- **`portWithM.teardown` succeeds when `validateConfig` succeeds and the teardown command exits `0`.** -/
theorem portWithM_teardown_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig) (cfg : JailConfig)
    (g : IsolationGuarantees) (out : ProcOutput)
    (hval : validateConfig cfg = .ok g)
    (hrun : runner (teardownCmd acfg cfg).1 (teardownCmd acfg cfg).2 none = pure (.ok out))
    (hexit : out.exitCode = 0) :
    (portWithM runner acfg).teardown cfg = pure (.ok ()) := by
  simp [portWithM, hval, hrun, hexit]

/-- **`portWithM.teardown` fails closed with `.executionFailed` on a non-zero exit code.** -/
theorem portWithM_teardown_nonzero {m : Type → Type} [Monad m] [LawfulMonad m]
    (runner : ProcRunnerM m) (acfg : AdapterConfig) (cfg : JailConfig)
    (g : IsolationGuarantees) (out : ProcOutput)
    (hval : validateConfig cfg = .ok g)
    (hrun : runner (teardownCmd acfg cfg).1 (teardownCmd acfg cfg).2 none = pure (.ok out))
    (hexit : out.exitCode ≠ 0) :
    (portWithM runner acfg).teardown cfg =
      pure (.error (.executionFailed s!"teardown exited {out.exitCode}: {out.stderr}")) := by
  simp [portWithM, hval, hrun, hexit]

/-- **`prepareGuestSpawnM` returns the planned `direct` boolean when `planGuestSpawnFor` succeeds.** -/
theorem prepareGuestSpawnM_ok {m : Type → Type} [Monad m]
    (throwError : String → m Bool) (cfg : JailConfig) (command : String)
    (args : List String) (workdir : String) (direct : Bool)
    (h : planGuestSpawnFor cfg command args workdir = .ok direct) :
    prepareGuestSpawnM throwError cfg command args workdir = pure direct := by
  simp [prepareGuestSpawnM, h]

/-- **`prepareGuestSpawnM` invokes `throwError` with `JailRefusal.message` when `planGuestSpawnFor` refuses.** -/
theorem prepareGuestSpawnM_error {m : Type → Type} [Monad m]
    (throwError : String → m Bool) (cfg : JailConfig) (command : String)
    (args : List String) (workdir : String) (r : JailRefusal)
    (h : planGuestSpawnFor cfg command args workdir = .error r) :
    prepareGuestSpawnM throwError cfg command args workdir = throwError (JailRefusal.message r) := by
  simp [prepareGuestSpawnM, h]

/-- **`cloudConfigOfEnv` returns `none` when `LUNG_MICROVM_ID` is absent.** -/
theorem cloudConfigOfEnv_none (imageDigest user wallSecStr : Option String)
    (nestedBwrap hasPushToken hasRootSecrets : Bool) :
    cloudConfigOfEnv none imageDigest user wallSecStr nestedBwrap hasPushToken hasRootSecrets = none := rfl

/-- **`cloudConfigOfEnv` returns `none` when `LUNG_MICROVM_ID` is empty.** -/
theorem cloudConfigOfEnv_empty (imageDigest user wallSecStr : Option String)
    (nestedBwrap hasPushToken hasRootSecrets : Bool) :
    cloudConfigOfEnv (some "") imageDigest user wallSecStr nestedBwrap hasPushToken hasRootSecrets = none := rfl

/-- **`cloudConfigOfEnv` constructs a `.cloud` config preserving `vmId` and flags when `vmId` is non-empty.** -/
theorem cloudConfigOfEnv_some (id : String) (hid : id.isEmpty = false)
    (imageDigest user wallSecStr : Option String)
    (nestedBwrap hasPushToken hasRootSecrets : Bool) :
    cloudConfigOfEnv (some id) imageDigest user wallSecStr nestedBwrap hasPushToken hasRootSecrets =
      some (.cloud
        { vmId := id
        , imageDigest := imageDigest.getD ""
        , unprivilegedUser := user.getD ""
        , nestedBwrap := nestedBwrap
        , hasPushToken := hasPushToken
        , hasRootSecrets := hasRootSecrets
        , wallSeconds := (wallSecStr.bind String.toNat?).getD 0 }) := by
  simp [cloudConfigOfEnv, hid]

/-- **`nonEmptyEnvM` returns `false` when `getEnv k` returns `none`.** -/
theorem nonEmptyEnvM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) (k : String) (h : getEnv k = pure none) :
    nonEmptyEnvM getEnv k = pure false := by
  simp [nonEmptyEnvM, h]

/-- **`nonEmptyEnvM` returns `!v.isEmpty` when `getEnv k` returns `some v`.** -/
theorem nonEmptyEnvM_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) (k v : String) (h : getEnv k = pure (some v)) :
    nonEmptyEnvM getEnv k = pure (!v.isEmpty) := by
  simp [nonEmptyEnvM, h]

/-- **`cloudConfigFromEnvM` returns `none` when `LUNG_MICROVM_ID` is absent (on `Id`).** -/
theorem cloudConfigFromEnvM_no_vmId (getEnv : String → Option String)
    (h : getEnv "LUNG_MICROVM_ID" = none) :
    cloudConfigFromEnvM (m := Id) getEnv = none := by
  simp only [cloudConfigFromEnvM, h, bind, pure]
  cases getEnv "LUNG_MICROVM_USER" <;> simp [cloudConfigOfEnv]

/-- **`cloudConfigFromEnvM` propagates `GITHUB_TOKEN` into `hasPushToken = true` (on `Id`),
so `validateConfig` refuses it.** -/
theorem cloudConfigFromEnvM_github_token_sets_pushToken (getEnv : String → Option String)
    (vmId tok : String) (hvm : getEnv "LUNG_MICROVM_ID" = some vmId) (hvmNe : vmId.isEmpty = false)
    (htok : getEnv "GITHUB_TOKEN" = some tok) (htokNe : tok.isEmpty = false) :
    ∃ vm, cloudConfigFromEnvM (m := Id) getEnv = some (.cloud vm) ∧ vm.hasPushToken = true := by
  cases hu : getEnv "LUNG_MICROVM_USER" with
  | some u =>
    refine ⟨{ vmId := vmId
              imageDigest := (getEnv "LUNG_IMAGE_DIGEST").getD ""
              unprivilegedUser := u
              nestedBwrap := (getEnv "LUNG_MICROVM_NESTED_BWRAP").isSome
              hasPushToken := true
              hasRootSecrets :=
                (nonEmptyEnvM (m := Id) getEnv "DOPPLER_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "LUNG_ADMIN_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "LUNG_SUPABASE_SERVICE_ROLE_KEY")
              wallSeconds := ((getEnv "LUNG_MICROVM_WALL_SECONDS").bind String.toNat?).getD 0 }, ?_, rfl⟩
    simp [cloudConfigFromEnvM, hvm, hvmNe, hu, nonEmptyEnvM, htok, htokNe, cloudConfigOfEnv,
      bind, pure]
  | none =>
    refine ⟨{ vmId := vmId
              imageDigest := (getEnv "LUNG_IMAGE_DIGEST").getD ""
              unprivilegedUser := (getEnv "USER").getD ""
              nestedBwrap := (getEnv "LUNG_MICROVM_NESTED_BWRAP").isSome
              hasPushToken := true
              hasRootSecrets :=
                (nonEmptyEnvM (m := Id) getEnv "DOPPLER_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "LUNG_ADMIN_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "LUNG_SUPABASE_SERVICE_ROLE_KEY")
              wallSeconds := ((getEnv "LUNG_MICROVM_WALL_SECONDS").bind String.toNat?).getD 0 }, ?_, rfl⟩
    simp [cloudConfigFromEnvM, hvm, hvmNe, hu, nonEmptyEnvM, htok, htokNe, cloudConfigOfEnv,
      bind, pure]

/-- **`cloudConfigFromEnvM` propagates `DOPPLER_TOKEN` into `hasRootSecrets = true` (on `Id`),
so `validateConfig` refuses it.** -/
theorem cloudConfigFromEnvM_doppler_token_sets_rootSecrets (getEnv : String → Option String)
    (vmId tok : String) (hvm : getEnv "LUNG_MICROVM_ID" = some vmId) (hvmNe : vmId.isEmpty = false)
    (htok : getEnv "DOPPLER_TOKEN" = some tok) (htokNe : tok.isEmpty = false) :
    ∃ vm, cloudConfigFromEnvM (m := Id) getEnv = some (.cloud vm) ∧ vm.hasRootSecrets = true := by
  cases hu : getEnv "LUNG_MICROVM_USER" with
  | some u =>
    refine ⟨{ vmId := vmId
              imageDigest := (getEnv "LUNG_IMAGE_DIGEST").getD ""
              unprivilegedUser := u
              nestedBwrap := (getEnv "LUNG_MICROVM_NESTED_BWRAP").isSome
              hasPushToken :=
                (nonEmptyEnvM (m := Id) getEnv "GITHUB_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "GH_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "LUNG_PUSH_TOKEN")
              hasRootSecrets := true
              wallSeconds := ((getEnv "LUNG_MICROVM_WALL_SECONDS").bind String.toNat?).getD 0 }, ?_, rfl⟩
    simp [cloudConfigFromEnvM, hvm, hvmNe, hu, nonEmptyEnvM, htok, htokNe, cloudConfigOfEnv,
      bind, pure]
  | none =>
    refine ⟨{ vmId := vmId
              imageDigest := (getEnv "LUNG_IMAGE_DIGEST").getD ""
              unprivilegedUser := (getEnv "USER").getD ""
              nestedBwrap := (getEnv "LUNG_MICROVM_NESTED_BWRAP").isSome
              hasPushToken :=
                (nonEmptyEnvM (m := Id) getEnv "GITHUB_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "GH_TOKEN") ||
                (nonEmptyEnvM (m := Id) getEnv "LUNG_PUSH_TOKEN")
              hasRootSecrets := true
              wallSeconds := ((getEnv "LUNG_MICROVM_WALL_SECONDS").bind String.toNat?).getD 0 }, ?_, rfl⟩
    simp [cloudConfigFromEnvM, hvm, hvmNe, hu, nonEmptyEnvM, htok, htokNe, cloudConfigOfEnv,
      bind, pure]

/-- **`procSpawnArgs` preserves `cmd`, `args`, and `cwd.map System.FilePath.mk`.** -/
theorem procSpawnArgs_fields (cmd : String) (args : Array String) (cwd : Option String) :
    (procSpawnArgs cmd args cwd).cmd = cmd ∧
    (procSpawnArgs cmd args cwd).args = args ∧
    (procSpawnArgs cmd args cwd).cwd = cwd.map System.FilePath.mk :=
  ⟨rfl, rfl, rfl⟩

/-- **`procOutputOf` preserves `exitCode.toNat`, `stdout`, and `stderr`.** -/
theorem procOutputOf_fields (out : IO.Process.Output) :
    (procOutputOf out).exitCode = out.exitCode.toNat ∧
    (procOutputOf out).stdout = out.stdout ∧
    (procOutputOf out).stderr = out.stderr :=
  ⟨rfl, rfl, rfl⟩

/-- **`procRunnerWithM` maps a `runProc` `.ok out` to `.ok (procOutputOf out)`.** -/
theorem procRunnerWithM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (runProc : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cmd : String) (args : Array String) (cwd : Option String) (out : IO.Process.Output)
    (h : runProc (procSpawnArgs cmd args cwd) = pure (.ok out)) :
    procRunnerWithM runProc cmd args cwd = pure (.ok (procOutputOf out)) := by
  simp [procRunnerWithM, h]

/-- **`procRunnerWithM` maps a `runProc` `.error err` to `.error err`.** -/
theorem procRunnerWithM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (runProc : IO.Process.SpawnArgs → m (Except String IO.Process.Output))
    (cmd : String) (args : Array String) (cwd : Option String) (err : String)
    (h : runProc (procSpawnArgs cmd args cwd) = pure (.error err)) :
    procRunnerWithM runProc cmd args cwd = pure (.error err) := by
  simp [procRunnerWithM, h]

/-- **`ioPort` delegates to `portWithM ioProcRunner`.** -/
theorem ioPort_eq (acfg : AdapterConfig) :
    ioPort acfg = portWithM ioProcRunner acfg := rfl

/-- **`ioPrepareGuestSpawn` delegates to `prepareGuestSpawnM` with `IO.userError`.** -/
theorem ioPrepareGuestSpawn_eq (cfg : JailConfig) (command : String) (args : List String) (workdir : String) :
    ioPrepareGuestSpawn cfg command args workdir =
      prepareGuestSpawnM (fun msg => throw (IO.userError msg)) cfg command args workdir := rfl

/-- **`ioPrepareGuestSpawn` returns the planned `direct` boolean when `planGuestSpawnFor` succeeds.** -/
theorem ioPrepareGuestSpawn_ok (cfg : JailConfig) (command : String) (args : List String) (workdir : String)
    (direct : Bool) (h : planGuestSpawnFor cfg command args workdir = .ok direct) :
    ioPrepareGuestSpawn cfg command args workdir = pure direct := by
  simp [ioPrepareGuestSpawn, prepareGuestSpawnM, h]

/-- **`ioPrepareGuestSpawn` throws `IO.userError (JailRefusal.message r)` when `planGuestSpawnFor` refuses.** -/
theorem ioPrepareGuestSpawn_error (cfg : JailConfig) (command : String) (args : List String) (workdir : String)
    (r : JailRefusal) (h : planGuestSpawnFor cfg command args workdir = .error r) :
    ioPrepareGuestSpawn cfg command args workdir = throw (IO.userError (JailRefusal.message r)) := by
  simp [ioPrepareGuestSpawn, prepareGuestSpawnM, h]

/-- **`ioCloudConfigFromEnv` delegates to `cloudConfigFromEnvM` over `IO.getEnv`.** -/
theorem ioCloudConfigFromEnv_eq :
    ioCloudConfigFromEnv = cloudConfigFromEnvM (m := IO) (fun k => IO.getEnv k) := rfl

/-- **`guestEnvArray` converts `guestEnvList` for `Policy` into an `Array`.** -/
theorem guestEnvArray_eq (p : LungSpec.Jail.Policy) :
    guestEnvArray p = (guestEnvList p.store p.agentsSeen p.pathExtra (LungSpec.Jail.pathValue p)).toArray := rfl

/-- **`guestEnvArray` always sets `PYTHONUNBUFFERED=1`, `LANG=C.UTF-8`, and `LUNG_PY_STORE`.** -/
theorem guestEnvArray_has_core_vars (p : LungSpec.Jail.Policy) :
    ("PYTHONUNBUFFERED", some "1") ∈ (guestEnvArray p).toList ∧
    ("LANG", some "C.UTF-8") ∈ (guestEnvArray p).toList ∧
    ("LUNG_PY_STORE", some p.store) ∈ (guestEnvArray p).toList := by
  simp [guestEnvArray, guestEnvList]
  split <;> simp

/-! ## Non-Vacuity Witnesses -/

private def sampleHostPolicy : HostJailPolicy :=
  { store := "/var/tmp/py-store"
  , workdir := "/var/tmp/worktree-a"
  , systemdSlice := "lung-pool.slice"
  , protect := ["/var/tmp/worktree-a/.land", "/var/tmp/worktree-a/.git"]
  , network := false
  , oauthDir := "/var/tmp/oauth"
  , workReadOnly := false }

private def sampleMicroVm : MicroVmSpec :=
  { vmId := "vm-001"
  , imageDigest := "sha256:abcdef0123456789"
  , unprivilegedUser := "worker"
  , nestedBwrap := false
  , hasPushToken := false
  , hasRootSecrets := false
  , scopedTokenRefs := ["run-token:openrouter", "run-token:r2"]
  , wallSeconds := 1800 }

private def sampleRunReq : JailRunRequest :=
  { command := "/usr/bin/python3"
  , args := ["guest.py"]
  , workdir := "/var/tmp/worktree-a" }

-- Witness: valid host config delegates to HostJailPolicy.
example :
    validateConfig (.host sampleHostPolicy) =
      .ok { backend := .hostBwrap
            processBoundary := "bwrap+systemd"
            unprivileged := true
            homeHidden := true
            networkUnshared := true
            pushTokenPresent := false
            rootSecretsPresent := false
            delegatesToHostPolicy := some sampleHostPolicy
            protectedPaths := ["/var/tmp/worktree-a/.land", "/var/tmp/worktree-a/.git"]
            systemdSlice := some "lung-pool.slice" } := by decide +kernel

-- Witness: valid cloud microVM config succeeds.
example :
    admitRun (.cloud sampleMicroVm) sampleRunReq =
      .ok { backend := .cloudMicroVm
            processBoundary := "firecracker-microvm"
            unprivileged := true
            homeHidden := true
            networkUnshared := false
            pushTokenPresent := false
            rootSecretsPresent := false
            delegatesToHostPolicy := none
            protectedPaths := []
            systemdSlice := none } := by decide +kernel

-- Witness: cloud microVM with push token is refused.
example :
    validateConfig (.cloud { sampleMicroVm with hasPushToken := true }) =
      .error .pushTokenForbiddenInCloudVm := by decide +kernel

-- Witness: cloud microVM with root secrets is refused.
example :
    validateConfig (.cloud { sampleMicroVm with hasRootSecrets := true }) =
      .error .rootSecretsForbiddenInCloudVm := by decide +kernel

-- Witness: cloud microVM running as root is refused.
example :
    validateConfig (.cloud { sampleMicroVm with unprivilegedUser := "root" }) =
      .error .rootUserForbidden := by decide +kernel

-- Witness: host policy missing systemdSlice is refused.
example :
    validateConfig (.host { sampleHostPolicy with systemdSlice := "" }) =
      .error (.emptyField "systemdSlice") := by decide +kernel

-- Witness: cloud microVM without nested bwrap plans direct guest execution.
example :
    planGuestSpawn (.cloud sampleMicroVm) sampleRunReq = .ok true := by decide +kernel

-- Witness: cloud microVM with nested bwrap plans bwrap execution.
example :
    planGuestSpawn (.cloud { sampleMicroVm with nestedBwrap := true }) sampleRunReq = .ok false := by decide +kernel

-- Witness: host config never plans direct guest execution.
example :
    planGuestSpawn (.host sampleHostPolicy) sampleRunReq = .ok false := by decide +kernel

-- Witness: hostRunCmd builds systemd-run with slice and bwrap.
example :
    (hostRunCmd {} sampleHostPolicy sampleRunReq).1 = "systemd-run" ∧
    "--slice=lung-pool.slice" ∈ (hostRunCmd {} sampleHostPolicy sampleRunReq).2.toList := by
  decide +kernel

-- Witness: cloudRunCmd builds cloud-vm-exec with nested-bwrap when requested.
example :
    "--nested-bwrap" ∈
      (cloudRunCmd {} { sampleMicroVm with nestedBwrap := true } sampleRunReq).2.toList := by
  decide +kernel

-- Witness: teardownCmd dispatches per backend.
example :
    teardownCmd {} (.host sampleHostPolicy) = ("systemctl", #["--user", "reset-failed", "lung-pool.slice"]) ∧
    teardownCmd {} (.cloud sampleMicroVm) = ("cloud-vm-exec", #["teardown", "--vm-id", "vm-001"]) := by
  decide +kernel


-- Witness: runCmdWithM maps runner errors and non-zero exits accurately.
example :
    runCmdWithM (m := Id) (fun _ _ _ => .error "no bwrap") "bwrap" #[] none =
      .error (.backendUnavailable "no bwrap") := rfl

example :
    runCmdWithM (m := Id) (fun _ _ _ => .ok { exitCode := 2, stdout := "a", stderr := "b" }) "bwrap" #[] none =
      .ok { exitCode := 2, stdout := "a", stderr := "b", teardownClean := false } := rfl

-- Witness: portWithM refuses invalid config without invoking runner, and runs valid cloud config.
example :
    (portWithM (m := Id) (fun _ _ _ => .ok { exitCode := 0, stdout := "", stderr := "" }) {}).run
      (.cloud { sampleMicroVm with hasPushToken := true }) sampleRunReq =
      .error .pushTokenForbiddenInCloudVm := rfl

example :
    (portWithM (m := Id) (fun _ _ _ => .ok { exitCode := 0, stdout := "ok", stderr := "" }) {}).run
      (.cloud sampleMicroVm) sampleRunReq =
      .ok { exitCode := 0, stdout := "ok", stderr := "", teardownClean := true } := rfl

-- Witness: prepareGuestSpawnM returns true for direct cloud microVM and invokes throwError on refusal.
example :
    prepareGuestSpawnM (m := Except String) Except.error
      (.cloud sampleMicroVm) "/usr/bin/python3" ["guest.py"] "/var/tmp/worktree-a" =
      .ok true := rfl

example :
    prepareGuestSpawnM (m := Except String) Except.error
      (.cloud { sampleMicroVm with unprivilegedUser := "root" }) "/usr/bin/python3" ["guest.py"] "/var/tmp/worktree-a" =
      .error "root user is forbidden in cloud microVM" := rfl

-- Witness: cloudConfigFromEnvM returns none when LUNG_MICROVM_ID is absent, and flags push tokens fail-closed.
example :
    cloudConfigFromEnvM (m := Id) (fun _ => none) = none := rfl

example :
    (cloudConfigFromEnvM (m := Id) fun k =>
      match k with
      | "LUNG_MICROVM_ID" => some "vm-001"
      | "LUNG_IMAGE_DIGEST" => some "sha256:abc"
      | "USER" => some "worker"
      | "LUNG_MICROVM_WALL_SECONDS" => some "900"
      | "GITHUB_TOKEN" => some "ghp_secret"
      | _ => none).bind (fun cfg => match validateConfig cfg with | .error r => some r | .ok _ => none) =
      some .pushTokenForbiddenInCloudVm := by decide +kernel

-- Witness: procRunnerWithM maps IO.Process.Output and runner errors accurately.
example :
    procRunnerWithM (m := Id) (fun _ => .ok { exitCode := 0, stdout := "hi", stderr := "" }) "echo" #["hi"] none =
      .ok { exitCode := 0, stdout := "hi", stderr := "" } := rfl

example :
    procRunnerWithM (m := Id) (fun _ => .error "enoent") "bad" #[] none =
      .error "enoent" := rfl

-- Witness: ioPort, ioPrepareGuestSpawn, ioCloudConfigFromEnv, and guestEnvArray equations hold.
example :
    ioPort {} = portWithM ioProcRunner {} ∧
    ioCloudConfigFromEnv = cloudConfigFromEnvM (m := IO) (fun k => IO.getEnv k) ∧
    ioPrepareGuestSpawn (.cloud sampleMicroVm) "/usr/bin/python3" ["guest.py"] "/var/tmp/worktree-a" =
      pure true ∧
    ("PYTHONUNBUFFERED", some "1") ∈ (guestEnvArray { store := "/s", workdir := "/w" }).toList :=
  ⟨ioPort_eq {}, ioCloudConfigFromEnv_eq,
   ioPrepareGuestSpawn_ok (.cloud sampleMicroVm) "/usr/bin/python3" ["guest.py"] "/var/tmp/worktree-a" true rfl,
   (guestEnvArray_has_core_vars { store := "/s", workdir := "/w" }).1⟩

end LungSpec.JailPort
