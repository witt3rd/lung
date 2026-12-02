import LungSpec.JailPort
import LungSpec.Jail
/-! # `Lung.JailPort`: thin I/O adapter over `LungSpec.JailPort` (I-15 S3, **unwired**)

Thin I/O boundary implementing `LungSpec.JailPort.JailPort IO` over an injectable `ProcRunner`
seam (`cmd -> args -> cwd -> IO (Except String ProcOutput)`):
* **Fail-closed pre-flight (`admitRun` / `validateConfig`)**: every `run` validates both
  `JailConfig` and `JailRunRequest` via `LungSpec.JailPort.admitRun`, and every `teardown`
  validates `JailConfig` via `LungSpec.JailPort.validateConfig`, refusing invalid configs
  (`rootUserForbidden`, `pushTokenForbiddenInCloudVm`, `rootSecretsForbiddenInCloudVm`,
  `zeroWallSeconds`, `emptyField`) before touching the process runner.
* **Host adapter (`JailConfig.host`)**: converts `HostJailPolicy` into `LungSpec.Jail.Policy`,
  builds `bwrap` args via `LungSpec.Jail.argv`, and wraps them in `systemd-run --user --scope`
  with `--slice=<systemdSlice>`.
* **Cloud adapter (`JailConfig.cloud`)**: runs the command inside the configured microVM via
  `cloudExecCmd` (defaulting to a runner seam) as `unprivilegedUser` with `--vm-id`, `--image`,
  and `--wall-seconds`.
* **`selfTest`**: offline conformance suite over a mock `ProcRunner` (auto-registered in `lung-check`).

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: no machine, network address, project, forge, or person is named. -/

namespace Lung.JailPort

open LungSpec.JailPort

/-- Output of an invoked external process at the jail boundary. -/
structure ProcOutput where
  exitCode : Nat
  stdout   : String
  stderr   : String
  deriving DecidableEq, Repr

/-- Injectable process-runner seam (`cmd -> args -> cwd -> IO (Except String ProcOutput)`). -/
abbrev ProcRunner := String → Array String → Option String → IO (Except String ProcOutput)

/-- Default process runner backed by `IO.Process.output`. -/
def ioProcRunner : ProcRunner := fun cmd args cwd => do
  try
    let out ← IO.Process.output { cmd, args, cwd := cwd.map System.FilePath.mk }
    pure (.ok { exitCode := out.exitCode.toNat, stdout := out.stdout, stderr := out.stderr })
  catch e =>
    pure (.error (toString e))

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

/-- Human-readable refusal message for `LungSpec.JailPort.JailRefusal`. -/
abbrev refusalMessage : JailRefusal → String := JailRefusal.message

private def runCmdWith (runner : ProcRunner) (cmd : String) (args : Array String)
    (cwd : Option String) : IO (Except JailRefusal JailRunResult) := do
  match ← runner cmd args cwd with
  | .error err => pure (.error (.backendUnavailable err))
  | .ok out =>
    pure (.ok
      { exitCode := out.exitCode
      , stdout := out.stdout
      , stderr := out.stderr
      , teardownClean := out.exitCode == 0 })

/-- Construct a `LungSpec.JailPort.JailPort IO` over `runner` and `acfg`. -/
def portWith (runner : ProcRunner) (acfg : AdapterConfig := {}) : JailPort IO where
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
      runCmdWith runner cmd args cwd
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

/-- Construct a `LungSpec.JailPort.JailPort IO` over `IO.Process.output`. -/
def port (acfg : AdapterConfig := {}) : JailPort IO :=
  portWith ioProcRunner acfg

/-- Validate a `JailConfig` and `JailRunRequest` for a persistent code-tool guest spawn.
Returns `true` when the guest should run directly inside a cloud microVM without nested `bwrap`,
`false` when `bwrap` should be used, or throws `IO.userError` on a fail-closed `JailRefusal`. -/
def prepareGuestSpawn (cfg : JailConfig) (command : String) (args : List String) (workdir : String) : IO Bool := do
  match planGuestSpawnFor cfg command args workdir with
  | .ok direct => pure direct
  | .error r => throw (IO.userError (refusalMessage r))

/-- Read optional cloud microVM jail configuration from the process environment. -/
def cloudConfigFromEnv : IO (Option JailConfig) := do
  let vmId ← IO.getEnv "LUNG_MICROVM_ID"
  let imageDigest ← IO.getEnv "LUNG_IMAGE_DIGEST"
  let user ← match ← IO.getEnv "LUNG_MICROVM_USER" with
    | some u => pure (some u)
    | none => IO.getEnv "USER"
  let wallSec ← IO.getEnv "LUNG_MICROVM_WALL_SECONDS"
  let nestedBwrap := (← IO.getEnv "LUNG_MICROVM_NESTED_BWRAP").isSome
  let nonEmpty (k : String) : IO Bool := do
    match ← IO.getEnv k with
    | some v => pure (!v.isEmpty)
    | none => pure false
  let hasPushToken := (← nonEmpty "GITHUB_TOKEN") || (← nonEmpty "GH_TOKEN") || (← nonEmpty "LUNG_PUSH_TOKEN")
  let hasRootSecrets := (← nonEmpty "DOPPLER_TOKEN") || (← nonEmpty "LUNG_ADMIN_TOKEN") || (← nonEmpty "LUNG_SUPABASE_SERVICE_ROLE_KEY")
  pure (cloudConfigOfEnv vmId imageDigest user wallSec nestedBwrap hasPushToken hasRootSecrets)

/-- Environment overrides for running `guest.py` directly inside an ephemeral cloud microVM. -/
def guestEnv (p : LungSpec.Jail.Policy) : Array (String × Option String) :=
  (guestEnvList p.store p.agentsSeen p.pathExtra (LungSpec.Jail.pathValue p)).toArray

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Offline conformance suite for `Lung.JailPort` over a mock `ProcRunner`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[jail-port] {m}"
    badR.modify (· + 1)

  let callsR ← IO.mkRef (0 : Nat)
  let lastCallR ← IO.mkRef ("", (#[] : Array String), (none : Option String))
  let nextRespR ← IO.mkRef (Except.ok { exitCode := 0, stdout := "ok", stderr := "" } : Except String ProcOutput)
  let mockRunner : ProcRunner := fun cmd args cwd => do
    callsR.modify (· + 1)
    lastCallR.set (cmd, args, cwd)
    nextRespR.get

  let p := portWith mockRunner { home := "/home/mock" }
  let hostPol : HostJailPolicy :=
    { store := "/var/tmp/store"
    , workdir := "/var/tmp/work"
    , systemdSlice := "lung-pool.slice"
    , protect := ["/var/tmp/work/.land"]
    , network := false
    , oauthDir := "/var/tmp/oauth" }
  let vmSpec : MicroVmSpec :=
    { vmId := "vm-01"
    , imageDigest := "sha256:deadbeef"
    , unprivilegedUser := "worker"
    , nestedBwrap := false
    , hasPushToken := false
    , hasRootSecrets := false
    , scopedTokenRefs := ["run-token:r2"]
    , wallSeconds := 300 }
  let req : JailRunRequest :=
    { command := "/usr/bin/echo"
    , args := ["hello"]
    , workdir := "/var/tmp/work" }

  -- 1. Invalid configs and requests fail pre-flight without touching ProcRunner
  match ← p.run (.cloud { vmSpec with hasPushToken := true }) req with
  | .error .pushTokenForbiddenInCloudVm => pure ()
  | other => note s!"push token expected pushTokenForbiddenInCloudVm, got {repr other}"

  match ← p.run (.cloud { vmSpec with hasRootSecrets := true }) req with
  | .error .rootSecretsForbiddenInCloudVm => pure ()
  | other => note s!"root secrets expected rootSecretsForbiddenInCloudVm, got {repr other}"

  match ← p.run (.cloud { vmSpec with unprivilegedUser := "root" }) req with
  | .error .rootUserForbidden => pure ()
  | other => note s!"root user expected rootUserForbidden, got {repr other}"

  match ← p.run (.cloud { vmSpec with wallSeconds := 0 }) req with
  | .error .zeroWallSeconds => pure ()
  | other => note s!"zero wallSeconds expected zeroWallSeconds, got {repr other}"

  match ← p.run (.host { hostPol with systemdSlice := "" }) req with
  | .error (.emptyField "systemdSlice") => pure ()
  | other => note s!"empty systemdSlice expected emptyField, got {repr other}"

  match ← p.run (.host hostPol) { req with command := "" } with
  | .error (.emptyField "command") => pure ()
  | other => note s!"empty command expected emptyField, got {repr other}"

  match ← p.teardown (.cloud { vmSpec with vmId := "" }) with
  | .error (.emptyField "vmId") => pure ()
  | other => note s!"teardown empty vmId expected emptyField, got {repr other}"

  unless (← callsR.get) == 0 do
    note s!"pre-flight refusals must not invoke ProcRunner (calls={← callsR.get})"

  -- 2. Host run delegates to systemd-run + bwrap with slice, unshare-net, and workdir
  match ← p.run (.host hostPol) req with
  | .ok res =>
    unless res.exitCode == 0 && res.stdout == "ok" && res.teardownClean do
      note s!"unexpected host run result: {repr res}"
    let (cmd, args, cwd) ← lastCallR.get
    let argList := args.toList
    unless cmd == "systemd-run" && cwd == some "/var/tmp/work" do
      note s!"unexpected host cmd/cwd: {cmd} {repr cwd}"
    unless argList.contains "--slice=lung-pool.slice" && argList.contains "bwrap" &&
        argList.contains "--unshare-net" && argList.contains "/var/tmp/work/.land" do
      note s!"host args missing expected jail flags: {repr argList}"
  | .error e => note s!"valid host run failed: {repr e}"

  -- 3. Cloud run invokes cloud-vm-exec with unprivileged user and scoped token refs
  match ← p.run (.cloud vmSpec) req with
  | .ok res =>
    unless res.exitCode == 0 && res.teardownClean do
      note s!"unexpected cloud run result: {repr res}"
    let (cmd, args, cwd) ← lastCallR.get
    let argList := args.toList
    unless cmd == "cloud-vm-exec" && cwd == none do
      note s!"unexpected cloud cmd/cwd: {cmd} {repr cwd}"
    unless argList.contains "vm-01" && argList.contains "worker" &&
        argList.contains "run-token:r2" && argList.contains "300" do
      note s!"cloud args missing expected microVM fields: {repr argList}"
  | .error e => note s!"valid cloud run failed: {repr e}"

  -- 4. Teardown succeeds on exit 0 and fails closed on non-zero or backend error
  match ← p.teardown (.cloud vmSpec) with
  | .ok () => pure ()
  | .error e => note s!"valid cloud teardown failed: {repr e}"

  nextRespR.set (.ok { exitCode := 1, stdout := "", stderr := "busy" })
  match ← p.teardown (.host hostPol) with
  | .error (.executionFailed msg) =>
    unless hasSub msg "busy" do note s!"teardown error missing stderr: {msg}"
  | other => note s!"nonzero teardown expected executionFailed, got {repr other}"

  nextRespR.set (.error "spawn failed")
  match ← p.run (.cloud vmSpec) req with
  | .error (.backendUnavailable msg) =>
    unless hasSub msg "spawn failed" do note s!"backend error missing detail: {msg}"
  | other => note s!"runner error expected backendUnavailable, got {repr other}"

  let bad ← badR.get
  if bad == 0 then IO.println "jail-port conformance: ok"; return 0 else return 1

end Lung.JailPort
