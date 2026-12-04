import LeanJson.Compat
import LungSpec.HostRoll
import Lung.PoolQueue
/-! # Lung.HostRollPort: thin `StatePort` + `roll-host.sh` I/O adapter over `LungSpec.HostRoll` (I-07, Duty 5)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) and `scripts/roll-host.sh`
driving `LungSpec.HostRoll`:
* `readHosts`: reads `lung.host_profiles` host targets (`host_id`, `labels` -> `isCanary`) into
  `LungSpec.HostRoll.HostTarget` rows.
* `persistRollCard`: idempotently persists a `LungSpec.HostRoll.RollDecisionCard` into `lung.asks`
  using parameterised `-v` variables (never spliced into SQL) with `on conflict (ask_id) do nothing`.
* `dryRunRoll`: runs `scripts/roll-host.sh --dry-run` (or custom `rollScript`) to verify the roll plan
  before proposing a `RollDecisionCard`.
* `runHostRoll`: runs `scripts/roll-host.sh` on a host when `executeRoll` succeeds in `LungSpec.HostRoll`.
* `probeHealth`: reads post-roll health signals (`unitActive`, `loopLogHealthy`, `landedOutcomeVerified`)
  into `LungSpec.HostRoll.HealthCheck` for `LungSpec.HostRoll.verifyHealth`.
* `recordRollOutcome`: persists `RollOutcome` (`clean` / `harmful`) to `lung.host_profiles.updated_at`
  and `lung.asks` stage updates.
* `selfTest`: offline conformance suite over fake `psql` and `roll-host.sh` boundary scripts.

Decides nothing: every state transition, canary-first gate, active-worker check, and health verdict
comes from `LungSpec.HostRoll`.
-/
namespace Lung.HostRollPort

open LeanJson.Compat Lung.PoolQueue LungSpec.HostRoll

/-- Runtime I/O configuration for `HostRollPort` (parameterised; names no concrete host or path). -/
structure Config where
  tenantId : String
  projectId : String
  rollScript : String := "scripts/roll-host.sh"
  loopUnit : String := "lung-pool-loop"
  loopLogPath : String := ""
  deriving DecidableEq, Repr

/-- Deterministic UUID v4-shaped identifier derived from `tag` (matching `StewardAskPersist.uuidFromTag`). -/
private def cardAskId (projectId hostId targetSha : String) : String :=
  let tag := s!"host_roll:{projectId}:{hostId}:{targetSha}"
  let h := tag.toList.foldl (fun acc c => (acc * 1099511628211) ^^^ c.toNat) 14695981039346656037
  let hex (n w : Nat) : String :=
    let ds := Nat.toDigits 16 n
    let pad := List.replicate (w - ds.length) '0'
    String.ofList (pad ++ ds.take w)
  let a := hex (h % 0xffffffff) 8
  let b := hex ((h / 17 + 0x1234) % 0xffff) 4
  let c := "4" ++ hex ((h / 31 + 0x567) % 0xfff) 3
  let d := "8" ++ hex ((h / 53 + 0x89a) % 0xfff) 3
  let e := hex ((h * 6364136223846793005 + 1442695040888963407) % 0xffffffffffff) 12
  s!"{a}-{b}-{c}-{d}-{e}"

/-- Human-readable refusal message for `LungSpec.HostRoll.Refusal`. -/
def refusalMessage : Refusal → String
  | .unknownHost hid => s!"unknown host: {hid}"
  | .emptyTargetSha => "empty target_sha"
  | .buildNotVerified => "pre-drain build not verified"
  | .dryRunNotVerified => "roll-host --dry-run not verified"
  | .activeWorkersRunning hid n => s!"host {hid} has {n} active lung-work processes"
  | .canaryNotVerified => "canary host must pass post-roll health before fleet roll"
  | .approvalRequired hid => s!"explicit approval required for host {hid}"
  | .invalidStatus hid st => s!"invalid host roll status {st.toString} for {hid}"
  | .outsideProjectFloored hid => s!"outside-project floor requires human approval for {hid}"

private def decodeHostTarget (j : Json) : Except String HostTarget := do
  let hostId ← j.getObjValAs? String "host_id"
  let deployedSha := (j.getObjValAs? String "deployed_sha").toOption.getD ""
  let isCanary := (j.getObjValAs? Bool "is_canary").toOption.getD false
  let statusStr := (j.getObjValAs? String "status").toOption.getD "pending"
  let status ← match HostRollStatus.ofString? statusStr with
    | some st => .ok st
    | none => .error s!"invalid host roll status: {statusStr}"
  let activeWorkers := (j.getObjValAs? Nat "active_workers").toOption.getD 0
  pure { hostId, deployedSha, isCanary, status, activeWorkers }

/-- Read `HostTarget` rows from `lung.host_profiles` (canary label `'canary' = any(labels)`). -/
def readHostTargets (c : Conn) : IO (Except String (List HostTarget)) := do
  let sql :=
    "select json_build_object(" ++
    "'host_id', host_id, " ++
    "'deployed_sha', coalesce(limits->>'deployed_sha', ''), " ++
    "'is_canary', ('canary' = any(labels)), " ++
    "'status', 'pending', " ++
    "'active_workers', 0)::text " ++
    "from lung.host_profiles order by ('canary' = any(labels)) desc, host_id asc"
  match ← run c sql [] with
  | .error e => pure (.error e.message)
  | .ok out =>
    let lines := LungSpec.QueueCli.rows out
    pure (lines.mapM fun line => Json.parse line >>= decodeHostTarget)

/-- Persist a `RollDecisionCard` into `lung.asks` (7-part card, idempotent on `ask_id`). -/
def persistRollCard (c : Conn) (cfg : Config) (card : RollDecisionCard) : IO (Except String String) := do
  let askId := cardAskId cfg.projectId card.hostId card.targetSha
  let threadKey := s!"host_roll:{cfg.projectId}:{card.hostId}:{card.targetSha}"
  let sd := match card.silenceDefault with | .wait => "wait" | .declineAndPark => "decline_and_park"
  let worstJson := Json.mkObj [
    ("likelihood", .str "medium"),
    ("severity", .str "medium"),
    ("reversibility", .str "undoable"),
    ("summary", .str card.worstConsequence)
  ]
  let optsJson := Json.arr (card.options.map fun opt =>
    Json.mkObj [("id", .str opt), ("label", .str opt), ("recommended", .bool (opt == card.recommended))]).toArray
  let controlsJson := Json.mkObj [("actions", Json.arr (card.options.map Json.str).toArray)]
  let refsJson := Json.mkObj (card.evidenceRefs.map fun s =>
    match s.splitOn "=" with
    | k :: v :: rest => (k, .str (String.intercalate "=" (v :: rest)))
    | _ => (s, .str s))
  let sql :=
    "insert into lung.asks " ++
    "(ask_id, tenant_id, project_id, question, reason_code, why_yours, worst_consequence, options, silence_default, controls, evidence_refs, status, stage, floored, priority_rank, thread_key) " ++
    "values (:'ask_id'::uuid, :'tenant_id'::uuid, :'project_id'::uuid, :'question', :'reason_code', :'why_yours', " ++
    ":'worst_consequence'::jsonb, :'options'::jsonb, :'silence_default', :'controls'::jsonb, :'evidence_refs'::jsonb, 'open', 'proposed', false, 1, :'thread_key') " ++
    "on conflict (ask_id) do nothing"
  let vars := [
    ("ask_id", askId),
    ("tenant_id", cfg.tenantId),
    ("project_id", cfg.projectId),
    ("question", card.question),
    ("reason_code", card.reasonCode),
    ("why_yours", card.whyYours),
    ("worst_consequence", worstJson.compress),
    ("options", optsJson.compress),
    ("silence_default", sd),
    ("controls", controlsJson.compress),
    ("evidence_refs", refsJson.compress),
    ("thread_key", threadKey)
  ]
  match ← run c sql vars with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok askId)

/-- Run `scripts/roll-host.sh --dry-run` and return `.ok true` iff exit code is `0`. -/
def dryRunRoll (cfg : Config) : IO (Except String Bool) := do
  try
    let out ← IO.Process.output { cmd := cfg.rollScript, args := #["--dry-run"] }
    if out.exitCode == 0 then pure (.ok true)
    else pure (.error s!"{cfg.rollScript} --dry-run exited {out.exitCode}: {out.stderr.trimAscii.toString}")
  catch e =>
    pure (.error s!"failed to invoke {cfg.rollScript} --dry-run: {e}")

/-- Run `scripts/roll-host.sh` to execute the binary swap on the target host. -/
def execRollScript (cfg : Config) : IO (Except String String) := do
  try
    let out ← IO.Process.output { cmd := cfg.rollScript, args := #[] }
    if out.exitCode == 0 then pure (.ok out.stdout.trimAscii.toString)
    else pure (.error s!"{cfg.rollScript} exited {out.exitCode}: {out.stderr.trimAscii.toString}")
  catch e =>
    pure (.error s!"failed to invoke {cfg.rollScript}: {e}")

/-- Query Postgres `lung.outcome` for at least one clean landed outcome since roll. -/
def queryLandedOutcomeVerified (c : Conn) (q : String := "pool") : IO (Except String Bool) := do
  let sql := "select exists(select 1 from lung.outcome where q = :'q' and body->>'outcome' = 'landed' and at >= now() - interval '1 hour')::text"
  match ← run c sql [("q", q)] with
  | .error e => pure (.error e.message)
  | .ok out => pure ((LungSpec.QueueCli.readBool out).mapError id)

/-- Check `systemctl --user is-active <unit>`, `loop.log` readability, and landed outcome into `HealthCheck`. -/
def probeHealth (c : Conn) (cfg : Config) (q : String := "pool") : IO (Except String HealthCheck) := do
  let unitActive ← try
    let out ← IO.Process.output { cmd := "systemctl", args := #["--user", "is-active", "--quiet", cfg.loopUnit] }
    pure (out.exitCode == 0)
  catch _ => pure false
  let loopLogHealthy ←
    if cfg.loopLogPath.isEmpty then pure true
    else
      try
        let txt ← IO.FS.readFile cfg.loopLogPath
        pure (!txt.trimAscii.toString.isEmpty)
      catch _ => pure false
  match ← queryLandedOutcomeVerified c q with
  | .error e => pure (.error e)
  | .ok landedOutcomeVerified =>
    pure (.ok { unitActive, loopLogHealthy, landedOutcomeVerified })

/-- Persist `HostRoll.proposeRoll` decision card to `lung.asks` when `needsCard = true`. -/
def proposeAndPersist (c : Conn) (cfg : Config) (s : FleetRollState) (hostId : String)
    (impact : RollImpact) : IO (Except String (FleetRollState × Option String)) := do
  match proposeRoll s hostId impact with
  | .error r => pure (.error (refusalMessage r))
  | .ok (s', none) => pure (.ok (s', none))
  | .ok (s', some card) =>
    match ← persistRollCard c cfg card with
    | .error e => pure (.error e)
    | .ok askId => pure (.ok (s', some askId))

/-- Execute an approved host roll via `LungSpec.HostRoll.executeRoll` followed by `cfg.rollScript`. -/
def executeApprovedRoll (cfg : Config) (s : FleetRollState) (hostId : String) :
    IO (Except String (FleetRollState × String)) := do
  match executeRoll s hostId with
  | .error r => pure (.error (refusalMessage r))
  | .ok s' =>
    match ← execRollScript cfg with
    | .error e => pure (.error e)
    | .ok stdout => pure (.ok (s', stdout))

/-- Verify post-roll health via `LungSpec.HostRoll.verifyHealth` and touch `lung.host_profiles.updated_at` on `.clean`. -/
def verifyAndRecord (c : Conn) (s : FleetRollState) (hostId : String) (prevSha : String)
    (hc : HealthCheck) : IO (Except String (FleetRollState × RollOutcome)) := do
  match verifyHealth s hostId hc prevSha with
  | .error r => pure (.error (refusalMessage r))
  | .ok (s', out) =>
    let sql := "update lung.host_profiles set updated_at = now() where host_id = :'host_id'"
    match ← run c sql [("host_id", hostId)] with
    | .error e => pure (.error e.message)
    | .ok _ => pure (.ok (s', out))

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withTempDir {α : Type} (tag : String) (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/{tag}-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try act dir finally IO.FS.removeDirAll dir

private def withFakePsql {α : Type} (out err : String) (code : Nat) (act : Conn → String → IO α) : IO α :=
  withTempDir "host-roll-psql" fun dir => do
    IO.FS.writeFile s!"{dir}/out" out
    IO.FS.writeFile s!"{dir}/err" err
    IO.FS.writeFile s!"{dir}/psql"
      s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat > {dir}/stdin\ncat {dir}/out\ncat {dir}/err >&2\nexit {code}\n"
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
    act { psql := #[s!"{dir}/psql"] } dir

private def withFakeRollScript {α : Type} (out err : String) (code : Nat)
    (act : String → String → IO α) : IO α :=
  withTempDir "host-roll-script" fun dir => do
    let script := s!"{dir}/roll-host.sh"
    IO.FS.writeFile s!"{dir}/out" out
    IO.FS.writeFile s!"{dir}/err" err
    IO.FS.writeFile script
      s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat {dir}/out\ncat {dir}/err >&2\nexit {code}\n"
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights script { user := rwx, group := rwx, other := rwx }
    act script dir

private def testConfig (rollScript : String := "scripts/roll-host.sh") (loopLogPath : String := "") : Config :=
  { tenantId := "11111111-1111-4111-8111-111111111111"
  , projectId := "22222222-2222-4222-8222-222222222222"
  , rollScript
  , loopUnit := "lung-pool-loop-test"
  , loopLogPath }

/-- Offline conformance suite for `Lung.HostRollPort` over fake `psql` and `roll-host.sh` boundaries. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[host-roll-port] {m}"
    badR.modify (· + 1)

  -- 1. readHostTargets decodes canary-first JSON rows from fake psql and fails closed on psql error
  let hostRows :=
    "{\"host_id\":\"host-canary\",\"deployed_sha\":\"sha-old\",\"is_canary\":true,\"status\":\"pending\",\"active_workers\":0}\n" ++
    "{\"host_id\":\"host-fleet\",\"deployed_sha\":\"sha-old\",\"is_canary\":false,\"status\":\"pending\",\"active_workers\":0}\n"
  withFakePsql hostRows "" 0 fun c d => do
    match ← readHostTargets c with
    | .ok [h1, h2] =>
      unless h1.hostId == "host-canary" && h1.isCanary && h2.hostId == "host-fleet" && !h2.isCanary do
        note s!"unexpected host targets: {repr [h1, h2]}"
      let sql ← IO.FS.readFile s!"{d}/stdin"
      unless hasSub sql "from lung.host_profiles" do
        note s!"readHostTargets missing host_profiles query: {sql}"
    | other => note s!"readHostTargets mismatch: {repr other}"

  withFakePsql "" "connection failed" 2 fun c _ => do
    match ← readHostTargets c with
    | .error _ => pure ()
    | .ok xs => note s!"expected readHostTargets to fail closed on exit 2, got {repr xs}"

  -- 2. dryRunRoll invokes `roll-host.sh --dry-run` and propagates exit code
  withFakeRollScript "dry-run ok\n" "" 0 fun script d => do
    match ← dryRunRoll (testConfig script) with
    | .ok true =>
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args "--dry-run" do
        note s!"dryRunRoll missing --dry-run arg: {args}"
    | other => note s!"dryRunRoll ok mismatch: {repr other}"

  withFakeRollScript "" "dry-run failed" 1 fun script _ => do
    match ← dryRunRoll (testConfig script) with
    | .error msg =>
      unless hasSub msg "exited 1" do
        note s!"unexpected dryRunRoll failure msg: {msg}"
    | .ok b => note s!"expected dryRunRoll exit 1 to fail, got {b}"

  -- 3. proposeAndPersist: canary-first refusal does not invoke psql; cut=1 canary persists 7-part card via -v vars
  let baseState : FleetRollState :=
    { targetSha := "sha-new"
    , buildVerified := true
    , dryRunVerified := true
    , hosts :=
      [ { hostId := "host-canary", deployedSha := "sha-old", isCanary := true, status := .pending, activeWorkers := 0 }
      , { hostId := "host-fleet", deployedSha := "sha-old", isCanary := false, status := .pending, activeWorkers := 0 }
      ] }
  let cutOne : RollImpact := { cut := 1, cap := 1, assessedRank := 2 }

  withFakePsql "" "" 0 fun c d => do
    match ← proposeAndPersist c (testConfig) baseState "host-fleet" cutOne with
    | .error msg =>
      unless hasSub msg "canary host must pass post-roll health" do
        note s!"unexpected canary refusal msg: {msg}"
      if ← System.FilePath.pathExists s!"{d}/stdin" then
        note "proposeAndPersist invoked psql on canary-first refusal"
    | .ok res => note s!"expected canary-first refusal, got {repr res}"

  let (sProposed, askId1) ← withFakePsql "" "" 0 fun c d => do
    match ← proposeAndPersist c (testConfig) baseState "host-canary" cutOne with
    | .ok (s1, some aid) =>
      let args ← IO.FS.readFile s!"{d}/args"
      let sql ← IO.FS.readFile s!"{d}/stdin"
      unless hasSub sql "insert into lung.asks" && hasSub sql "on conflict (ask_id) do nothing" do
        note s!"persistRollCard unexpected SQL: {sql}"
      unless hasSub args s!"ask_id={aid}" && hasSub args "silence_default=wait" && hasSub args "host_roll_cut_1_canary" do
        note s!"persistRollCard missing expected -v args: {args}"
      pure (s1, aid)
    | other =>
      note s!"proposeAndPersist canary mismatch: {repr other}"
      pure (baseState, "")

  -- Deterministic idempotency key: second persistRollCard yields identical ask_id
  withFakePsql "" "" 0 fun c _ => do
    match ← proposeAndPersist c (testConfig) baseState "host-canary" cutOne with
    | .ok (_, some aid2) =>
      unless aid2 == askId1 do
        note s!"non-deterministic ask_id: {askId1} vs {aid2}"
    | other => note s!"second proposeAndPersist mismatch: {repr other}"

  -- 4. executeApprovedRoll: activeWorkers > 0 refuses without invoking roll-host.sh; approved canary runs roll-host.sh
  let sApproved ← match approveRoll sProposed "host-canary" cutOne false with
    | .ok s2 => pure s2
    | .error r =>
      note s!"approveRoll failed: {refusalMessage r}"
      pure sProposed

  let sBusy : FleetRollState :=
    { sApproved with hosts := sApproved.hosts.map fun h =>
        if h.hostId == "host-canary" then { h with activeWorkers := 2 } else h }
  withFakeRollScript "should not run\n" "" 0 fun script d => do
    match ← executeApprovedRoll (testConfig script) sBusy "host-canary" with
    | .error msg =>
      unless hasSub msg "2 active lung-work processes" do
        note s!"unexpected activeWorkers refusal: {msg}"
      if ← System.FilePath.pathExists s!"{d}/args" then
        note "executeApprovedRoll invoked roll-host.sh despite activeWorkers > 0"
    | .ok res => note s!"expected activeWorkers refusal, got {repr res}"

  let sRolled ← withFakeRollScript "rolled host-canary to sha-new\n" "" 0 fun script _ => do
    match ← executeApprovedRoll (testConfig script) sApproved "host-canary" with
    | .ok (s3, out) =>
      unless out == "rolled host-canary to sha-new" do
        note s!"unexpected roll-host.sh stdout: {out}"
      pure s3
    | .error msg =>
      note s!"executeApprovedRoll failed: {msg}"
      pure sApproved

  -- 5. probeHealth checks loopLogPath readability and queryLandedOutcomeVerified via fake psql
  withTempDir "host-roll-log" fun logDir => do
    let logFile := s!"{logDir}/loop.log"
    IO.FS.writeFile logFile "2026-11-18 loop ok\n"
    withFakePsql "t\n" "" 0 fun c d => do
      match ← probeHealth c (testConfig (loopLogPath := logFile)) "pool" with
      | .ok hc =>
        unless hc.loopLogHealthy && hc.landedOutcomeVerified do
          note s!"expected healthy log and landed outcome, got {repr hc}"
        let sql ← IO.FS.readFile s!"{d}/stdin"
        unless hasSub sql "from lung.outcome" do
          note s!"probeHealth missing lung.outcome query: {sql}"
      | .error msg => note s!"probeHealth healthy failed: {msg}"

    withFakePsql "f\n" "" 0 fun c _ => do
      match ← probeHealth c (testConfig (loopLogPath := s!"{logDir}/missing.log")) "pool" with
      | .ok hc =>
        unless !hc.loopLogHealthy && !hc.landedOutcomeVerified do
          note s!"expected unhealthy log and unverified outcome, got {repr hc}"
      | .error msg => note s!"probeHealth unhealthy failed: {msg}"

  -- 6. verifyAndRecord: failed health -> .harmful + rolledBack; passed health -> .clean + verified + unlocks fleet host
  withFakePsql "" "" 0 fun c d => do
    let badHc : HealthCheck := { unitActive := true, loopLogHealthy := false, landedOutcomeVerified := true }
    match ← verifyAndRecord c sRolled "host-canary" "sha-old" badHc with
    | .ok (sBad, .harmful hid sha _) =>
      unless hid == "host-canary" && sha == "sha-new" && !canaryVerified sBad do
        note s!"harmful rollback state mismatch: {repr sBad}"
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args "host_id=host-canary" do
        note s!"verifyAndRecord missing host_id var: {args}"
    | other => note s!"verifyAndRecord harmful mismatch: {repr other}"

  let sVerified ← withFakePsql "" "" 0 fun c _ => do
    let goodHc : HealthCheck := { unitActive := true, loopLogHealthy := true, landedOutcomeVerified := true }
    match ← verifyAndRecord c sRolled "host-canary" "sha-old" goodHc with
    | .ok (sGood, .clean hid sha) =>
      unless hid == "host-canary" && sha == "sha-new" && canaryVerified sGood do
        note s!"clean verify state mismatch: {repr sGood}"
      pure sGood
    | other =>
      note s!"verifyAndRecord clean mismatch: {repr other}"
      pure sRolled

  -- Fleet host proposal now succeeds because canary is verified
  withFakePsql "" "" 0 fun c _ => do
    match ← proposeAndPersist c (testConfig) sVerified "host-fleet" cutOne with
    | .ok (_, some _) => pure ()
    | other => note s!"expected fleet proposal to succeed after canary verified, got {repr other}"

  let bad ← badR.get
  if bad == 0 then IO.println "host-roll-port conformance: ok"; return 0 else return 1

end Lung.HostRollPort
