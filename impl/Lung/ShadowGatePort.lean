import LeanJson.Compat
import LungSpec.ShadowGate
import LungSpec.QueueCli
import Lung.PoolQueue

/-! # Lung.ShadowGatePort: thin Postgres/pgmq I/O port for `ShadowGate.SelfTriggerMessage` delivery (I-20), **unwired**

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) delivering
`LungSpec.ShadowGate.SelfTriggerMessage` payloads to a `pgmq` inbox via `lung.send`:
* `enqueueSelfTriggerSql`: parameterised `select lung.send(:'q', :'id', :'body'::jsonb, :'delay'::int)`
  query using `-v` variables (never spliced into SQL). `lung.send` enforces `idempotency_key`
  deduplication in `lung.sent (q, id)` and returns `msg_id` on first enqueue or `NULL` on duplicate.
* `sendTrigger`: sends a `SelfTriggerMessage` to `targetQueue` and returns `DeliveryResult`
  (`.enqueued msgId` or `.deduplicated`).
* `sendTrigger?`: sends `some msg` or returns `.skipped` on `none` without touching Postgres.
* `evaluateAndSend`: composes `LungSpec.ShadowGate.evaluateGate` and `buildTrigger?` with
  `sendTrigger?`.
* `selfTest`: offline conformance suite against a fake `psql` boundary script.

Unwired (`PoolQueue.lean`, `Steward.lean`, and `Lung.lean` do not import this module yet; wiring
follows in a later wave per decision 0081). Decides nothing: all gate evaluation, futility
detection, card construction, and JSON encoding live in `LungSpec.ShadowGate`.
-/

namespace Lung.ShadowGatePort

open LeanJson.Compat Lung.PoolQueue LungSpec.ShadowGate

/-- Result of attempting to deliver a `ShadowGate.SelfTriggerMessage` to `pgmq`. -/
inductive DeliveryResult where
  /-- First delivery: `lung.send` enqueued the message and returned `msg_id`. -/
  | enqueued (msgId : Nat)
  /-- Duplicate `idempotency_key`: `lung.send` suppressed the duplicate (`NULL`). -/
  | deduplicated
  /-- No trigger was built (`none`): nothing sent to Postgres. -/
  | skipped
  deriving DecidableEq, Repr

/-- Parameterised `psql` query invoking `lung.send` with `-v` variables (`q`, `id`, `body`, `delay`). -/
def enqueueSelfTriggerSql : String :=
  "select lung.send(:'q', :'id', :'body'::jsonb, :'delay'::int)"

/-- `-v` variable bindings for `enqueueSelfTriggerSql`. -/
def sendTriggerVars (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat := 0) :
    List (String × String) :=
  [ ("q", targetQueue)
  , ("id", msg.idempotencyKey)
  , ("body", msg.toJson.compress)
  , ("delay", toString delay)
  ]

private def deliveryOfOpt : Option Nat → DeliveryResult
  | some msgId => .enqueued msgId
  | none => .deduplicated

/-- Deliver a `SelfTriggerMessage` to `targetQueue` via `lung.send` with `idempotency_key` dedup. -/
def sendTrigger (c : Conn) (targetQueue : String) (msg : SelfTriggerMessage) (delay : Nat := 0) :
    IO (Except Err DeliveryResult) := do
  match ← run c enqueueSelfTriggerSql (sendTriggerVars targetQueue msg delay) with
  | .error e => pure (.error e)
  | .ok out =>
    match (LungSpec.QueueCli.readMsg out).mapError LungSpec.QueueCli.Err.refused with
    | .error e => pure (.error e)
    | .ok msgId? => pure (.ok (deliveryOfOpt msgId?))

/-- Deliver `some msg` via `sendTrigger`, or return `.skipped` on `none` without invoking `psql`. -/
def sendTrigger? (c : Conn) (targetQueue : String) (msg? : Option SelfTriggerMessage)
    (delay : Nat := 0) : IO (Except Err DeliveryResult) :=
  match msg? with
  | none => pure (.ok .skipped)
  | some msg => sendTrigger c targetQueue msg delay

/-- Evaluate a `ShadowGate` and deliver its `SelfTriggerMessage` when the verdict is decisive. -/
def evaluateAndSend (c : Conn) (targetQueue selfIdentity : String)
    (gateSpec : ShadowGateSpec) (floors : GateFloors) (metrics : GateMetrics)
    (delay : Nat := 0) : IO (Except Err (Except Refusal (GateVerdict × DeliveryResult))) := do
  match evaluateGate floors metrics with
  | .error r => pure (.ok (.error r))
  | .ok v =>
    match ← sendTrigger? c targetQueue (buildTrigger? selfIdentity gateSpec floors metrics v) delay with
    | .error e => pure (.error e)
    | .ok res => pure (.ok (.ok (v, res)))

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withFakePsql {α : Type} (out err : String) (code : Nat) (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/shadow-gate-port-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/out" out
  IO.FS.writeFile s!"{dir}/err" err
  IO.FS.writeFile s!"{dir}/psql"
    s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat > {dir}/stdin\ncat {dir}/out\ncat {dir}/err >&2\nexit {code}\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

private def testSpec : ShadowGateSpec :=
  { gateId := "judge-progress"
  , triggerKind := "judgeShadowDecisive"
  , recordTypes := "round + end"
  , promoteAction := "Promote shadow decisionOf"
  , deleteAction := "Delete JudgeShadow"
  , promoteConsequence := "Shadow becomes primary; off-path keys deleted."
  , deleteConsequence := "Shadow path removed; baseline judge unchanged." }

private def testFloors : GateFloors :=
  { minSamples := 20, minCyclesForUncollected := 5, silenceDefault := .wait, reminderSchedule := "owner-cadence" }

private def testPromoteMetrics : GateMetrics :=
  { totalSamples := 25, disagreements := 4, shadowRecords := 25, enabledCycles := 5
  , safetyViolations := 0, qualityMet := true, underperforms := false
  , baselineSummary := "wrong=2, right=18", shadowSummary := "wrong=1, right=20"
  , evidenceRefs := ["ev-round-1", "ev-end-25"] }

private def testContinueMetrics : GateMetrics :=
  { testPromoteMetrics with totalSamples := 5, shadowRecords := 5, enabledCycles := 2 }

/-- Offline conformance suite for `Lung.ShadowGatePort` against a fake `psql` boundary. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[shadow-gate-port] {m}"
    badR.modify (· + 1)

  let msgOpt := buildTrigger? "steward:proj" testSpec testFloors testPromoteMetrics .decisive_promote
  let msg ← match msgOpt with
    | some m => pure m
    | none =>
      note "expected decisive sample to build a SelfTriggerMessage"
      return 1

  -- 1. First delivery enqueues via lung.send with parameterised -v variables
  withFakePsql "42\n" "" 0 fun c d => do
    match ← sendTrigger c "inbox_steward_proj" msg 0 with
    | .ok (.enqueued 42) =>
      let args ← IO.FS.readFile s!"{d}/args"
      let sql ← IO.FS.readFile s!"{d}/stdin"
      unless hasSub sql "select lung.send(:'q', :'id', :'body'::jsonb, :'delay'::int)" do
        note s!"unexpected SQL: {sql}"
      unless hasSub args "q=inbox_steward_proj" && hasSub args s!"id={msg.idempotencyKey}" && hasSub args "delay=0" do
        note s!"missing expected -v args: {args}"
      unless hasSub args "\"trigger_kind\":\"judgeShadowDecisive\"" && hasSub args "\"gate_id\":\"judge-progress\"" do
        note s!"missing expected JSON payload in body arg: {args}"
    | .ok other => note s!"expected enqueued 42, got {repr other}"
    | .error e => note s!"sendTrigger failed: {e.message}"

  -- 2. Duplicate idempotency_key (empty stdout from lung.send NULL) -> deduplicated
  withFakePsql "" "" 0 fun c _ => do
    match ← sendTrigger c "inbox_steward_proj" msg 0 with
    | .ok .deduplicated => pure ()
    | .ok other => note s!"expected deduplicated, got {repr other}"
    | .error e => note s!"dedup sendTrigger failed: {e.message}"

  -- 3. sendTrigger? none -> skipped without touching psql
  withFakePsql "99\n" "" 0 fun c d => do
    match ← sendTrigger? c "inbox_steward_proj" none 0 with
    | .ok .skipped =>
      if ← System.FilePath.pathExists s!"{d}/stdin" then
        note "sendTrigger? none invoked psql"
    | .ok other => note s!"expected skipped, got {repr other}"
    | .error e => note s!"sendTrigger? none failed: {e.message}"

  -- 4. evaluateAndSend: decisive -> enqueued; continue_sampling -> skipped; zeroFloor -> error .zeroFloor
  withFakePsql "77\n" "" 0 fun c _ => do
    match ← evaluateAndSend c "inbox_steward_proj" "steward:proj" testSpec testFloors testPromoteMetrics with
    | .ok (.ok (.decisive_promote, .enqueued 77)) => pure ()
    | other => note s!"evaluateAndSend decisive mismatch: {repr other}"

  withFakePsql "77\n" "" 0 fun c d => do
    match ← evaluateAndSend c "inbox_steward_proj" "steward:proj" testSpec testFloors testContinueMetrics with
    | .ok (.ok (.continue_sampling, .skipped)) =>
      if ← System.FilePath.pathExists s!"{d}/stdin" then
        note "evaluateAndSend continue_sampling invoked psql"
    | other => note s!"evaluateAndSend continue mismatch: {repr other}"

  withFakePsql "77\n" "" 0 fun c d => do
    match ← evaluateAndSend c "inbox_steward_proj" "steward:proj" testSpec { testFloors with minSamples := 0 } testPromoteMetrics with
    | .ok (.error .zeroFloor) =>
      if ← System.FilePath.pathExists s!"{d}/stdin" then
        note "evaluateAndSend zeroFloor invoked psql"
    | other => note s!"evaluateAndSend zeroFloor mismatch: {repr other}"

  -- 5. Unreachable store (exit 2) and refused query (exit 3) fail closed
  withFakePsql "" "connection failed" 2 fun c _ => do
    match ← sendTrigger c "inbox_steward_proj" msg 0 with
    | .error (.unreachable _) => pure ()
    | other => note s!"expected unreachable error, got {repr other}"

  withFakePsql "" "no such queue" 3 fun c _ => do
    match ← sendTrigger c "inbox_steward_proj" msg 0 with
    | .error (.refused _) => pure ()
    | other => note s!"expected refused error, got {repr other}"

  let bad ← badR.get
  if bad == 0 then IO.println "shadow-gate-port conformance: ok"; return 0 else return 1

end Lung.ShadowGatePort
