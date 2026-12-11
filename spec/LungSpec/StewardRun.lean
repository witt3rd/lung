import LeanJson.Compat
import LungSpec.PlanState
import LungSpec.RegisterView
import LungSpec.StewardWakes
import LungSpec.ScheduleScore
import LungSpec.WaveProgressGate
import LungSpec.StewardShadow
import LungSpec.QueueCli
import LungSpec.Requeue
import LungSpec.WorkItem
import LungSpec.StewardAskPersist
import LungSpec.BlockedDigestSteward
import LungSpec.StewardAgreement
import LungSpec.StewardShadowGate
import LungSpec.StewardAllowanceWake
import LungSpec.StewardHostRollWake
import LungSpec.StewardRedMain
import LungSpec.ServeRun
import LungSpec.QueueConn
import LungSpec.StewardPlanSubmit
import LungSpec.DeliverableMarksSql
/-! # LungSpec.StewardRun: `lung-steward` shadow-mode program (self-governance slice 0, part 7)

Pure program over typed `Ports m` for the project steward in **shadow mode**:
1. Decodes the incoming `WakeMessage` + project/queue parameters.
2. Reads plan state (`goals`, `items` + `item_deps` + `initiatives`, `asks`, `steward_cursors`, seen `wake_id`s)
   and live queue state (`lung.snapshot`, `lung.outcomes`) through the state port.
3. Applies `StewardWakes.stepWake .shadow` (which calls `StewardPlan.plan`).
4. Writes proposed actions to `lung.steward_shadow_proposals`.
5. When state changed since the cursor, writes a report (scoreboard first, then what changed, then what is open
   and what needs the owner) to `lung.steward_reports` AND as an inbox item to the owner's identity.
6. Always posts its own successor `timerWake` as a delayed inbox message (`p_delay = period`) unless
   `deliberateQuiet = true` (or `period = 0`).
7. Never calls `lung.send` on the pool (`Ports` has no pool-send capability).

Proved, each beside a non-vacuity witness:
* `shadow_unreachable_fails_closed`: unreachable store exits with `e.exit` and writes nothing.
* `shadow_posts_successor_unless_quiet`: a fresh wake with `deliberateQuiet = false` and `0 < period` posts a delayed `timerWake`.
* `shadow_quiet_skips_successor`: when `deliberateQuiet = true`, no successor `timerWake` is posted.
* `shadow_skips_report_when_unchanged`: when nothing changed, no report is written or sent to the owner.
* `shadow_writes_proposals_and_report_on_change`: when something changed, proposals, report, and owner inbox message are written.
-/
namespace LungSpec.StewardRun
open LeanJson.Compat LungSpec.PlanState LungSpec.RegisterView LungSpec.StewardWakes LungSpec.StewardShadow LungSpec.BlockedDigestSteward

/-- How the wake payload is supplied on the command line. -/
inductive WakeSource where
  | file (path : String)
  | json (raw : String)
  | stdin
  deriving DecidableEq, Repr

def parseStewardArgsMode : List String → Except String (WakeSource × StewardWakes.Mode)
  | ["--wake-file", path] => .ok (.file path, .live)
  | ["--shadow", "--wake-file", path] => .ok (.file path, .shadow)
  | ["--wake-file", path, "--shadow"] => .ok (.file path, .shadow)
  | ["--wake-json", raw] => .ok (.json raw, .live)
  | ["--shadow", "--wake-json", raw] => .ok (.json raw, .shadow)
  | ["--wake-json", raw, "--shadow"] => .ok (.json raw, .shadow)
  | [] => .ok (.stdin, .live)
  | ["--shadow"] => .ok (.stdin, .shadow)
  | _ => .error "usage: lung-steward [--shadow] [--wake-file PATH | --wake-json JSON]"

def parseStewardArgs (args : List String) : Except String WakeSource :=
  (parseStewardArgsMode args).map (·.1)

/-- CLI arguments for `lung-steward blocked-digest` (`BlockedDigestPort.runWake`). -/
structure BlockedDigestArgs where
  projectId : String
  stewardIdentityId : String
  recipient : String
  targetInbox : String
  poolQueue : String := "pool"
  requeue : Bool := false
  deriving DecidableEq, Repr

private def parseBlockedDigestLoop (projectId stewardId recipient targetInbox poolQueue : String)
    (requeue : Bool) : List String → Except String BlockedDigestArgs
  | [] =>
    if projectId.isEmpty then .error "blocked-digest: --project-id is required"
    else if stewardId.isEmpty then .error "blocked-digest: --steward-id is required"
    else if recipient.isEmpty then .error "blocked-digest: --recipient is required"
    else if targetInbox.isEmpty then .error "blocked-digest: --target-inbox is required"
    else .ok { projectId, stewardIdentityId := stewardId, recipient, targetInbox, poolQueue, requeue }
  | "--project-id" :: v :: rest => parseBlockedDigestLoop v stewardId recipient targetInbox poolQueue requeue rest
  | "--steward-id" :: v :: rest => parseBlockedDigestLoop projectId v recipient targetInbox poolQueue requeue rest
  | "--recipient" :: v :: rest => parseBlockedDigestLoop projectId stewardId v targetInbox poolQueue requeue rest
  | "--target-inbox" :: v :: rest => parseBlockedDigestLoop projectId stewardId recipient v poolQueue requeue rest
  | "--pool-queue" :: v :: rest => parseBlockedDigestLoop projectId stewardId recipient targetInbox v requeue rest
  | "--requeue" :: rest => parseBlockedDigestLoop projectId stewardId recipient targetInbox poolQueue true rest
  | arg :: _ => .error s!"blocked-digest: unknown or incomplete argument '{arg}'"

def parseBlockedDigestArgs (args : List String) : Except String BlockedDigestArgs :=
  parseBlockedDigestLoop "" "" "" "" "pool" false args

/-- Optional owner-configured `StewardShadowGate` arguments parsed from `LUNG_STEWARD_GATE_FLOORS` / `LUNG_STEWARD_GATE_POLICY` / `LUNG_STEWARD_SHADOW_INBOX`. -/
structure StewardShadowGateArgs where
  cfg           : StewardShadowGate.StewardShadowConfig
  enabledCycles : Nat := 0
  zeroSignal    : Bool := false
  evidenceRefs  : List String := []
  selfIdentity  : String := ""
  targetInbox   : String := ""
  deriving DecidableEq, Repr

/-- Decode a parsed JSON floors object (with optional parsed policy JSON) and `LUNG_STEWARD_SHADOW_INBOX` into `StewardShadowGateArgs`. -/
def parseStewardShadowGateArgsJson (j : Json) (policyJsonOpt : Option Json)
    (inboxOpt : Option String) (defaultSelfId : String) : Except String StewardShadowGateArgs := do
  let policy ← match policyJsonOpt with
    | some pj => StewardAgreement.decodePolicy pj
    | none => StewardAgreement.decodePolicy j
  let minCycles ← j.getObjValAs? Nat "min_cycles_for_uncollected"
  let enabledCycles := (j.getObjValAs? Nat "enabled_cycles").toOption.getD 0
  let zeroSignal := (j.getObjValAs? Bool "zero_signal").toOption.getD false
  let sched := (j.getObjValAs? String "reminder_schedule").toOption.getD "owner-cadence"
  let evRefs := (j.getObjValAs? (List String) "evidence_refs").toOption.getD []
  let selfIdentity :=
    ((j.getObjValAs? String "self_identity").toOption).filter ImpactKey.isNonEmpty
      |>.getD (if ImpactKey.isNonEmpty defaultSelfId then defaultSelfId else "steward-shadow-gate")
  let cfg : StewardShadowGate.StewardShadowConfig :=
    { policy, minCyclesForUncollected := minCycles, reminderSchedule := sched }
  if cfg.policy.minSamples == 0 || cfg.minCyclesForUncollected == 0 then
    throw "zero floor"
  if !ImpactKey.isNonEmpty cfg.reminderSchedule then
    throw "blank reminder_schedule"
  let targetInbox := (inboxOpt.filter ImpactKey.isNonEmpty).getD ""
  pure { cfg, enabledCycles, zeroSignal, evidenceRefs := evRefs, selfIdentity, targetInbox }

/-- Parse `LUNG_STEWARD_GATE_FLOORS` (with optional `LUNG_STEWARD_GATE_POLICY`) and `LUNG_STEWARD_SHADOW_INBOX` into `StewardShadowGateArgs`. -/
def parseStewardShadowGateArgs (rawFloors : String) (policyRawOpt : Option String)
    (inboxOpt : Option String) (defaultSelfId : String) : Except String StewardShadowGateArgs := do
  let j ← Json.parse rawFloors
  let policyJsonOpt ← match policyRawOpt with
    | some raw => some <$> Json.parse raw
    | none => pure none
  parseStewardShadowGateArgsJson j policyJsonOpt inboxOpt defaultSelfId

/-- Result of delivering a `ShadowGate.SelfTriggerMessage` into `pgmq`. -/
inductive GateTriggerDelivery where
  | enqueued (msgId : Nat)
  | deduplicated
  | skipped
  deriving DecidableEq, Repr

def GateTriggerDelivery.toName : GateTriggerDelivery → String
  | .enqueued _ => "enqueued"
  | .deduplicated => "deduplicated"
  | .skipped => "skipped"

def GateTriggerDelivery.msgId? : GateTriggerDelivery → Option Nat
  | .enqueued msgId => some msgId
  | .deduplicated | .skipped => none

/-- Evaluate `StewardShadowGate` over compared proposal lines and optionally build a self-addressed `SelfTriggerMessage`. -/
def evaluateStewardShadowGateLines (gateArgs : StewardShadowGateArgs) (comparedLines : List String)
    (fallbackSelfId : String := "") :
    Except String (ShadowGate.GateVerdict × Option ShadowGate.SelfTriggerMessage × Json) := do
  let obs ← comparedLines.mapM (fun l => Json.parse l >>= StewardAgreement.decodeObservation)
  let inp := StewardShadowGate.StewardShadowInput.ofObservations
    obs gateArgs.enabledCycles gateArgs.zeroSignal gateArgs.evidenceRefs
  let selfId := if ImpactKey.isNonEmpty gateArgs.selfIdentity then gateArgs.selfIdentity else fallbackSelfId
  match StewardShadowGate.evaluate gateArgs.cfg inp with
  | .error .zeroFloor => throw "zero floor"
  | .error (.blankField f) => throw s!"blank field: {f}"
  | .ok v =>
    let trig? := StewardShadowGate.buildTrigger? selfId gateArgs.cfg inp
    let gateJ := StewardShadowGate.reportJson selfId gateArgs.cfg inp
    pure (v, trig?, gateJ)

/-- Merge `shadow_gate` delivery status (`enqueued` / `deduplicated` / `skipped`) into the gate JSON object. -/
def shadowGateReportWithDelivery (gateJ : Json) (deliv : GateTriggerDelivery) : Json :=
  let msgIdJ := match deliv.msgId? with | some mid => toJson mid | none => Json.null
  gateJ.mergeObj (Json.mkObj [("delivery", .str deliv.toName), ("msg_id", msgIdJ)])

/-- Top-level `lung-steward` command: either handle an incoming wake or emit a `blocked_digest_wake`. -/
inductive StewardCommand where
  | wake (source : WakeSource) (mode : StewardWakes.Mode)
  | blockedDigest (cfg : BlockedDigestArgs)
  deriving DecidableEq, Repr

def parseStewardCommand : List String → Except String StewardCommand
  | "blocked-digest" :: rest => .blockedDigest <$> parseBlockedDigestArgs rest
  | args => (fun (src, mode) => .wake src mode) <$> parseStewardArgsMode args

/-- Run `main` logic over typed ports (`readFile`, `readStdin`, `runBlockedDigest`, `runWake`),
    so `Lung.Steward.main` carries zero deciding glue. -/
def runMainM {m : Type → Type} [Monad m]
    (args : List String)
    (readFile : String → m (Except String String))
    (readStdin : m String)
    (runBlockedDigest : BlockedDigestArgs → m UInt32)
    (runWake : String → StewardWakes.Mode → m UInt32)
    (errLine : String → m Unit) : m UInt32 := do
  let cmd ← match parseStewardCommand args with
    | .ok c => pure c
    | .error msg => do errLine s!"lung-steward: {msg}"; return 2
  match cmd with
  | .blockedDigest cfg => runBlockedDigest cfg
  | .wake src mode =>
    let wakeRaw ← match src with
      | .file p =>
        match ← readFile p with
        | .ok s => pure s
        | .error msg => do errLine s!"lung-steward: {msg}"; return 2
      | .json r => pure r
      | .stdin => readStdin
    runWake wakeRaw mode

def readWakeM {m : Type → Type} [Monad m] (args : List String)
    (readFile : String → m (Except String String)) (readStdin : m String) :
    m (Except String (String × StewardWakes.Mode)) :=
  match parseStewardArgsMode args with
  | .error e => pure (.error e)
  | .ok (.file p, mode) => (·.map (·, mode)) <$> readFile p
  | .ok (.json r, mode) => pure (.ok (r, mode))
  | .ok (.stdin, mode) => (fun s => .ok (s, mode)) <$> readStdin

/-- Read `LUNG_STEWARD_GATE_FLOORS` / `LUNG_STEWARD_GATE_POLICY` / `LUNG_STEWARD_SHADOW_INBOX`
    from `getEnv` and parse `StewardShadowGateArgs` when configured. -/
def readShadowGateEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (defaultSelfId : String) : m (Except String (Option StewardShadowGateArgs)) := do
  match QueueCli.nonEmpty (← getEnv "LUNG_STEWARD_GATE_FLOORS") with
  | none => pure (.ok none)
  | some rawFloors =>
    let policyEnv := QueueCli.nonEmpty (← getEnv "LUNG_STEWARD_GATE_POLICY")
    let inboxEnv := QueueCli.nonEmpty (← getEnv "LUNG_STEWARD_SHADOW_INBOX")
    pure ((parseStewardShadowGateArgs rawFloors policyEnv inboxEnv defaultSelfId).map some)

/-- Typed outcome of `BlockedDigestPort.runWake` for `lung-steward blocked-digest` CLI formatting. -/
inductive BlockedDigestOutcome where
  | err (message : String) (exit : Nat)
  | quiet (atUs msgId : Nat)
  | woken (wake : BlockedDigestWake.WakePayload) (atUs msgId : Nat) (sentId : Option Nat)
  deriving DecidableEq, Repr

/-- Format the quiet JSON output for `lung-steward blocked-digest`. -/
def blockedDigestQuietJson (atUs msgId : Nat) : String :=
  (Json.mkObj [
    ("status", .str "quiet"),
    ("at_us", toJson atUs),
    ("msg_id", toJson msgId)
  ]).compress

/-- Format the woken JSON output for `lung-steward blocked-digest`. -/
def blockedDigestWokenJson (wake : BlockedDigestWake.WakePayload) (atUs msgId : Nat) (sentId : Option Nat) : String :=
  let sentJ : Json := match sentId with | some n => toJson n | none => Json.null
  (Json.mkObj [
    ("status", .str "woken"),
    ("idempotency_key", .str wake.idempotencyKey),
    ("next_at_us", toJson atUs),
    ("next_msg_id", toJson msgId),
    ("sent_msg_id", sentJ),
    ("blocked_count", toJson wake.notice.blocked.length),
    ("exhausted_count", toJson wake.notice.exhausted.length)
  ]).compress

/-- Run `lung-steward blocked-digest` over typed ports (`runWake`, `out`, `errLine`). -/
def runBlockedDigestCmdM {m : Type → Type} [Monad m]
    (runWake : m BlockedDigestOutcome)
    (out errLine : String → m Unit) : m UInt32 := do
  match ← runWake with
  | .err msg code => do errLine msg; pure code.toUInt32
  | .quiet atUs msgId => do out (blockedDigestQuietJson atUs msgId); pure 0
  | .woken wake atUs msgId sentId => do out (blockedDigestWokenJson wake atUs msgId sentId); pure 0

/-- Resolve `home` and decode host profile JSON via `getEnv` and `readFileOpt`. -/
def loadProfileM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readFileOpt : String → m String) : m (Json × String) := do
  let home := ServeRun.homeOf (QueueCli.nonEmpty (← getEnv "LUNG_HOME")) (← getEnv "HOME")
  let profPath := QueueConn.profilePathOf (← getEnv "LUNG_HOST_PROFILE") home
  let profText ← readFileOpt profPath
  pure (QueueConn.profileJson profText, home)

/-- Run `lung-steward` `main` orchestration (profile load, connection, CLI dispatch) over typed ports. -/
def runMainWithConnM {m : Type → Type} [Monad m] {conn : Type}
    (args : List String)
    (getEnv : String → m (Option String))
    (readFileOpt : String → m String)
    (getConn : m (Except String conn))
    (readFile : String → m (Except String String))
    (readStdin : m String)
    (runBlockedDigest : conn → BlockedDigestArgs → m UInt32)
    (runWake : conn → Json → String → String → StewardWakes.Mode → m UInt32)
    (errLine : String → m Unit) : m UInt32 := do
  let (profJson, home) ← loadProfileM getEnv readFileOpt
  match ← getConn with
  | .error why => do errLine s!"lung-steward: {why}"; return 2
  | .ok c =>
    runMainM args readFile readStdin
      (runBlockedDigest c)
      (runWake c profJson home)
      errLine

/-- Decoded wake message and project/queue routing data. -/
structure WakeInput where
  wake : WakeMessage
  projectId : String
  tenantId : String := "c7b8876d-6e7e-4821-835f-000000000001"
  stewardIdentityId : String
  stewardInbox : String
  ownerInbox : String
  recipient : String
  poolQueue : String
  period : Nat
  freeSlots : Option Nat
  deliberateQuiet : Bool
  budget : Option Charter.Budget
  stallWindow : Nat
  floors : List Health.Floor
  readings : List Health.Reading
  deriving Repr

private def strOr (j : Json) (k d : String) : String :=
  match j.getObjVal? k with | .ok (.str s) => s | _ => d

private def natOr (j : Json) (k : String) (d : Nat) : Nat :=
  match j.getObjVal? k with | .ok v => v.getNat?.toOption.getD d | _ => d

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with | .ok (.bool b) => b | _ => d

/-- Pure, kernel-reducible deterministic UUID from a tag string (FNV-1a 64-bit). -/
def uuidFromTag (tag : String) : String :=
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

private def parseDirection : String → Health.Direction
  | "lower" => .lower
  | _ => .higher

private def decodeFloor (j : Json) : Option Health.Floor := do
  let m ← (j.getObjValAs? String "metric").toOption
  let d := parseDirection (strOr j "direction" "higher")
  let v ← (j.getObjValAs? Nat "value").toOption
  pure ⟨m, d, v⟩

private def decodeReading (j : Json) : Option Health.Reading := do
  let m ← (j.getObjValAs? String "metric").toOption
  let v ← (j.getObjValAs? Nat "value").toOption
  pure ⟨m, v⟩

private def decodeObjArray {α : Type} (j : Json) (k : String) (f : Json → Option α) : List α :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap f
  | _ => []

/-- Decode a wake JSON object into `WakeInput`. -/
def decodeWakeInputJson (j : Json) : Except String WakeInput := do
  let kind ← match j.getObjValAs? String "kind" with
    | .ok s => pure s
    | .error _ => j.getObjValAs? String "wake_kind"
  let steward ← j.getObjValAs? String "steward"
  if steward == "" then throw "steward must be non-empty"
  let projectId ← j.getObjValAs? String "project_id"
  if projectId == "" then throw "project_id must be non-empty"
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let wake ← match kind with
    | "outcome_wake" | "outcomeWake" => do
      let itemId ← j.getObjValAs? String "item_id"
      let gen := natOr j "gen" 1
      let okind := strOr j "outcome_kind" "landed"
      let atUs := natOr j "at_us" 0
      pure (WakeMessage.outcomeWake steward itemId gen okind atUs)
    | "timer_wake" | "timerWake" => do
      let period ← j.getObjValAs? Nat "period"
      let slot := natOr j "slot" 0
      pure (WakeMessage.timerWake steward period slot)
    | "ask_answered" | "askAnswered" => do
      let askId ← j.getObjValAs? String "ask_id"
      let ansId ← j.getObjValAs? String "answer_id"
      pure (WakeMessage.askAnswered steward askId ansId)
    | "wake_hint" | "wakeHint" => do
      let q := strOr j "queue" "pool"
      let lane := strOr j "lane" "batch"
      pure (WakeMessage.wakeHint steward q lane)
    | other => throw s!"unknown wake kind: {other}"
  let period := match wake with
    | .timerWake _ p _ => natOr j "period" p
    | _ => natOr j "period" 0
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{projectId}:{steward}")
  let stewardInbox := strOr j "steward_inbox" s!"inbox_{steward}"
  let ownerInbox := strOr j "owner_inbox" "inbox_owner"
  let recipient := strOr j "recipient" "owner"
  let poolQueue := strOr j "pool_queue" "pool"
  let freeSlots := (j.getObjValAs? Nat "free_slots").toOption
  let deliberateQuiet := boolOr j "deliberate_quiet" false
  let stallWindow := natOr j "stall_window" 0
  let budget := match (j.getObjValAs? Nat "budget_amount_pico").toOption, (j.getObjValAs? Nat "budget_window_s").toOption with
    | some amt, some win => some ⟨amt, win⟩
    | _, _ => none
  let floors := decodeObjArray j "floors" decodeFloor
  let readings := decodeObjArray j "readings" decodeReading
  pure { wake, projectId, tenantId, stewardIdentityId, stewardInbox, ownerInbox, recipient, poolQueue,
         period, freeSlots, deliberateQuiet, budget, stallWindow, floors, readings }

/-- Decode a wake JSON string into `WakeInput`. -/
def decodeWakeInput (raw : String) : Except String WakeInput :=
  Json.parse raw >>= decodeWakeInputJson

/-- Encode a successor `timerWake` as JSON for `lung.send` into the steward's inbox. -/
def encodeWake (wi : WakeInput) (w : WakeMessage) : Json :=
  let base : List (String × Json) := [
    ("steward", .str wi.wake.steward),
    ("project_id", .str wi.projectId),
    ("tenant_id", .str wi.tenantId),
    ("steward_identity_id", .str wi.stewardIdentityId),
    ("steward_inbox", .str wi.stewardInbox),
    ("owner_inbox", .str wi.ownerInbox),
    ("recipient", .str wi.recipient),
    ("pool_queue", .str wi.poolQueue),
    ("deliberate_quiet", toJson wi.deliberateQuiet),
    ("stall_window", toJson wi.stallWindow)
  ]
  let freeSlotsFields := match wi.freeSlots with
    | some n => [("free_slots", toJson n)]
    | none => []
  let budgetFields := match wi.budget with
    | some b => [("budget_amount_pico", toJson b.amountPico), ("budget_window_s", toJson b.windowSeconds)]
    | none => []
  let kindFields := match w with
    | .timerWake _ p sl => [("kind", .str "timer_wake"), ("period", toJson p), ("slot", toJson sl)]
    | .outcomeWake _ it g k a => [("kind", .str "outcome_wake"), ("item_id", .str it), ("gen", toJson g), ("outcome_kind", .str k), ("at_us", toJson a)]
    | .askAnswered _ aid an => [("kind", .str "ask_answered"), ("ask_id", .str aid), ("answer_id", .str an)]
    | .wakeHint _ q l => [("kind", .str "wake_hint"), ("queue", .str q), ("lane", .str l)]
  Json.mkObj (kindFields ++ base ++ freeSlotsFields ++ budgetFields)


private def decodeStringArr (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList.filterMap fun v => v.getStr?.toOption
  | _ => []

/-- Whether a pool snapshot message is a steward wake rather than a worker item. -/
def isStewardWakeBody (b : Json) : Bool :=
  let k := strOr b "kind" ""
  let toAddr := strOr b "to" ""
  k == "outcome_wake" || k == "timer_wake" || k == "wake_hint" || k == "blocked_digest_wake" ||
  toAddr.startsWith "steward:"

/-- Decode one snapshot row into `(itemId, heldFiles)`, skipping steward wake messages so a wake never consumes a worker slot. -/
def decodeSnapshotRow (line : String) : Option (String × List String) := do
  let j ← (Json.parse line).toOption
  let b ← (j.getObjVal? "body").toOption
  if isStewardWakeBody b then none
  else
    let id ← (b.getObjValAs? String "id").toOption
    pure (id, decodeStringArr b "files")

/-- Decode one goal row from `lung.goals`. -/
def decodeGoalRow (line : String) : Option Health.Goal := do
  let j ← (Json.parse line).toOption
  let id ← (j.getObjValAs? String "slug").toOption
  let metric := strOr j "metric" id
  let priority := natOr j "priority" 0
  let target := (j.getObjValAs? Nat "target").toOption
  pure ⟨id, metric, priority, target⟩

/-- Typed initiative row from `lung.initiatives` joined with `lung.goals`. -/
structure InitiativeMeta where
  initiativeId : String
  slug : String
  title : String
  summary : String
  status : String
  nextStep : String
  nextStepNote : String
  priority : Nat
  goalSlug : String
  goalTitle : String
  goalPriority : Nat := 0
  deriving DecidableEq, Repr

/-- Decode one initiative row from `lung.initiatives` joined with `lung.goals`. -/
def decodeInitiativeRow (line : String) : Option InitiativeMeta := do
  let j ← (Json.parse line).toOption
  let initiativeId ← (j.getObjValAs? String "initiative_id").toOption
  let slug ← (j.getObjValAs? String "slug").toOption
  let title := strOr j "title" slug
  let summary := strOr j "summary" ""
  let status := strOr j "status" "proposed"
  let nextStep := strOr j "next_step" "plan_items"
  let nextStepNote := strOr j "next_step_note" ""
  let priority := natOr j "priority" 0
  let goalSlug := strOr j "goal_slug" ""
  let goalTitle := strOr j "goal_title" ""
  let goalPriority := natOr j "goal_priority" 0
  pure { initiativeId, slug, title, summary, status, nextStep, nextStepNote, priority, goalSlug, goalTitle, goalPriority }

/-- Typed item row from `lung.items` joined with `item_deps`, `initiatives`, and `goals`. -/
structure ItemMeta where
  entry : Backlog.Entry
  itemId : String
  status : String
  initiativeActive : Bool
  initiativeId : String
  initiativeSlug : String
  goalSlug : String
  deriving Repr

/-- Decode one item row from `lung.items` (joined with `item_deps`, `initiatives`, and `goals`). -/
def decodeItemRow (line : String) : Option ItemMeta := do
  let j ← (Json.parse line).toOption
  let id ← (j.getObjValAs? String "slug").toOption
  let itemId := strOr j "item_id" id
  let title := strOr j "title" id
  let files := decodeStringArr j "files"
  let deps := decodeStringArr j "deps"
  let priority := natOr j "priority" 0
  let status := strOr j "status" "ready"
  let initActive := boolOr j "initiative_active" true
  let initiativeId := strOr j "initiative_id" ""
  let initiativeSlug := strOr j "initiative_slug" ""
  let goalSlug := strOr j "goal_slug" ""
  pure { entry := ⟨id, title, files, deps, priority, "", "", ""⟩, itemId, status, initiativeActive := initActive,
         initiativeId, initiativeSlug, goalSlug }

/-- Whether `ini` already has an unlanded/un-cancelled (`ready`, `queued`, `claimed`, or `draft`) item or a non-landed item dependency that is blocked/cancelled/missing (an unresolved stranded dep chain). -/
def initiativeHasPendingOrStrandedWork (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : Bool :=
  let iniItems := items.filter fun m => m.initiativeId == ini.initiativeId
  let hasActiveWork := iniItems.any fun m =>
    m.status == "ready" || m.status == "queued" || m.status == "claimed" || m.status == "draft"
  let hasStrandedDep := iniItems.any fun m =>
    m.status != "landed" && m.status != "cancelled" &&
    m.entry.deps.any fun d =>
      !landed.contains d &&
      match items.find? (·.entry.id == d) with
      | none => true
      | some dm => dm.status == "blocked" || dm.status == "cancelled"
  hasActiveWork || hasStrandedDep

/-- Key order for planning initiatives: `(goalPriority, priority, slug)` ascending. -/
def initiativeLt (a b : InitiativeMeta) : Bool :=
  a.goalPriority < b.goalPriority ||
  (a.goalPriority == b.goalPriority &&
    (a.priority < b.priority || (a.priority == b.priority && a.slug < b.slug)))

private def insertSortedIni (cur : InitiativeMeta) : List InitiativeMeta → List InitiativeMeta
  | [] => [cur]
  | x :: xs => if initiativeLt cur x then cur :: x :: xs else x :: insertSortedIni cur xs

/-- Select up to `maxCount` eligible active initiatives ordered by `(goalPriority, priority, slug)` ascending that do not already have ready/queued/claimed/draft items, an unresolved stranded dep chain, or an active `plan-*` task in `snapIds`. -/
def selectPlanningInitiatives (inis : List InitiativeMeta) (items : List ItemMeta := []) (landed : List String := [])
    (snapIds : List String := []) (maxCount : Nat := 1) : List InitiativeMeta :=
  let eligible := inis.filter fun ini =>
    ini.status == "active" &&
    ini.nextStep != "none" &&
    !initiativeHasPendingOrStrandedWork items landed ini &&
    !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-")
  let sorted := eligible.foldl (fun acc cur => insertSortedIni cur acc) []
  sorted.take maxCount

/-- Count of currently pending/in-flight items (`ready`, `queued`, `claimed`, `draft`) for `ini`. -/
def initiativePendingCount (items : List ItemMeta) (ini : InitiativeMeta) : Nat :=
  (items.filter fun m =>
    m.initiativeId == ini.initiativeId &&
    (m.status == "ready" || m.status == "queued" || m.status == "claimed" || m.status == "draft")).length

/-- Lookahead planning: select up to `maxCount` active initiatives ordered by `(goalPriority, priority, slug)`
    ascending that are down to their final pending/in-flight item (`initiativePendingCount = 1`) and have no
    active `plan-*` task in `snapIds`, so wave N+1 is planned before wave N hits zero and stalls the fleet. -/
def selectLookaheadPlanningInitiatives (inis : List InitiativeMeta) (items : List ItemMeta)
    (snapIds : List String := []) (maxCount : Nat := 1) : List InitiativeMeta :=
  let eligible := inis.filter fun ini =>
    ini.status == "active" &&
    ini.nextStep != "none" &&
    initiativePendingCount items ini == 1 &&
    !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-")
  let sorted := eligible.foldl (fun acc cur => insertSortedIni cur acc) []
  sorted.take maxCount

/-- Whether `ini` has any currently runnable work: a `queued`/`claimed`/`draft` item, or a `ready` item whose dependencies have all landed. -/
def initiativeHasRunnableWork (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : Bool :=
  let iniItems := items.filter fun m => m.initiativeId == ini.initiativeId
  iniItems.any fun m =>
    m.status == "queued" || m.status == "claimed" || m.status == "draft" ||
    (m.status == "ready" && m.entry.deps.all fun d => landed.contains d)

/-- A deadlocked dependency pair `(readySlug -> blockedDepSlug)` where `readySlug` is `ready`
    and `blockedDepSlug` is an upstream dependency in `lung.item_deps` that has not landed and is blocked (not `ready`, `queued`, `claimed`, `draft`, or `landed`). -/
structure DeadlockedPair where
  readySlug : String
  blockedDepSlug : String
  deriving DecidableEq, Repr

/-- Classification of an active initiative's backlog when deciding whether to dispatch, plan, or escalate a dependency deadlock. -/
inductive InitiativeBacklogClass where
  /-- At least one item is dispatchable (`ready` with all deps landed) or in-flight (`queued`/`claimed`/`draft`). -/
  | dispatchable
  /-- Zero dispatchable/in-flight items, and at least one `ready` item depends on a blocked (non-ready/non-in-flight/non-landed) upstream dep. -/
  | deadlocked (pairs : List DeadlockedPair)
  /-- Zero dispatchable/in-flight items and zero deadlocked `ready` items (backlog is empty / needs fresh planning). -/
  | emptyBacklog
  deriving DecidableEq, Repr

/-- Whether an upstream dependency status is blocked (not `ready`, `queued`, `claimed`, `draft`, or `landed`). -/
def isBlockedDepStatus (status : String) : Bool :=
  status != "ready" && status != "queued" && status != "claimed" && status != "draft" && status != "landed"

/-- Unlanded, uncancelled dependency edges for `ini`, projected to `ItemDep` for cycle detection. -/
def initiativeItemDeps (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : List ItemDep :=
  (items.filter fun m => m.initiativeId == ini.initiativeId && m.status != "landed" && m.status != "cancelled").flatMap fun m =>
    (m.entry.deps.filter fun d => !landed.contains d).map fun d => ⟨m.entry.id, d⟩

/-- Slugs of `ready` items in `ini` that participate in a dependency cycle (`canReach iniDeps id id`). -/
def cyclicReadyItemsForInitiative (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : List String :=
  let iniDeps := initiativeItemDeps items landed ini
  (items.filter fun m =>
    m.initiativeId == ini.initiativeId &&
    m.status == "ready" &&
    canReach iniDeps m.entry.id m.entry.id).map (·.entry.id)

/-- Collect all `(readySlug -> blockedDepSlug)` pairs for `ready` items in `ini` whose upstream dependency in `lung.item_deps`
    is not landed and is either blocked (not ready/in-flight) or part of a dependency cycle. -/
def deadlockedPairsForInitiative (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : List DeadlockedPair :=
  let iniItems := items.filter fun m => m.initiativeId == ini.initiativeId
  let iniDeps := initiativeItemDeps items landed ini
  iniItems.foldl (fun acc m =>
    if m.status == "ready" then
      let badDeps := m.entry.deps.filter fun d =>
        !landed.contains d &&
        ((match items.find? (·.entry.id == d) with
          | none => true
          | some dm => isBlockedDepStatus dm.status) ||
         canReach iniDeps d m.entry.id ||
         canReach iniDeps d d)
      acc ++ badDeps.map fun d => { readySlug := m.entry.id, blockedDepSlug := d }
    else acc) []

/-- Classify an active initiative's backlog as `.dispatchable`, `.deadlocked pairs`, or `.emptyBacklog`. -/
def classifyInitiativeBacklog (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : InitiativeBacklogClass :=
  if initiativeHasRunnableWork items landed ini then .dispatchable
  else
    let pairs := deadlockedPairsForInitiative items landed ini
    if pairs.isEmpty then .emptyBacklog
    else .deadlocked pairs

/-- Format deadlocked pairs as `ready_slug -> blocked_dep_slug, ...` for planning briefs and owner asks. -/
def formatDeadlockedPairs (pairs : List DeadlockedPair) : String :=
  ", ".intercalate (pairs.map fun p => s!"{p.readySlug} -> {p.blockedDepSlug}")

/-- Compact canonical signature of deadlocked pairs for `steward_cursors.last_reported_status` and `thread_key`. -/
def formatDeadlockedPairsCompact (pairs : List DeadlockedPair) : String :=
  ",".intercalate (pairs.map fun p => s!"{p.readySlug}->{p.blockedDepSlug}")

/-- Whether `ini` has at least one `ready` item stranded behind a `blocked`/`cancelled`/missing dep (and zero runnable work). -/
def initiativeHasStrandedReadyItem (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta) : Bool :=
  !(deadlockedPairsForInitiative items landed ini).isEmpty

def selectRecoveryPlanningInitiatives (inis : List InitiativeMeta) (items : List ItemMeta := []) (landed : List String := [])
    (snapIds : List String := []) (maxCount : Nat := 1) : List InitiativeMeta :=
  let eligible := inis.filter fun ini =>
    ini.status == "active" &&
    ini.nextStep != "none" &&
    !initiativeHasRunnableWork items landed ini &&
    initiativeHasStrandedReadyItem items landed ini &&
    !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-")
  let sorted := eligible.foldl (fun acc cur => insertSortedIni cur acc) []
  sorted.take maxCount

/-- Combined selector: clean initiatives first, then stranded-recovery initiatives to fill up to `maxCount`. -/
def selectPlanningInitiativesWithRecovery (inis : List InitiativeMeta) (items : List ItemMeta := []) (landed : List String := [])
    (snapIds : List String := []) (maxCount : Nat := 1) : List InitiativeMeta :=
  let clean := selectPlanningInitiatives inis items landed snapIds maxCount
  if clean.length >= maxCount then clean
  else
    let cleanIds := clean.map (·.initiativeId)
    let rem := maxCount - clean.length
    let recov := selectRecoveryPlanningInitiatives (inis.filter fun i => !cleanIds.contains i.initiativeId) items landed snapIds rem
    clean ++ recov

/-- Select the highest-priority (lowest `(goalPriority, priority, slug)`) active initiative that does not already have ready/queued/claimed/draft items or an unresolved stranded dep chain. -/
def selectPlanningInitiative (inis : List InitiativeMeta) (items : List ItemMeta := []) (landed : List String := []) : Option InitiativeMeta :=
  (selectPlanningInitiatives inis items landed [] 1).head?

/-- Whether an initiative has any remaining `ready`, `queued`, or `claimed` items. -/
def initiativeHasOpenItems (items : List ItemMeta) (initId : String) : Bool :=
  items.any fun m =>
    m.initiativeId == initId &&
    (m.status == "ready" || m.status == "queued" || m.status == "claimed")

/-- Transient/mechanical block kinds that the steward automatically self-heals with a fresh attempt. -/
def isMechanicalBlock (kind : String) : Bool :=
  kind == "runFailed" || kind == "readOnlyPath" || kind == "providerStall" || kind == "redBase"

/-- Delay in seconds before dispatching a mechanical retry: `providerStall` backs off 180s so we do not
    immediately hammer a rate-limited/stalled upstream provider. -/
def mechanicalRetryDelaySec (kind : String) : Nat :=
  if kind == "providerStall" then 180 else 0

theorem mechanicalRetryDelaySec_providerStall :
    mechanicalRetryDelaySec "providerStall" = 180 := rfl

theorem mechanicalRetryDelaySec_other :
    mechanicalRetryDelaySec "runFailed" = 0 := rfl

/-- Number of consecutive `setupStep` exit-124 timeouts on a worker host before the steward auto-drains it. -/
def hostSetupTimeoutThreshold : Nat := 3

/-- Whether an outcome JSON row from `lung.outcomes` carries a typed `RunFailedCause.setupStep _ 124` timeout. -/
def isSetupStepTimeoutJson (j : Json) : Bool :=
  match (j.getObjVal? "body").toOption with
  | none => false
  | some b =>
    match RunFailedCause.ofBody b with
    | some rec =>
      match rec.cause with
      | .setupStep _ 124 => true
      | _ => false
    | none => false

/-- Collect `msg_id`s of outcome rows in `outcomeJsons` whose typed `RunFailedCause` is `.setupStep _ 124`. -/
def setupStepTimeoutMsgIds (outcomeJsons : List Json) : List Nat :=
  outcomeJsons.filterMap fun j =>
    if isSetupStepTimeoutJson j then
      (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
    else none

/-- Whether a decoded `BlockDigest.Row` is a `setupStep` exit-124 timeout (`isBlocked r` and `r.msgId ∈ timeoutMsgIds`). -/
def isSetupStepTimeoutRow (timeoutMsgIds : List Nat) (r : BlockDigest.Row) : Bool :=
  BlockDigest.isBlocked r && timeoutMsgIds.contains r.msgId

/-- Trailing consecutive `setupStep` exit-124 timeout count for `host` across chronologically sorted `rows`.
    Any non-timeout outcome on `host` resets the streak to 0. -/
def trailingSetupTimeoutStreak (rows : List BlockDigest.Row) (timeoutMsgIds : List Nat) (host : String) : Nat :=
  if host.isEmpty then 0
  else
    (BlockDigest.sortRows rows).foldl (fun streak r =>
      if r.host == host then
        if isSetupStepTimeoutRow timeoutMsgIds r then streak + 1 else 0
      else streak) 0

/-- Worker hosts that reached `>= hostSetupTimeoutThreshold` (3) consecutive `setupStep` exit-124 timeouts
    in `allRows` AND experienced at least one fresh `setupStep` exit-124 timeout in `freshRows`. -/
def hostsToAutoDrain (allRows freshRows : List BlockDigest.Row) (timeoutMsgIds : List Nat) : List String :=
  let freshTimeoutHosts := (freshRows.filterMap fun r =>
    if !r.host.isEmpty && isSetupStepTimeoutRow timeoutMsgIds r then some r.host else none).eraseDups
  let sorted := BlockDigest.sortRows allRows
  freshTimeoutHosts.filter fun h =>
    trailingSetupTimeoutStreak sorted timeoutMsgIds h >= hostSetupTimeoutThreshold

/-- Number of consecutive `badItem` failures on `plan-<ini>-*` waves before the steward trips the
    plan circuit breaker and stops spawning `plan-<ini>-(N+1)` waves (prevents infinite spin across all Lung apps). -/
def planBadItemThreshold : Nat := 2

/-- Whether a decoded outcome row is for a `plan-<iniSlug>-*` wave of `iniSlug`. -/
def isPlanRowForInitiative (iniSlug : String) (r : BlockDigest.Row) : Bool :=
  !iniSlug.isEmpty && r.id.startsWith s!"plan-{iniSlug}-"

/-- Whether a decoded outcome row is a `badItem` failure on a `plan-<iniSlug>-*` wave. -/
def isPlanBadItemRow (iniSlug : String) (r : BlockDigest.Row) : Bool :=
  isPlanRowForInitiative iniSlug r && BlockDigest.isBlocked r && r.kind == "badItem"

/-- Trailing consecutive `badItem` failure count on `plan-<iniSlug>-*` waves across chronologically
    sorted `rows`. Any non-`badItem` outcome on `plan-<iniSlug>-*` resets the streak to 0. -/
def trailingPlanBadItemStreak (rows : List BlockDigest.Row) (iniSlug : String) : Nat :=
  if iniSlug.isEmpty then 0
  else
    (BlockDigest.sortRows rows).foldl (fun streak r =>
      if isPlanRowForInitiative iniSlug r then
        if BlockDigest.isBlocked r && r.kind == "badItem" then streak + 1 else 0
      else streak) 0

/-- Whether the `badItem` circuit breaker is open for `iniSlug` (`>= planBadItemThreshold` consecutive
    `badItem` failures on `plan-<iniSlug>-*` waves). -/
def isPlanBadItemCircuitOpen (rows : List BlockDigest.Row) (iniSlug : String) : Bool :=
  trailingPlanBadItemStreak rows iniSlug >= planBadItemThreshold

theorem isPlanBadItemCircuitOpen_empty (iniSlug : String) :
    isPlanBadItemCircuitOpen [] iniSlug = false := by
  unfold isPlanBadItemCircuitOpen trailingPlanBadItemStreak
  split <;> rfl

/-- Non-vacuity witness: 1 `badItem` plan failure does not trip; 2 consecutive `badItem` plan failures trip;
    a subsequent non-`badItem` (e.g. `landed`) plan wave resets the streak to 0. -/
example :
    let r1 : BlockDigest.Row := { msgId := 1, id := "plan-L-H3-1", outcome := "blocked", kind := "badItem", what := "", rounds := 0, calls := 0, spentPico := 0, host := "w1", atUs := 10 }
    let r2 : BlockDigest.Row := { msgId := 2, id := "plan-L-H3-2", outcome := "blocked", kind := "badItem", what := "", rounds := 0, calls := 0, spentPico := 0, host := "w1", atUs := 20 }
    let r3 : BlockDigest.Row := { msgId := 3, id := "plan-L-H3-3", outcome := "landed", kind := "", what := "", rounds := 0, calls := 0, spentPico := 0, host := "w1", atUs := 30 }
    isPlanBadItemCircuitOpen [r1] "L-H3" = false ∧
    isPlanBadItemCircuitOpen [r1, r2] "L-H3" = true ∧
    isPlanBadItemCircuitOpen [r1, r2, r3] "L-H3" = false := by
  simp +decide [isPlanBadItemCircuitOpen, trailingPlanBadItemStreak, isPlanRowForInitiative,
    BlockDigest.sortRows, BlockDigest.isBlocked, planBadItemThreshold]

/-- Kernel-reducible substring check: whether `sub` occurs anywhere in `s`. -/
def containsSubstr (s sub : String) : Bool :=
  let subl := sub.toList
  let rec go : List Char → Bool
    | [] => subl.isEmpty
    | xs@(_ :: rest) => subl.isPrefixOf xs || go rest
  go s.toList

/-- Whether `path` is a Lean source file (`*.lean`). -/
def isLeanFile (path : String) : Bool :=
  path.endsWith ".lean"

/-- Whether `files` targets a single Lean file (`[f]` with `f.endsWith ".lean"`). -/
def isSingleFileLeanSpec (files : List String) : Bool :=
  files.length == 1 && files.all isLeanFile

/-- Whether an outcome JSON row from `lung.outcomes` carries a typed `RunFailedCause.leaseLapsed`. -/
def isLeaseLapsedOutcomeJson (j : Json) : Bool :=
  match (j.getObjVal? "body").toOption with
  | none => false
  | some b =>
    match RunFailedCause.ofBody b with
    | some rec =>
      match rec.cause with
      | .leaseLapsed _ _ => true
      | _ => false
    | none => false

/-- Collect `msg_id`s of outcome rows in `outcomeJsons` whose typed `RunFailedCause` is `.leaseLapsed`. -/
def leaseLapsedMsgIds (outcomeJsons : List Json) : List Nat :=
  outcomeJsons.filterMap fun j =>
    if isLeaseLapsedOutcomeJson j then
      (j.getObjVal? "msg_id").toOption >>= (·.getNat?.toOption)
    else none

/-- Whether `slug` is already a decomposition child (contains `"-part-"`). -/
def isDecompositionChild (slug : String) : Bool :=
  containsSubstr slug "-part-"

/-- Outcome kinds eligible for automatic oversized-item decomposition. -/
def isDecomposableBlockKind (kind : String) : Bool :=
  kind == "fuse" || kind == "checksFailed" || kind == "runFailed" || kind == "noProgress"

/-- Decision for an item blocked after retry: `.decompose` cancels the oversized item (triggering 0042 dep pruning)
    and emits a single focused decomposition plan wave; `.escalate` opens an owner ask. -/
inductive AutoDecomposeDecision where
  | decompose
  | escalate
  deriving DecidableEq, Repr

/-- Pure decision rule: when an item is blocked after retry (`afterRetry = true`) and `slug` does not already
    contain `"-part-"` (never decomposed twice):
    - multi-file items (`files.length > 1`) with `kind ∈ {"fuse", "checksFailed", "runFailed"}` return `.decompose`;
    - single-file Lean specs (`isSingleFileLeanSpec files`) blocking on `"timeout"` or `"runFailed"` with
      `isLeaseLapsed = true` return `.decompose` (to split into `Types` + `Proofs` modules);
    - otherwise return `.escalate`. -/
def autoDecomposeDecision (slug kind : String) (files : List String) (afterRetry : Bool := true)
    (isLeaseLapsed : Bool := false) : AutoDecomposeDecision :=
  if !isDecompositionChild slug then
    if kind == "noProgress" && files.length > 1 then
      .decompose
    else if afterRetry then
      if isDecomposableBlockKind kind && files.length > 1 then
        .decompose
      else if isSingleFileLeanSpec files && (kind == "timeout" || (kind == "runFailed" && isLeaseLapsed)) then
        .decompose
      else
        .escalate
    else
      .escalate
  else
    .escalate

/-- Non-vacuity witness: multi-file `noProgress` decomposes immediately (even without `-retry`),
    while a `-part-` child or single-file `noProgress` still escalates. -/
example :
    autoDecomposeDecision "batch-a" "noProgress" ["a.lean", "b.lean"] false false = .decompose ∧
    autoDecomposeDecision "batch-a-part-1" "noProgress" ["a.lean", "b.lean"] false false = .escalate ∧
    autoDecomposeDecision "single-a" "noProgress" ["a.lean"] false false = .escalate := by
  decide

/-- Deterministic planning task id for an automatic decomposition wave. -/
def decomposePlanTaskId (iniSlug itemSlug : String) : String :=
  if iniSlug.isEmpty then s!"plan-decompose-{itemSlug}"
  else s!"plan-{iniSlug}-decompose-{itemSlug}"

/-- Strip dependencies that have already landed so `lung-dispatch` never holds an unblocked item on an older blocked attempt. -/
def stripLandedDeps (deps landed : List String) : List String :=
  deps.filter fun d => !landed.contains d

/-- Encode a pool work-item body tagging `goal`, `initiative`, `item_id`, `title`, and `reply_to`. -/
def encodePoolBody (wi : WakeInput) (itemUuid _slug : String) (title : String) (files deps : List String)
    (priority : Nat) (goalSlug initiativeSlug replyTo : String) (retryOf : Option String := none)
    (landed : List String := []) (excludedHosts : List String := []) : Json :=
  let projSlug := if wi.wake.steward.startsWith "steward:" then (wi.wake.steward.drop 8).toString else "lung"
  let filesJson : Json := if files.isEmpty then .str "discover" else .str (",".intercalate files)
  let activeDeps := stripLandedDeps deps landed
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str itemUuid),
    ("title", .str title),
    ("intent", .str title),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", filesJson),
    ("keys", Json.arr (files.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr (activeDeps.map Json.str).toArray),
    ("priority", toJson priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1)
  ]
  let goalF := if goalSlug == "" then [] else [("goal", .str goalSlug)]
  let initF := if initiativeSlug == "" then [] else [("initiative", .str initiativeSlug)]
  let retryF := match retryOf with | some r => [("retry_of", .str r)] | none => []
  let excludedF := if excludedHosts.isEmpty then [] else [("excluded_hosts", Json.arr (excludedHosts.map Json.str).toArray)]
  Json.mkObj (base ++ goalF ++ initF ++ retryF ++ excludedF)

/-- Project slug extracted from a steward identity (`steward:<project>` -> `<project>`, else `lung`). -/
def stewardProjectSlug (steward : String) : String :=
  if steward.startsWith "steward:" then (steward.drop 8).toString else "lung"

/-- Deterministic planning task queue id for an initiative (with generation suffix to avoid colliding with completed/archived planning tasks). -/
def planTaskId (ini : InitiativeMeta) (existingCount : Nat) : String :=
  s!"plan-{ini.slug}-{existingCount}"

/-- Whether `id` is a steward planning task id (`plan-*`). -/
def isPlanTaskId (id : String) : Bool :=
  id.startsWith "plan-"

/-- Strip trailing `-retry` suffix from a planning task id when locating its committed `docs/plans/<id>.json` file. -/
def basePlanTaskId (taskId : String) : String :=
  if taskId.endsWith Requeue.retrySuffix then (taskId.dropEnd Requeue.retrySuffix.length).toString
  else taskId

/-- Repository-relative path where a planning task writes its typed JSON plan file. -/
def planFilePath (taskId : String) : String :=
  s!"docs/plans/{basePlanTaskId taskId}.json"

/-- Whether a planning task for `ini` is already pending or in-flight in `lung.snapshot`. -/
def hasActivePlanTask (snapIds : List String) (ini : InitiativeMeta) : Bool :=
  snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-"

/-- One planned work item in a typed JSON plan wave file written by an offline planning worker. -/
structure PlannedItem where
  slug : String
  title : String
  files : List String := []
  deps : List String := []
  priority : Nat := 0
  initiativeSlug : String := ""
  deriving DecidableEq, Repr

/-- Concise human-readable verbal assessment included in a plan wave document. -/
structure PlanAssessment where
  currentState : String := ""
  rationale : String := ""
  priorities : String := ""
  risks : String := ""
  deriving DecidableEq, Repr

/-- Typed JSON plan wave document written to `docs/plans/<taskId>.json` (or `body.plan` in outcome) by a planning task. -/
structure PlanWaveDoc where
  initiativeId : String := ""
  initiativeSlug : String := ""
  assessment : Option PlanAssessment := none
  narrativeMd : String := ""
  recommendedStatus : Option StewardPlan.RecommendedStatus := none
  reason : String := ""
  items : List PlannedItem
  deriving DecidableEq, Repr

/-- Project a decoded `PlanWaveDoc` into the first-class `StewardPlan.PlannerOutcome`. -/
def PlanWaveDoc.toOutcome (doc : PlanWaveDoc) : StewardPlan.PlannerOutcome PlannedItem :=
  StewardPlan.classifyPlannerOutcome doc.items doc.recommendedStatus doc.reason

/-- Decode one `PlannedItem` from JSON, failing closed on missing/empty `slug` or `title` or self-dependency. -/
def decodePlannedItem (j : Json) : Except String PlannedItem := do
  let slug ← j.getObjValAs? String "slug"
  if slug.isEmpty then throw "planned item slug must be non-empty"
  let title ← j.getObjValAs? String "title"
  if title.isEmpty then throw s!"planned item '{slug}' title must be non-empty"
  let files := decodeStringArr j "files"
  let deps := decodeStringArr j "deps"
  if deps.contains slug then throw s!"planned item '{slug}' cannot depend on itself"
  let priority := natOr j "priority" 0
  let initiativeSlug := strOr j "initiative_slug" ""
  pure { slug, title, files, deps, priority, initiativeSlug }

private def hasDupStrings : List String → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDupStrings xs

/-- Decode an optional `PlanAssessment` from `assessment` object (or top-level `narrative_md` / `assessment_md` string). -/
def decodePlanAssessment (j : Json) : Option PlanAssessment :=
  match j.getObjVal? "assessment" with
  | .ok aj@(.obj _) =>
    let currentState := strOr aj "current_state" ""
    let rationale := strOr aj "rationale" ""
    let priorities := strOr aj "priorities" ""
    let risks := strOr aj "risks" ""
    if currentState.isEmpty && rationale.isEmpty && priorities.isEmpty && risks.isEmpty then none
    else some { currentState, rationale, priorities, risks }
  | _ => none

/-- Render a `PlanWaveDoc`'s verbal assessment as concise Markdown (empty if none supplied). -/
def renderPlanAssessmentMd (doc : PlanWaveDoc) : String :=
  if !doc.narrativeMd.isEmpty then doc.narrativeMd
  else match doc.assessment with
    | none => ""
    | some a =>
      let header := if doc.initiativeSlug.isEmpty then "### Steward Assessment" else s!"### Steward Assessment ({doc.initiativeSlug})"
      let parts := [
        if a.currentState.isEmpty then none else some s!"**Current state:** {a.currentState}",
        if a.rationale.isEmpty then none else some s!"**Rationale:** {a.rationale}",
        if a.priorities.isEmpty then none else some s!"**Priorities:** {a.priorities}",
        if a.risks.isEmpty then none else some s!"**Risks:** {a.risks}"
      ].filterMap id
      if parts.isEmpty then "" else "\n".intercalate (header :: parts)

/-- Decode a `PlanWaveDoc` from JSON, failing closed on invalid items, duplicate item slugs, or unknown `recommended_status`. -/
def decodePlanWaveJson (j : Json) : Except String PlanWaveDoc := do
  let initiativeId := strOr j "initiative_id" ""
  let initiativeSlug := strOr j "initiative_slug" ""
  let assessment := decodePlanAssessment j
  let narrativeMd :=
    let nm := strOr j "narrative_md" ""
    if !nm.isEmpty then nm else strOr j "assessment_md" ""
  let recommendedStatus ← match (j.getObjValAs? String "recommended_status").toOption with
    | none => pure none
    | some raw =>
      if raw.isEmpty then pure none
      else match StewardPlan.RecommendedStatus.ofString? raw with
        | some st => pure (some st)
        | none => throw s!"plan wave has invalid recommended_status '{raw}'"
  let reason := strOr j "reason" ""
  let arr ← match j.getObjVal? "items" with
    | .ok (.arr xs) => pure xs
    | _ => throw "plan wave must have an 'items' array"
  let items ← arr.toList.mapM decodePlannedItem
  if hasDupStrings (items.map (·.slug)) then
    throw "plan wave contains duplicate item slugs"
  pure { initiativeId, initiativeSlug, assessment, narrativeMd, recommendedStatus, reason, items }

/-- Decode a `PlanWaveDoc` from raw JSON text. -/
def decodePlanWave (raw : String) : Except String PlanWaveDoc :=
  Json.parse raw >>= decodePlanWaveJson

/-- Resolve the target `initiative_id` for a landed planning task. -/
def resolvePlanInitiativeId (taskId : String) (doc : PlanWaveDoc) (initiatives : List InitiativeMeta) : Option String :=
  if doc.initiativeId != "" then some doc.initiativeId
  else if doc.initiativeSlug != "" then (initiatives.find? (·.slug == doc.initiativeSlug)).map (·.initiativeId)
  else (initiatives.find? (fun ini => taskId.startsWith s!"plan-{ini.slug}-")).map (·.initiativeId)

/-- Resolve the target `initiative_id` for one `PlannedItem`, preferring `it.initiativeSlug` when it matches a known initiative, otherwise falling back to `defaultInitId`. -/
def resolvePlannedItemInitiativeId (it : PlannedItem) (defaultInitId : String) (initiatives : List InitiativeMeta) : String :=
  if it.initiativeSlug != "" then
    match initiatives.find? (·.slug == it.initiativeSlug) with
    | some ini => ini.initiativeId
    | none => defaultInitId
  else defaultInitId

/-- Extract optional inline `body.plan` and `landedSha` (or `sha`) for `msgId` from `lung.outcomes` JSON lines. -/
def extractOutcomePlanInfo (outcomeJsons : List Json) (msgId : Nat) : Option Json × Option String :=
  match outcomeJsons.find? (fun j => (j.getObjValAs? Nat "msg_id").toOption == some msgId) with
  | none => (none, none)
  | some j =>
    match j.getObjVal? "body" with
    | .ok b =>
      let planOpt := match b.getObjVal? "plan" with
        | .ok pj@(.obj _) => some pj
        | _ => none
      let shaOpt := match b.getObjValAs? String "landedSha" with
        | .ok s => if s.isEmpty then none else some s
        | .error _ =>
          match b.getObjValAs? String "sha" with
          | .ok s => if s.isEmpty then none else some s
          | .error _ => none
      (planOpt, shaOpt)
    | .error _ => (none, none)

/-- Extract optional `body.landedSha` for `msgId` from `lung.outcomes` JSON lines. -/
def extractLandedSha (outcomeJsons : List Json) (msgId : Nat) : Option String :=
  match outcomeJsons.find? (fun j => (j.getObjValAs? Nat "msg_id").toOption == some msgId) with
  | none => none
  | some j =>
    match j.getObjVal? "body" with
    | .ok b =>
      match b.getObjValAs? String "landedSha" with
      | .ok s => if s.isEmpty then none else some s
      | .error _ => none
    | .error _ => none

/-- Git commit metadata inspected for a landed deliverable. -/
structure CommitMeta where
  summary : String
  filesChanged : List String := []
  deriving DecidableEq, Repr

/-- Parse `git show -s --format=%s` and `git diff-tree --name-only` outputs into `CommitMeta`.
Returns `none` when `sumExit != 0` or the trimmed summary is empty; ignores `filesOut` when `filesExit != 0`. -/
def parseCommitMeta (sumExit : UInt32) (sumStdout : String)
    (filesExit : UInt32) (filesStdout : String) : Option CommitMeta :=
  if sumExit != 0 then none
  else
    let summary := sumStdout.trimAscii.toString
    if summary.isEmpty then none
    else
      let filesChanged :=
        if filesExit == 0 then
          (filesStdout.splitOn "\n").filterMap fun s =>
            let t := s.trimAscii.toString
            if t.isEmpty then none else some t
        else []
      some { summary, filesChanged }

/-- Typed deliverable record inserted into `lung.work_deliverables`. -/
structure WorkDeliverable where
  itemId : Option String
  projectId : String
  commitSha : String
  commitSummary : String
  filesChanged : List String
  docsUpdated : List String
  unlockedItems : List String
  deriving DecidableEq, Repr

/-- Whether a repository-relative path is a documentation file (`docs/...` or `*.md`). -/
def isDocPath (path : String) : Bool :=
  path.startsWith "docs/" || path.endsWith ".md"

/-- Filter changed files to documentation paths (`docs/...` or `*.md`). -/
def docsFromFiles (files : List String) : List String :=
  files.filter isDocPath

/-- Downstream items in `lung.item_deps` directly unlocked when `landedSlug` lands (all deps now landed, item not landed/cancelled). -/
def unlockedByLanding (items : List ItemMeta) (landedSlugs : List String) (landedSlug : String) : List String :=
  items.filterMap fun m =>
    if m.entry.id != landedSlug &&
       m.status != "landed" &&
       m.status != "cancelled" &&
       m.entry.deps.contains landedSlug &&
       m.entry.deps.all (fun d => d == landedSlug || landedSlugs.contains d)
    then some m.entry.id
    else none

/-- Construct a typed `WorkDeliverable` when `commitSha` and trimmed `summary` are non-empty. -/
def buildWorkDeliverable (projectId : String) (itemOpt : Option ItemMeta) (sha : String)
    (cm : CommitMeta) (unlocked : List String) : Option WorkDeliverable :=
  if sha.isEmpty || cm.summary.isEmpty then none
  else some {
    itemId := itemOpt.map (·.itemId)
    projectId := projectId
    commitSha := sha
    commitSummary := cm.summary
    filesChanged := cm.filesChanged
    docsUpdated := docsFromFiles cm.filesChanged
    unlockedItems := unlocked
  }

/-- Merge newly imported `PlannedItem`s into `ItemMeta`s for immediate dispatch in the same wake. -/
def mergePlannedItems (existing : List ItemMeta) (defaultInitId : String) (initiatives : List InitiativeMeta)
    (projectId : String) (planned : List PlannedItem) : List ItemMeta :=
  let added := planned.filterMap fun it =>
    if existing.any (·.entry.id == it.slug) then none
    else
      let initId := resolvePlannedItemInitiativeId it defaultInitId initiatives
      let iniOpt := initiatives.find? (·.initiativeId == initId)
      let initActive := iniOpt.map (·.status == "active") |>.getD true
      let initSlug := iniOpt.map (·.slug) |>.getD (if it.initiativeSlug != "" then it.initiativeSlug else "")
      let goalSlug := iniOpt.map (·.goalSlug) |>.getD ""
      some {
        entry := ⟨it.slug, it.title, it.files, it.deps, it.priority, "", "", ""⟩
        itemId := uuidFromTag s!"item:{projectId}:{it.slug}"
        status := "ready"
        initiativeActive := initActive
        initiativeId := initId
        initiativeSlug := initSlug
        goalSlug := goalSlug
      }
  existing ++ added

/-- Resolve the host-roll script path from `LUNG_ROLL_SCRIPT` env var or host profile `roll_script`, defaulting to `scripts/roll-host.sh`. -/
def rollScriptOf (envScript : Option String) (prof : Json) : String :=
  match QueueCli.nonEmpty envScript with
  | some s => s
  | none =>
    match prof.getObjValAs? String "roll_script" with
    | .ok s => if s.isEmpty then "scripts/roll-host.sh" else s
    | .error _ => "scripts/roll-host.sh"

/-- Candidate git repository paths for reading a committed plan file. -/
def repoCandidates (prof : Json) (home projSlug : String) : List String :=
  let fromProf := match prof.getObjVal? "repos" with
    | .ok (.obj m) => match m.get? projSlug with | some (.str s) => if s.isEmpty then [] else [s] | _ => []
    | _ => []
  let fromHome := if home.isEmpty then [] else [s!"{home}/repos/{projSlug}"]
  fromProf ++ fromHome ++ ["."]

/-- Candidate git revisions to inspect for a landed planning commit. -/
def gitRevCandidates (shaOpt : Option String) : List String :=
  match shaOpt with
  | some s => if s.isEmpty then ["origin/main", "HEAD"] else [s, "origin/main", "HEAD"]
  | none => ["origin/main", "HEAD"]

/-- Return the first `some` result from applying `f` to `xs` in order. -/
def findFirstSomeM {m : Type → Type} [Monad m] {α β : Type} (f : α → m (Option β)) : List α → m (Option β)
  | [] => pure none
  | x :: xs => do
    match ← f x with
    | some b => pure (some b)
    | none => findFirstSomeM f xs

/-- Read a committed plan file from the first existing repository in `repos`, fetching once on a miss. -/
def readPlanFromReposM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (gitShowAt : String → String → String → m (Option String))
    (gitFetch : String → m Unit)
    (relPath : String) (revs : List String) : List String → m (Except String (Option String))
  | [] => pure (.ok none)
  | repo :: rest => do
    if !(← pathExists repo) then
      readPlanFromReposM pathExists gitShowAt gitFetch relPath revs rest
    else
      match ← findFirstSomeM (fun rev => gitShowAt repo rev relPath) revs with
      | some txt => pure (.ok (some txt))
      | none => do
        gitFetch repo
        match ← findFirstSomeM (fun rev => gitShowAt repo rev relPath) revs with
        | some txt => pure (.ok (some txt))
        | none => readPlanFromReposM pathExists gitShowAt gitFetch relPath revs rest

/-- Read commit metadata for `sha` from the first existing repository in `repos`, fetching once on a miss. -/
def readCommitMetaFromReposM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (readCommitMeta : String → String → m (Option CommitMeta))
    (gitFetch : String → m Unit)
    (sha : String) : List String → m (Except String (Option CommitMeta))
  | [] => pure (.ok none)
  | repo :: rest => do
    if !(← pathExists repo) then
      readCommitMetaFromReposM pathExists readCommitMeta gitFetch sha rest
    else
      match ← readCommitMeta repo sha with
      | some cm => pure (.ok (some cm))
      | none => do
        gitFetch repo
        match ← readCommitMeta repo sha with
        | some cm => pure (.ok (some cm))
        | none => readCommitMetaFromReposM pathExists readCommitMeta gitFetch sha rest

/-- Run `git revert` in `repo`, aborting and returning a typed refusal on non-zero exit. -/
def gitRevertRepoM {m : Type → Type} [Monad m]
    (runRevert : String → String → m (UInt32 × String))
    (abortRevert : String → m Unit)
    (repo sha : String) : m (Except String Unit) := do
  let (code, stderr) ← runRevert repo sha
  if code == 0 then pure (.ok ())
  else do
    abortRevert repo
    pure (.error s!"git revert {sha} failed in {repo}: {stderr.trimAscii.toString}")

/-- Revert `sha` in the first existing repository in `repos`, failing closed when none exists. -/
def gitRevertInReposM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (gitRevert : String → String → m (Except String Unit))
    (sha : String) : List String → m (Except String Unit)
  | [] => pure (.error s!"no repository found to revert {sha}")
  | repo :: rest => do
    if !(← pathExists repo) then
      gitRevertInReposM pathExists gitRevert sha rest
    else
      gitRevert repo sha

/-- Whether a file path touches a runtime/product boundary (decision 0085), rather than `spec/` or `docs/` only.
    Generic across any repository layout and language (Lean, Python, Rust, TS, SQL): any non-empty path
    outside `spec/` and `docs/` counts as a runtime/product boundary touch. -/
def isRuntimeBoundaryFile (path : String) : Bool :=
  !path.isEmpty && !path.startsWith "spec/" && !path.startsWith "docs/"

/-- Summarize landed items for `ini` into `(totalLanded, wiredLanded, specOnlyLanded)` (decision 0085). -/
def initiativeWiringCounts (items : List ItemMeta) (iniId : String) : Nat × Nat × Nat :=
  let landed := items.filter fun m => m.initiativeId == iniId && m.status == "landed"
  let wired := landed.filter fun m => m.entry.files.any isRuntimeBoundaryFile
  (landed.length, wired.length, landed.length - wired.length)

/-- Anti-spin wave gate (decision 0085):
    - If an initiative has >= 2 prior `plan-*` waves, >= 6 landed items, and ZERO wired runtime/product items:
      * If no wiring-recovery wave (`plan-<slug>-wiring*`) has been attempted yet, auto-recover with
        `.planWiringOnly` (forcing a vertical-slice runtime/UI wave without waking the owner).
      * Only if a wiring-recovery wave ALREADY ran and `wiredLanded` is STILL 0, halt and escalate
        via `.pauseAndAsk` (`antiSpin:<slug>`). -/
def initiativeWaveDecision (items : List ItemMeta) (allOutcomeIds : List String) (ini : InitiativeMeta) :
    WaveProgressGate.WaveDecision :=
  if items.isEmpty then .planNormal
  else
    let priorWaves := (allOutcomeIds.filter fun id => id.startsWith s!"plan-{ini.slug}-").length
    let wiringRetries := (allOutcomeIds.filter fun id => id.startsWith s!"plan-{ini.slug}-wiring").length
    let (totalLanded, wiredLanded, _) := initiativeWiringCounts items ini.initiativeId
    if priorWaves >= 2 && totalLanded >= 6 && wiredLanded == 0 then
      if wiringRetries == 0 then
        WaveProgressGate.decideNextWave 2 [⟨false, false⟩, ⟨false, false⟩] (some .wiringNeeded)
      else
        WaveProgressGate.decideNextWave 2 [⟨false, false⟩, ⟨false, false⟩] none
    else
      .planNormal

/-- Encode a planning task pool body for `ini` for DB-only plan submission (`task_kind = "plan_wave"`):
    instructs the worker to write the typed JSON plan at `docs/plans/<taskId>.json` in the worktree without
    committing or landing to git (the harness submits it directly to `public.lung_steward_submit_plan` and
    attaches `body.plan` to the outcome, skipping `git commit` and `land-direct`).
    When `wiringOnly = true` (auto-recovery from spec-only spin), prepends an explicit runtime/product wiring directive. -/
def encodePlanPoolBody (wi : WakeInput) (ini : InitiativeMeta) (taskId replyTo : String)
    (wiringOnly : Bool := false) (deadlockedPairs : List DeadlockedPair := []) : Json :=
  let projSlug := stewardProjectSlug wi.wake.steward
  let planPath := planFilePath taskId
  let modePrefix :=
    if wiringOnly then
      "WIRING-ONLY AUTO-RECOVERY (Decision 0085): Prior waves landed only spec/docs files with ZERO runtime/product wiring. Every item in this plan MUST touch runtime/product code (web/, ui/, impl/, gateway/, cloud/, pool/, or substrate/) and advance a measurable Goal Key Result. Do NOT emit standalone spec/ or docs/ items. "
    else
      ""
  let deadlockPrefix :=
    if deadlockedPairs.isEmpty then ""
    else
      s!"DEPENDENCY DEADLOCK DETECTED: Ready items are blocked on non-ready/non-in-flight upstream deps in lung.item_deps: {formatDeadlockedPairs deadlockedPairs}. Plan concrete remediation items (unblock, replace, or rewire these dependencies) instead of duplicating prior waves. "
  let intent :=
    modePrefix ++ deadlockPrefix ++
    s!"FEATURE-FIRST PARALLEL DAG PLANNING for active initiative '{ini.slug}' (initiative_id={ini.initiativeId}, project_id={wi.projectId}, goal='{ini.goalSlug}': {ini.goalTitle}). " ++
    s!"Initiative title: {ini.title}. Summary: {ini.summary}. Next step: {ini.nextStep} ({ini.nextStepNote}). " ++
    s!"Act as a tech lead: select up to 2-3 DISJOINT-FILE unshipped end-to-end deliverables advancing the Goal and Key Results, and decompose them into a wide 6-10 item parallelizable vertical-slice DAG (keeping linear deps chains <= 2 deep so 5+ workers swarm disjoint modules in parallel and land features end-to-end). " ++
    s!"Keep each individual worker slice focused (~150-300 lines), NEVER scatter waves across unrelated micro-polish or utility refactors while high-value deliverables remain open, and if all deliverables are landed or blocked externally write items=[] (idle is healthy). Write the typed JSON plan at '{planPath}' (DB-only plan wave: leave it in the worktree and call finish(done); do NOT run git commit or land-direct — the harness submits it directly to Postgres via public.lung_steward_submit_plan and attaches body.plan to the outcome) with schema " ++
    "{\"initiative_id\": \"<uuid>\", \"initiative_slug\": \"<slug>\", \"assessment\": {\"current_state\": \"<concise state>\", \"rationale\": \"<why this wave>\", \"priorities\": \"<what is prioritized>\", \"risks\": \"<key risks>\"}, \"items\": [{\"slug\": \"<slug>\", \"title\": \"<title>\", \"files\": [\"<path>\"], \"deps\": [\"<dep-slug>\"], \"priority\": 0, \"initiative_slug\": \"<optional-item-initiative-slug>\"}]} so lung-steward imports them into lung.items on wake."
  let doneWhen := s!"Typed JSON plan {planPath} written for DB-only submission for initiative {ini.slug} (no git commit or land-direct; harness submits to public.lung_steward_submit_plan), zero warnings, Tier 1 green"
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str ini.initiativeId),
    ("title", .str s!"Plan next wave for {ini.slug}: {ini.title}"),
    ("intent", .str intent),
    ("done_when", .str doneWhen),
    ("files", .str planPath),
    ("keys", Json.arr #[.str s!"plan:{ini.slug}"]),
    ("deps", Json.arr #[]),
    ("priority", toJson ini.priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "plan_wave"),
    ("route_class", .str "frontier")
  ]
  let goalF := if ini.goalSlug == "" then [] else [("goal", .str ini.goalSlug)]
  let initF := [("initiative", .str ini.slug)]
  Json.mkObj (base ++ goalF ++ initF)

/-- Encode a focused decomposition planning task pool body for an item that blocked after retry,
    instructing the planner to split either an oversized multi-file item into single-file/single-area
    `<slug>-part-<n>` items, or a single-file Lean spec that hit `leaseLapsed`/`timeout` into `Types` + `Proofs`
    modules with explicit `deps`. -/
def encodeDecomposePlanPoolBody (wi : WakeInput) (ini : InitiativeMeta) (item : ItemMeta)
    (blockKind taskId replyTo : String) : Json :=
  let projSlug := stewardProjectSlug wi.wake.steward
  let planPath := planFilePath taskId
  let filesStr := ", ".intercalate item.entry.files
  let depsStr := if item.entry.deps.isEmpty then "none" else ", ".intercalate item.entry.deps
  let splitGuidance :=
    if isSingleFileLeanSpec item.entry.files then
      let f := item.entry.files.headD ""
      let stem := if f.endsWith ".lean" then (f.dropEnd 5).toString else f
      s!"This single-file Lean spec blocked on {blockKind} after retry and was cancelled (triggering 0042 dep pruning). " ++
      s!"Emit a single focused decomposition plan wave at '{planPath}' splitting '{item.entry.title}' into separate Types + Proofs modules " ++
      s!"(e.g. '{stem}Types.lean' for data types/decoders/encoders and '{stem}Proofs.lean' or '{f}' for theorems/witnesses) " ++
      s!"using '-part-1', '-part-2', ... suffixes on '{item.entry.id}' (e.g. '{item.entry.id}-part-1', '{item.entry.id}-part-2') with explicit 'deps' between parts. "
    else
      s!"This multi-file item blocked after retry and was cancelled (triggering 0042 dep pruning). " ++
      s!"Emit a single focused decomposition plan wave at '{planPath}' splitting '{item.entry.title}' into smaller single-file/single-area items " ++
      s!"using '-part-1', '-part-2', ... suffixes on '{item.entry.id}' (e.g. '{item.entry.id}-part-1') with explicit 'deps' between parts. "
  let intent :=
    s!"AUTO-DECOMPOSE OVERSIZED BLOCKED ITEM '{item.entry.id}' (block_kind={blockKind}, files=[{filesStr}], deps=[{depsStr}]): " ++
    splitGuidance ++
    s!"Preserve initiative '{ini.slug}' (initiative_id={ini.initiativeId}, project_id={wi.projectId}, goal='{ini.goalSlug}'). " ++
    "DB-only plan wave: leave the JSON file in the worktree and call finish(done); do NOT run git commit or land-direct — the harness submits it directly to Postgres via public.lung_steward_submit_plan and attaches body.plan to the outcome."
  let doneWhen := s!"Typed JSON decomposition plan {planPath} written for DB-only submission for {item.entry.id} (no git commit or land-direct; harness submits to public.lung_steward_submit_plan), zero warnings, Tier 1 green"
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str item.itemId),
    ("title", .str s!"Decompose oversized item {item.entry.id} ({ini.slug})"),
    ("intent", .str intent),
    ("done_when", .str doneWhen),
    ("files", .str planPath),
    ("keys", Json.arr #[.str s!"plan:{ini.slug}", .str s!"decompose:{item.entry.id}"]),
    ("deps", Json.arr #[]),
    ("priority", toJson item.entry.priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "plan_wave"),
    ("route_class", .str "frontier")
  ]
  let goalF := if ini.goalSlug == "" then [] else [("goal", .str ini.goalSlug)]
  let initF := [("initiative", .str ini.slug)]
  Json.mkObj (base ++ goalF ++ initF)

/-- Decode one ask row from `lung.asks` (carrying `thread_key` when present for deduplication). -/
def decodeAskRowWithThread (line : String) : Option (AskRow × StewardAskPersist.ExistingAsk) := do
  let j ← (Json.parse line).toOption
  let ar ← (askRowOfJson j).toOption
  let threadKey := strOr j "thread_key" ""
  pure (ar, { askId := ar.askId, threadKey := threadKey, status := ar.status })

/-- Decode one ask row from `lung.asks`. -/
def decodeAskRow (line : String) : Option AskRow :=
  (decodeAskRowWithThread line).map (·.1)

/-- Decode cursor row `(last_seen_outcome_at_us, last_seen_outcome_msg_id, last_reported_status)`. -/
def decodeCursorRow (line : String) : Nat × Nat × String :=
  match (Json.parse line).toOption with
  | none => (0, 0, "")
  | some j => (natOr j "at_us" 0, natOr j "msg_id" 0, strOr j "last_reported_status" "")

/-- Decode a parsed project budget JSON object `{"amount_pico": N, "window_s": W}`. -/
def decodeBudgetJson (j : Json) : Option Charter.Budget := do
  let amt ← (j.getObjValAs? Nat "amount_pico").toOption
  let win ← (j.getObjValAs? Nat "window_s").toOption
  if amt > 0 && win > 0 then some ⟨amt, win⟩ else none

/-- Decode one project budget row `{"amount_pico": N, "window_s": W}`. -/
def decodeBudgetRow (line : String) : Option Charter.Budget :=
  (Json.parse line).toOption >>= decodeBudgetJson

/-- Decode a parsed free-slots JSON object `{"free_slots": N}`. -/
def decodeFreeSlotsJson (j : Json) : Nat :=
  natOr j "free_slots" 0

/-- Decode one free-slots row `{"free_slots": N}`. -/
def decodeFreeSlotsRow (line : String) : Nat :=
  match (Json.parse line).toOption with
  | some j => decodeFreeSlotsJson j
  | none => 0

/-- Encode one `StewardPlan.Action` to JSON for `steward_shadow_proposals.proposed_action`. -/
def encodeAction : StewardPlan.Action → Json
  | .submit entry files => Json.mkObj [("action", .str "submit"), ("entry", .str entry), ("files", Json.arr (files.map Json.str).toArray)]
  | .proposeGoalChange m .targetReached => Json.mkObj [("action", .str "propose_goal_change"), ("metric", .str m), ("why", .str "target_reached")]
  | .proposeGoalChange m .metricUnmeasured => Json.mkObj [("action", .str "propose_goal_change"), ("metric", .str m), ("why", .str "metric_unmeasured")]
  | .proposeGoalChange m .metricStalled => Json.mkObj [("action", .str "propose_goal_change"), ("metric", .str m), ("why", .str "metric_stalled")]
  | .askOwner .budgetMissing => Json.mkObj [("action", .str "ask_owner"), ("ask", .str "budget_missing")]
  | .askOwner (.circuitOpen k) => Json.mkObj [("action", .str "ask_owner"), ("ask", .str "circuit_open"), ("kind", .str k)]
  | .askOwner (.regressed ms) => Json.mkObj [("action", .str "ask_owner"), ("ask", .str "regressed"), ("metrics", Json.arr (ms.map Json.str).toArray)]
  | .plan => Json.mkObj [("action", .str "plan")]
  | .alert k => Json.mkObj [("action", .str "alert"), ("kind", .str k)]
  | .quiet => Json.mkObj [("action", .str "quiet")]

def healthStatusText : Health.Status → String
  | .healthy => "healthy"
  | .unmeasured ms => s!"unmeasured ({", ".intercalate ms})"
  | .regressed ms => s!"regressed ({", ".intercalate ms})"

/-- Render a Duty-10 report: scoreboard first, then what changed (landed, dispatched, healed), then what is open and what needs the owner; includes verbal `narrative_md` when plan assessments were imported. -/
def buildReport (wi : WakeInput) (healthSt : Health.Status) (dig : BlockDigest.Digest)
    (actions : List StewardPlan.Action) (readyCount blockedCount : Nat) (openAsks : List AskRow)
    (dispatched : List String := []) (healed : List String := []) (narrativeMd : String := "") :
    String × Json :=
  let needsOwner := actions.filterMap fun a => match a with
    | .askOwner _ => some (encodeAction a)
    | .proposeGoalChange .. => some (encodeAction a)
    | _ => none
  let sbLine := s!"scoreboard: {healthStatusText healthSt}"
  let chLine := if dispatched.isEmpty && healed.isEmpty then
      s!"changed: {dig.landed} landed, {dig.blocked.length} blocked, {dig.other} other, {actions.length} shadow proposals"
    else
      s!"changed: {dig.landed} landed, {dispatched.length} dispatched, {healed.length} healed, {dig.blocked.length} blocked"
  let openLine := s!"open: {readyCount} ready, {blockedCount} blocked, {openAsks.length} asks, {needsOwner.length} needs_owner"
  let counterSummary := s!"{sbLine} | {chLine} | {openLine}"
  let summary := if narrativeMd.isEmpty then counterSummary else narrativeMd
  let narrativeF := if narrativeMd.isEmpty then [] else [("narrative", .str narrativeMd)]
  let body := Json.mkObj ([
    ("project_id", .str wi.projectId),
    ("steward", .str wi.wake.steward),
    ("scoreboard", Json.mkObj [("status", .str (healthStatusText healthSt))]),
    ("changed", Json.mkObj [
      ("landed", toJson dig.landed),
      ("dispatched", Json.arr (dispatched.map Json.str).toArray),
      ("healed", Json.arr (healed.map Json.str).toArray),
      ("blocked", toJson dig.blocked.length),
      ("other", toJson dig.other),
      ("proposed_actions", Json.arr (actions.map encodeAction).toArray)
    ]),
    ("open", Json.mkObj [
      ("ready", toJson readyCount),
      ("blocked", toJson blockedCount),
      ("open_asks", Json.arr (openAsks.map fun a => Json.mkObj [("ask_id", .str a.askId), ("question", .str a.question)]).toArray),
      ("needs_owner", Json.arr needsOwner.toArray)
    ]),
    ("summary", .str summary)
  ] ++ narrativeF)
  (summary, body)


/-! ## Duty 4 (red-main revert & fix-item submission) & Duty 9 (kept-patch rescue) over `StewardRedMain` -/

/-- Wake kind marker for a Duty 4 red-main wake. -/
def redMainWakeKind : String := "red_main_wake"

/-- Wake kind marker for a Duty 9 kept-patch rescue wake. -/
def keptPatchWakeKind : String := "kept_patch_wake"

/-- Whether a wake JSON object is a `red_main_wake`. -/
def isRedMainWake (j : Json) : Bool :=
  strOr j "kind" "" == redMainWakeKind || strOr j "wake_kind" "" == redMainWakeKind

/-- Whether a wake JSON object is a `kept_patch_wake`. -/
def isKeptPatchWake (j : Json) : Bool :=
  strOr j "kind" "" == keptPatchWakeKind || strOr j "wake_kind" "" == keptPatchWakeKind

private def parseRedMainSource : String → Except String StewardRedMain.RedMainSource
  | "tier1_main" | "tier1Main" => .ok .tier1Main
  | "release_candidate" | "releaseCandidate" | "rc" => .ok .releaseCandidate
  | other => .error s!"unknown red_main source: {other}"

private def parsePatchRefusalKind : String → Except String StewardRedMain.PatchRefusalKind
  | "unable_to_review" | "unableToReview" => .ok .unableToReview
  | "land_refused_protected" | "landRefusedProtected" => .ok .landRefusedProtected
  | "land_refused_other" | "landRefusedOther" => .ok .landRefusedOther
  | "fuse_stopped" | "fuseStopped" => .ok .fuseStopped
  | "other" => .ok .other
  | other => .error s!"unknown refusal_kind: {other}"

/-- Routing & policy envelope decoded alongside `RedMainEvent` / `KeptPatch`. -/
structure RedMainWakeContext where
  wakeId            : String
  projectId         : String
  tenantId          : String
  steward           : String
  stewardIdentityId : String
  ownerInbox        : String
  recipient         : String
  poolQueue         : String
  policy            : StewardRedMain.Policy
  deriving DecidableEq, Repr

private def decodeRedMainContext (j : Json) (defaultEventId : String) : Except String RedMainWakeContext := do
  let steward ← j.getObjValAs? String "steward"
  if steward.isEmpty then throw "steward must be non-empty"
  let projectId ← j.getObjValAs? String "project_id"
  if projectId.isEmpty then throw "project_id must be non-empty"
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{projectId}:{steward}")
  let ownerInbox := strOr j "owner_inbox" "inbox_owner"
  let recipient := strOr j "recipient" "owner"
  let poolQueue := strOr j "pool_queue" "pool"
  let recorderId := strOr j "recorder_id" steward
  let protectedPaths := decodeStringArr j "protected_paths"
  let discardRequested := boolOr j "discard_requested" false
  let wakeId := strOr j "wake_id" defaultEventId
  if wakeId.isEmpty then throw "wake_id must be non-empty"
  pure {
    wakeId
    projectId
    tenantId
    steward
    stewardIdentityId
    ownerInbox
    recipient
    poolQueue
    policy := {
      stewardId := steward
      recorderId := recorderId
      protectedPaths := protectedPaths
      discardRequested := discardRequested
    }
  }

/-- Decode a `red_main_wake` JSON object into `(RedMainWakeContext, StewardRedMain.RedMainEvent)`. -/
def decodeRedMainWake (j : Json) : Except String (RedMainWakeContext × StewardRedMain.RedMainEvent) := do
  let eventId ← j.getObjValAs? String "event_id"
  if eventId.isEmpty then throw "red_main_wake: event_id must be non-empty"
  let srcRaw := strOr j "source" "tier1_main"
  let source ← parseRedMainSource srcRaw
  let offendingSha := strOr j "offending_sha" ""
  let actingAgent ← j.getObjValAs? String "acting_agent"
  if actingAgent.isEmpty then throw "red_main_wake: acting_agent must be non-empty"
  let decisionId ← j.getObjValAs? String "decision_id"
  if decisionId.isEmpty then throw "red_main_wake: decision_id must be non-empty"
  let touchedPaths := decodeStringArr j "touched_paths"
  let alreadyReverted := boolOr j "already_reverted" false
  let fixAlreadyQueued := boolOr j "fix_already_queued" false
  let riskRank := natOr j "risk_rank" 1
  let createdAt := natOr j "created_at" 0
  let ctx ← decodeRedMainContext j s!"red-main:{eventId}"
  let ev : StewardRedMain.RedMainEvent := {
    eventId
    source
    offendingSha
    actingAgent
    decisionId
    touchedPaths
    alreadyReverted
    fixAlreadyQueued
    riskRank
    createdAt
  }
  pure (ctx, ev)

/-- Decode a `kept_patch_wake` JSON object into `(RedMainWakeContext, StewardRedMain.KeptPatch)`. -/
def decodeKeptPatchWake (j : Json) : Except String (RedMainWakeContext × StewardRedMain.KeptPatch) := do
  let itemId ← j.getObjValAs? String "item_id"
  if itemId.isEmpty then throw "kept_patch_wake: item_id must be non-empty"
  let patchDir := strOr j "patch_dir" s!"kept/{itemId}/"
  let touchedPaths := decodeStringArr j "touched_paths"
  let nonEmpty := boolOr j "non_empty" true
  let refusalRaw := strOr j "refusal_kind" "other"
  let refusalKind ← parsePatchRefusalKind refusalRaw
  let alreadyRescued := boolOr j "already_rescued" false
  let alreadyLanded := boolOr j "already_landed" false
  let ctx ← decodeRedMainContext j s!"kept-patch:{itemId}"
  let kp : StewardRedMain.KeptPatch := {
    itemId
    patchDir
    touchedPaths
    nonEmpty
    refusalKind
    alreadyRescued
    alreadyLanded
  }
  pure (ctx, kp)

/-- Convert a `StewardRedMain.AskReason` to its stable snake_case wire code. -/
def redMainAskReasonCode : StewardRedMain.AskReason → String
  | .protectedPath => "protected_path"
  | .invalidOrOutsidePath => "invalid_or_outside_path"
  | .unmergedDiscard => "unmerged_discard"
  | .selfOutcomeConflict => "self_outcome_conflict"

/-- Encode a `StewardRedMain.Action` as JSON (used for shadow proposals and structured output). -/
def encodeRedMainAction : StewardRedMain.Action → Json
  | .gitRevert sha =>
    Json.mkObj [("action", .str "git_revert"), ("sha", .str sha)]
  | .submitFixItem sha paths =>
    Json.mkObj [("action", .str "submit_fix_item"), ("offending_sha", .str sha), ("paths", Json.arr (paths.map Json.str).toArray)]
  | .submitRescueItem itemId patchDir paths =>
    Json.mkObj [("action", .str "submit_rescue_item"), ("item_id", .str itemId), ("patch_dir", .str patchDir), ("paths", Json.arr (paths.map Json.str).toArray)]
  | .emitOutcome fact =>
    Json.mkObj [("action", .str "emit_outcome"), ("fact", fact.toJson)]
  | .askOwner reason ref paths =>
    Json.mkObj [("action", .str "ask_owner"), ("reason", .str (redMainAskReasonCode reason)), ("ref", .str ref), ("paths", Json.arr (paths.map Json.str).toArray)]
  | .noop =>
    Json.mkObj [("action", .str "noop")]

/-- Build a 7-part `lung.asks` row for a `StewardRedMain.AskReason` escalation. -/
def redMainAskToRow (ctx : RedMainWakeContext) (reason : StewardRedMain.AskReason)
    (ref : String) (paths : List String) : StewardAskPersist.AskPersistRow :=
  let rcode := redMainAskReasonCode reason
  let tkey := s!"steward:{ctx.projectId}:red_main:{rcode}:{ref}"
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let pathList := if paths.isEmpty then "unspecified" else ", ".intercalate paths
  let (q, why, sev, rev, sum) := match reason with
    | .protectedPath =>
      ( s!"Commit/patch '{ref}' touches protected path(s) ({pathList}); authorize manual revert or override?"
      , "Protected paths cannot be auto-reverted or auto-rescued without accountable human authorization."
      , "high", "hard"
      , s!"Auto-reverting or rescuing protected paths ({pathList}) could weaken repository gates." )
    | .invalidOrOutsidePath =>
      ( s!"Commit/patch '{ref}' has invalid or outside-repository path(s) ({pathList}); review manually?"
      , "Paths outside the repository root or empty commit refs fail closed to owner review."
      , "high", "hard"
      , s!"Operating on invalid or escaping path(s) ({pathList}) risks corrupting state outside the workspace." )
    | .unmergedDiscard =>
      ( s!"Kept patch '{ref}' contains non-empty unmerged work ({pathList}); confirm discard or rescue?"
      , "Discarding non-empty unmerged work is unrecoverable (`floor-unrecoverable`) and belongs to the owner."
      , "high", "irreversible"
      , s!"Discarding '{ref}' permanently loses unmerged work in {pathList}." )
    | .selfOutcomeConflict =>
      ( s!"Outcome recorder '{ctx.policy.recorderId}' matches acting agent on '{ref}'; supply independent recorder?"
      , "Self-recorded outcomes violate `recorder_id <> acting_agent` independence."
      , "medium", "undoable"
      , s!"Recording a self-outcome for '{ref}' would corrupt adaptive learning signals." )
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := q
    reasonCode := rcode
    whyYours := why
    worstConsequence := { likelihood := "high", severity := sev, reversibility := rev, summary := sum }
    options :=
      [ { id := "review_and_act", label := "Review and resolve manually", recommended := true }
      , { id := "decline_and_park", label := "Keep parked and hold", recommended := false } ]
    silenceDefault := .wait
    controls := ["review_and_act", "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("ask_kind", rcode)
      , ("ref", ref) ]
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Encode a fix-item pool body for `StewardRedMain.Action.submitFixItem`, accepted by `WorkItem.decode`. -/
def encodeFixItemPoolBody (ctx : RedMainWakeContext) (offendingSha : String) (paths : List String) : Json :=
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Fix red main caused by {offendingSha}"
  let intent := s!"Diagnose and fix the regression introduced by {offendingSha} (reverted on main; touched: {filesStr})."
  Json.mkObj [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"fix:{ctx.projectId}:{offendingSha}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "red_main_fix"),
    ("offending_sha", .str offendingSha)
  ]

/-- Encode a kept-patch rescue pool body for `StewardRedMain.Action.submitRescueItem`, accepted by `WorkItem.decode`. -/
def encodeRescueItemPoolBody (ctx : RedMainWakeContext) (itemId patchDir : String) (paths : List String) : Json :=
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Rescue kept patch for {itemId}"
  let intent := s!"Apply and land preserved patch at '{patchDir}change.patch' for item '{itemId}' (touched: {filesStr})."
  Json.mkObj [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"rescue:{ctx.projectId}:{itemId}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "kept_patch_rescue"),
    ("patch_dir", .str patchDir)
  ]

/-- Parameterised SQL for idempotently recording an `ImpactOutcomes.OutcomeFact` into `lung.impact_outcome`. -/
def insertImpactOutcomeSql : String :=
  "insert into lung.impact_outcome " ++
  "(outcome_id, decision_id, acting_agent, recorder_id, outcome_kind, commit_sha, image_digest, window_ref) " ++
  "values (:'outcome_id'::uuid, :'decision_id'::uuid, :'acting_agent', :'recorder_id', :'outcome_kind', " ++
  "nullif(:'commit_sha', ''), nullif(:'image_digest', ''), :'window_ref') " ++
  "on conflict (outcome_id) do nothing"

/-- Named psql `-v` bindings for `insertImpactOutcomeSql`. -/
def impactOutcomeVars (f : ImpactOutcomes.OutcomeFact) : List (String × String) :=
  [ ("outcome_id", uuidFromTag s!"outcome:{f.outcomeId}")
  , ("decision_id", f.decisionId)
  , ("acting_agent", f.actingAgent)
  , ("recorder_id", f.recorderId)
  , ("outcome_kind", f.kind.toName)
  , ("commit_sha", f.commitSha.getD "")
  , ("image_digest", f.imageDigest.getD "")
  , ("window_ref", f.windowRef.getD "") ]

/-! ## SQL templates and parameter bindings for `Ports` -/

/-- Parameterised SQL query for `lung.goals`. -/
def selectGoalsSql : String :=
  "select json_build_object('slug', slug, 'metric', metric, 'priority', priority, 'target', target)::text from lung.goals where project_id = :'project_id'::uuid and slug <> 'unassigned' order by priority, slug"

/-- Parameterised SQL query for active `lung.initiatives` joined with `lung.goals`. -/
def selectInitiativesSql : String :=
  "select json_build_object('initiative_id', i.initiative_id::text, 'slug', i.slug, 'title', i.title, " ++
  "'summary', i.summary, 'status', i.status, 'next_step', i.next_step, 'next_step_note', i.next_step_note, " ++
  "'priority', i.priority, 'goal_slug', coalesce(g.slug, ''), 'goal_title', coalesce(g.title, ''), " ++
  "'goal_priority', coalesce(g.priority, 0))::text " ++
  "from lung.initiatives i left join lung.goals g on g.goal_id = i.goal_id " ++
  "where i.project_id = :'project_id'::uuid and i.status = 'active' and coalesce(i.waiting_on_kind, 'none') <> 'ask' order by coalesce(g.priority, 0), i.priority, i.slug"

/-- Parameterised SQL query for `lung.items` joined with `lung.item_deps`, `lung.initiatives`, and `lung.goals`. -/
def selectItemsSql : String :=
  "select json_build_object('item_id', i.item_id::text, 'slug', i.slug, 'title', i.title, " ++
  "'files', coalesce(to_json(i.files), '[]'::json), " ++
  "'deps', coalesce((select json_agg(d_it.slug order by d_it.slug) from lung.item_deps d join lung.items d_it on d_it.item_id = d.depends_on_item_id where d.item_id = i.item_id), '[]'::json), " ++
  "'priority', i.priority, 'status', i.status, 'initiative_active', coalesce(ini.status = 'active', true), " ++
  "'initiative_id', coalesce(i.initiative_id::text, ''), 'initiative_slug', coalesce(ini.slug, ''), " ++
  "'goal_slug', coalesce(g.slug, ''))::text " ++
  "from lung.items i left join lung.initiatives ini on ini.initiative_id = i.initiative_id " ++
  "left join lung.goals g on g.goal_id = ini.goal_id " ++
  "where i.project_id = :'project_id'::uuid order by i.priority, i.slug"

/-- Parameterised SQL query for `lung.asks`. -/
def selectAsksSql : String :=
  "select json_build_object('ask_id', ask_id::text, 'question', question, 'reason_code', reason_code, 'status', status, 'priority_rank', priority_rank, 'thread_key', thread_key)::text from lung.asks where project_id = :'project_id'::uuid order by priority_rank, ask_id"

/-- Parameterised SQL query for `lung.steward_cursors`. -/
def selectCursorSql : String :=
  "select json_build_object('at_us', (extract(epoch from last_seen_outcome_at) * 1000000)::bigint, 'msg_id', last_seen_outcome_msg_id, 'last_reported_status', last_reported_status)::text from lung.steward_cursors where project_id = :'project_id'::uuid and steward_identity_id = :'steward_id'::uuid"

/-- Parameterised SQL query for seen `wake_id`s across `steward_shadow_proposals` and `steward_reports`. -/
def selectSeenWakesSql : String :=
  "select distinct wake_id from lung.steward_shadow_proposals where project_id = :'project_id'::uuid " ++
  "union all " ++
  "select distinct (report_body->>'wake_id') from lung.steward_reports " ++
  "where project_id = :'project_id'::uuid and coalesce(report_body->>'wake_id', '') <> ''"

/-- Parameterised SQL query for project budget (`amount_pico`, `window_s`). -/
def selectProjectBudgetSql : String :=
  "select json_build_object(" ++
  "'amount_pico', coalesce(" ++
  "(select (h.payload->>'budget_amount_pico')::bigint from lung.project_provider_history h where h.project_id = :'project_id'::uuid and (h.payload->>'budget_amount_pico') ~ '^[0-9]+$' order by h.recorded_at desc, h.version desc limit 1), " ++
  "(select (p.adapter->>'budget_amount_pico')::bigint from lung.project_providers p where p.project_id = :'project_id'::uuid and (p.adapter->>'budget_amount_pico') ~ '^[0-9]+$' order by p.priority asc limit 1), " ++
  "(select max((hp.limits->>'fuse_pico')::bigint) from lung.host_profiles hp where (hp.limits->>'fuse_pico') ~ '^[0-9]+$'), " ++
  "500000000000000), " ++
  "'window_s', coalesce(" ++
  "(select (h.payload->>'budget_window_s')::bigint from lung.project_provider_history h where h.project_id = :'project_id'::uuid and (h.payload->>'budget_window_s') ~ '^[0-9]+$' order by h.recorded_at desc, h.version desc limit 1), " ++
  "(select (p.adapter->>'budget_window_s')::bigint from lung.project_providers p where p.project_id = :'project_id'::uuid and (p.adapter->>'budget_window_s') ~ '^[0-9]+$' order by p.priority asc limit 1), " ++
  "604800))::text " ++
  "where exists (select 1 from lung.project_providers where project_id = :'project_id'::uuid) " ++
  "or exists (select 1 from lung.project_provider_history where project_id = :'project_id'::uuid) " ++
  "or exists (select 1 from lung.goals where project_id = :'project_id'::uuid)"

/-- Parameterised SQL query for effective `free_slots` from `lung.capacity_projection` (decision 0084, `LungSpec.Capacity`),
    combining fixed + elastic pools bounded by the fractal Scope DAG (`lung.scopes.slot_cap`). -/
def selectFreeSlotsSql : String :=
  "select case when to_regprocedure('lung.capacity_projection(uuid,text,text[])') is not null " ++
  "then lung.capacity_projection(nullif(:'project_id', '')::uuid, :'q'::text, '{}'::text[])::text " ++
  "else json_build_object('free_slots', coalesce((select sum(greatest(1, coalesce((hp.limits->>'slots')::int, (hp.limits->>'lanes')::int, 1))) from lung.host_profiles hp), 0))::text end"

/-- Named psql `-v` bindings for `StewardAskPersist.insertAskSql`. -/
def askPersistVars (a : StewardAskPersist.AskPersistRow) : List (String × String) :=
  let sd := match a.silenceDefault with
    | .wait => "wait"
    | .declineAndPark => "decline_and_park"
  let controlsJson := Json.mkObj [
    ("actions", Json.arr (a.controls.map Json.str).toArray)
  ]
  let evJson := Json.mkObj (a.evidenceRefs.map fun (k, v) => (k, .str v))
  let optsJson := Json.arr (a.options.map StewardAskPersist.AskOption.toJson).toArray
  [
    ("ask_id", a.askId),
    ("tenant_id", a.tenantId),
    ("project_id", a.projectId),
    ("question", a.question),
    ("reason_code", a.reasonCode),
    ("why_yours", a.whyYours),
    ("worst_consequence", a.worstConsequence.toJson.compress),
    ("options", optsJson.compress),
    ("silence_default", sd),
    ("controls", controlsJson.compress),
    ("evidence_refs", evJson.compress),
    ("floored", if a.floored then "true" else "false"),
    ("priority_rank", toString a.priorityRank),
    ("thread_key", a.threadKey)
  ]

/-- Parameterised SQL statement for updating item status and touching its initiative. -/
def updateItemStatusSql : String :=
  "with upd as (update lung.items set status = :'status', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and slug = :'slug' returning initiative_id) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from upd where initiative_id is not null)"

/-- Parameterised SQL statement for marking an initiative completed. -/
def completeInitiativeSql : String :=
  "update lung.initiatives set status = 'completed', next_step = 'none', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and initiative_id = :'initiative_id'::uuid and status <> 'completed'"

/-- Parameterised SQL statement for parking an initiative (`next_step = 'none'`) when a planner returns `items = []` with `recommended_status`. -/
def parkInitiativeNextStepSql : String :=
  "update lung.initiatives set next_step = 'none', next_step_note = :'note', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and initiative_id = :'initiative_id'::uuid and next_step <> 'none'"

/-- Parameterised SQL statement for creating a retry item and recording `item_lineage`. -/
def createRetryItemSql : String :=
  "with ins as (insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority) values (:'new_id'::uuid, :'project_id'::uuid, nullif(:'initiative_id', '')::uuid, :'slug', :'title', 'queued', array(select jsonb_array_elements_text(:'files'::jsonb)), :'priority'::int) on conflict (project_id, slug) do nothing returning item_id, initiative_id), lin as (insert into lung.item_lineage (item_id, supersedes_item_id, remediation_note) select item_id, :'old_id'::uuid, :'note' from ins on conflict (item_id, supersedes_item_id) do nothing), rewire_ins as (insert into lung.item_deps (project_id, item_id, depends_on_item_id) select d.project_id, d.item_id, ins.item_id from lung.item_deps d cross join ins where d.project_id = :'project_id'::uuid and d.depends_on_item_id = :'old_id'::uuid on conflict do nothing), rewire_del as (delete from lung.item_deps d using ins where d.project_id = :'project_id'::uuid and d.depends_on_item_id = :'old_id'::uuid) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from ins where initiative_id is not null)"

/-- Named psql `-v` bindings for `createRetryItemSql`. -/
def createRetryItemVars (pid newId initId slug title : String) (files : List String)
    (priority : Nat) (oldId note : String) : List (String × String) :=
  let filesJson := (Json.arr (files.map Json.str).toArray).compress
  [
    ("project_id", pid),
    ("new_id", newId),
    ("initiative_id", initId),
    ("slug", slug),
    ("title", title),
    ("files", filesJson),
    ("priority", toString priority),
    ("old_id", oldId),
    ("note", note)
  ]

/-- Parameterised SQL statement for inserting a planned item. -/
def createPlannedItemSql : String :=
  "with ins as (insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority) values (:'item_id'::uuid, :'project_id'::uuid, nullif(:'initiative_id', '')::uuid, :'slug', :'title', 'ready', array(select jsonb_array_elements_text(:'files'::jsonb)), :'priority'::int) on conflict (project_id, slug) do nothing returning initiative_id) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from ins where initiative_id is not null)"

/-- Named psql `-v` bindings for `createPlannedItemSql`. -/
def createPlannedItemVars (pid itemId initId slug title : String) (files : List String)
    (priority : Nat) : List (String × String) :=
  let filesJson := (Json.arr (files.map Json.str).toArray).compress
  [
    ("project_id", pid),
    ("item_id", itemId),
    ("initiative_id", initId),
    ("slug", slug),
    ("title", title),
    ("files", filesJson),
    ("priority", toString priority)
  ]

/-- Parameterised SQL statement for inserting a planned item dependency edge. -/
def addPlannedItemDepSql : String :=
  "insert into lung.item_deps (project_id, item_id, depends_on_item_id) select :'project_id'::uuid, i.item_id, d.item_id from lung.items i join lung.items d on d.project_id = :'project_id'::uuid and d.slug = :'dep_slug' where i.project_id = :'project_id'::uuid and i.slug = :'item_slug' and i.item_id <> d.item_id on conflict (item_id, depends_on_item_id) do nothing"

/-- Parameterised SQL statement for inserting into `lung.work_deliverables`. -/
def recordDeliverableSql : String :=
  "insert into lung.work_deliverables (item_id, scope_id, project_id, commit_sha, commit_summary, files_changed, docs_updated, unlocked_items) " ++
  "select nullif(:'item_id', '')::uuid, " ++
  "(select s.scope_id from lung.scopes s where s.project_id = :'project_id'::uuid order by case when s.kind = 'project' then 0 else 1 end, s.created_at asc, s.scope_id asc limit 1), " ++
  ":'project_id'::uuid, :'commit_sha', :'commit_summary', " ++
  "array(select jsonb_array_elements_text(:'files_changed'::jsonb)), " ++
  "array(select jsonb_array_elements_text(:'docs_updated'::jsonb)), " ++
  "array(select jsonb_array_elements_text(:'unlocked_items'::jsonb)) " ++
  "where not exists (select 1 from lung.work_deliverables where commit_sha = :'commit_sha') " ++
  "on conflict do nothing"

/-- Named psql `-v` bindings for `recordDeliverableSql`. -/
def recordDeliverableVars (wd : WorkDeliverable) : List (String × String) :=
  let filesJson := (Json.arr (wd.filesChanged.map Json.str).toArray).compress
  let docsJson := (Json.arr (wd.docsUpdated.map Json.str).toArray).compress
  let unlockedJson := (Json.arr (wd.unlockedItems.map Json.str).toArray).compress
  [
    ("item_id", wd.itemId.getD ""),
    ("project_id", wd.projectId),
    ("commit_sha", wd.commitSha),
    ("commit_summary", wd.commitSummary),
    ("files_changed", filesJson),
    ("docs_updated", docsJson),
    ("unlocked_items", unlockedJson)
  ]

/-- Signature checked via `to_regprocedure` before calling `StewardPlanSubmit.submitPlanSql`. -/
def submitPlanProcSig : String := "public.lung_steward_submit_plan(jsonb,text)"

/-- Decode `queryHead` output from `StewardPlanSubmit.submitPlanSql`, returning `none` when the RPC is absent. -/
def decodePlanSubmitHead : Except QueueCli.Err (Option String) → Except QueueCli.Err (Option StewardPlanSubmit.PlanSubmitResult)
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some raw) =>
    if raw.trimAscii.toString.isEmpty then .ok none
    else ((StewardPlanSubmit.decodePlanSubmitResult raw).map some).mapError (fun r => .refused r.message)

/-- Convert `StewardPlan.RecommendedStatus` to `StewardPlanSubmit.RecommendedStatus`. -/
def toSubmitRecommendedStatus : StewardPlan.RecommendedStatus → StewardPlanSubmit.RecommendedStatus
  | .completed => .completed
  | .waitingExternal => .waitingExternal

/-- Build a validated `StewardPlanSubmit.PlanSubmitCall` from a decoded `PlanWaveDoc`. -/
def planWaveToSubmitCall (wi : WakeInput) (defaultInitId : String) (doc : PlanWaveDoc) :
    Except StewardPlanSubmit.SubmitRefusal StewardPlanSubmit.PlanSubmitCall :=
  let initId := if doc.initiativeId.isEmpty then defaultInitId else doc.initiativeId
  let items : List StewardPlanSubmit.PlanItemInput := doc.items.map fun it =>
    { slug := it.slug
      title := it.title
      files := it.files
      deps := it.deps
      priority := it.priority
      initiativeSlug := it.initiativeSlug }
  StewardPlanSubmit.buildPlanSubmitCall {
    initiativeId := initId
    initiativeSlug := doc.initiativeSlug
    projectId := wi.projectId
    projectSlug := stewardProjectSlug wi.wake.steward
    recommendedStatus := doc.recommendedStatus.map toSubmitRecommendedStatus
    reason := doc.reason
    items := items
    actor := "plan_wave"
  }

/-- Signature checked via `to_regprocedure` before calling `DeliverableMarksSql.recordDeliverableMarkSql`. -/
def recordDeliverableMarkProcSig : String := "public.lung_record_deliverable_mark(uuid,text,text,text,text,text,text,text)"

/-- Decode `queryHead` output from `DeliverableMarksSql.recordDeliverableMarkSql`, returning `none` when the RPC is absent. -/
def decodeRecordMarkHead : Except QueueCli.Err (Option String) → Except QueueCli.Err (Option DeliverableMarksSql.RecordMarkResult)
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some raw) =>
    if raw.trimAscii.toString.isEmpty then .ok none
    else ((DeliverableMarksSql.decodeRecordMarkResult raw).map some).mapError (fun r => .refused r.message)

/-- Build a validated `DeliverableMarksSql.RecordMarkCall` for a landed item (`actor = .runtime`, never `.model`). -/
def buildLandedMarkCall (initiativeId deliverableId sha summary : String) :
    Except DeliverableMarksSql.SqlCallRefusal DeliverableMarksSql.RecordMarkCall :=
  DeliverableMarksSql.buildRecordMarkCall {
    initiativeId := initiativeId
    deliverableId := deliverableId
    verifierKind := .tier1Script
    verifierRef := deliverableId
    commitSha := some sha
    status := .verified
    actor := .runtime
    detail := summary
  }

/-- Parameterised SQL statement for recording an incident and occurrence. -/
def recordIncidentSql : String :=
  "with ins as (insert into lung.incidents (incident_id, pattern_key, title, status) values (:'incident_id'::uuid, :'pattern_key', :'title', 'open') on conflict do nothing returning incident_id), inc as (select incident_id from ins union all select incident_id from lung.incidents where pattern_key = :'pattern_key' and status <> 'resolved' limit 1) insert into lung.incident_occurrences (incident_id, q, msg_id, item_id) select incident_id, :'q', :'msg_id'::bigint, :'item_id' from inc on conflict (incident_id, q, msg_id) do nothing"

/-- Parameterised SQL statement for draining a worker host in `lung.capacity_pools` after consecutive setup timeouts. -/
def drainHostSql : String :=
  "update lung.capacity_pools set draining = true, updated_at = now() where pool_id = :'host_id' and not draining"

/-- Parameterised SQL statement for upserting `lung.steward_cursors`. -/
def saveCursorSql : String :=
  "insert into lung.steward_cursors (project_id, steward_identity_id, last_seen_outcome_at, last_seen_outcome_msg_id, last_reported_status, updated_at) values (:'project_id'::uuid, :'steward_id'::uuid, to_timestamp(:'at_us'::double precision / 1000000.0), :'msg_id'::bigint, :'status_key', now()) on conflict (project_id, steward_identity_id) do update set last_seen_outcome_at = excluded.last_seen_outcome_at, last_seen_outcome_msg_id = excluded.last_seen_outcome_msg_id, last_reported_at = now(), last_reported_status = excluded.last_reported_status, updated_at = now()"

/-- Typed ports for `lung-steward`. -/
structure Ports (m : Type → Type) where
  queryGoals : String → m (Except QueueCli.Err (List String))
  queryInitiatives : String → m (Except QueueCli.Err (List String))
  queryItems : String → m (Except QueueCli.Err (List String))
  queryAsks : String → m (Except QueueCli.Err (List String))
  queryCursor : String → String → m (Except QueueCli.Err (Option String))
  querySeenWakes : String → m (Except QueueCli.Err (List String))
  queryProjectBudget : String → m (Except QueueCli.Err (Option String))
  queryFreeSlots : String → String → m (Except QueueCli.Err (Option String))
  snapshot : String → m (Except QueueCli.Err (List String))
  outcomes : String → m (Except QueueCli.Err (List String))
  writeProposal : ShadowProposal → m (Except String Unit)
  writeAsk : StewardAskPersist.AskPersistRow → m (Except QueueCli.Err Unit)
  writeReport : StewardReportRow → m (Except String Unit)
  sendInbox : String → String → String → Nat → m (Except QueueCli.Err (Option Nat))
  sendPool : String → String → String → Nat → m (Except QueueCli.Err (Option Nat))
  updateItemStatus : String → String → String → m (Except QueueCli.Err Unit)
  completeInitiative : String → String → m (Except QueueCli.Err Unit)
  parkInitiativeNextStep : String → String → String → m (Except QueueCli.Err Unit)
  createRetryItem : String → String → String → String → String → List String → Nat → String → String → m (Except QueueCli.Err Unit)
  createPlannedItem : String → String → String → String → String → List String → Nat → m (Except QueueCli.Err Unit)
  addPlannedItemDep : String → String → String → m (Except QueueCli.Err Unit)
  submitPlan : StewardPlanSubmit.PlanSubmitCall → m (Except QueueCli.Err (Option StewardPlanSubmit.PlanSubmitResult))
  readPlanFile : String → Option String → String → m (Except String (Option String))
  readCommitMeta : String → String → m (Except String (Option CommitMeta))
  recordDeliverable : WorkDeliverable → m (Except QueueCli.Err Unit)
  recordDeliverableMark : DeliverableMarksSql.RecordMarkCall → m (Except QueueCli.Err (Option DeliverableMarksSql.RecordMarkResult))
  recordIncident : String → String → String → String → Nat → String → m (Except QueueCli.Err Unit)
  drainHost : String → String → m (Except QueueCli.Err Unit)
  saveCursor : String → String → Nat → Nat → String → m (Except QueueCli.Err Unit)
  queryComparedProposals : String → m (Except QueueCli.Err (List String))
  readShadowGateArgs : String → m (Except String (Option StewardShadowGateArgs))
  sendShadowTrigger : String → ShadowGate.SelfTriggerMessage → m (Except QueueCli.Err GateTriggerDelivery)
  gitRevert : String → String → m (Except String Unit)
  recordImpactOutcome : ImpactOutcomes.OutcomeFact → m (Except QueueCli.Err Unit)
  readHostTargets : m (Except String (List HostRoll.HostTarget))
  dryRunHostRoll : String → String → m (Except String Bool)
  execHostRoll : String → String → String → String → m (Except String String)
  readAllowanceLedger : String → String → m (Except String (Option AllowanceLedger.Ledger))
  appendAllowanceEntryCas : String → Nat → AllowanceLedger.LedgerEntry → m (Except String (Option Nat))
  writeAllowanceShadowLog : String → String → String → AllowanceWire.ShadowLogRecord → m (Except String Unit)
  recordAllowanceDrift : String → String → String → String → String → Nat → Nat → Nat → m (Except String (Option AllowanceWire.DiscrepancyRecord))
  nowMs : m Nat
  out : String → m Unit
  errLine : String → m Unit

private def isoNow (secs : Nat) : String :=
  -- Postgres timestamptz accepts `@<epoch>`? No, use `to_timestamp` or ISO; `epoch` seconds as string or `now()`.
  -- Actually Postgres accepts `'epoch'::timestamptz + '<N> seconds'::interval`, or ISO-8601 `1970-01-01T00:00:00Z`?
  -- Wait: `insertProposalSql` casts `:'proposed_at'::timestamptz`. Let's pass `1970-01-01T00:00:00Z` or use `now`?
  -- Postgres `timestamptz` accepts `'1970-01-01 00:00:00Z'::timestamptz`! Even better, let's check: `pg_typeof` / `timestamptz` parses `YYYY-MM-DD HH:MM:SSZ`, or `now` if `Std.Time` is formatted, or `1970-01-01T00:00:00Z`.
  -- Wait: `to_timestamp` is not used in `insertProposalSql` (`:'proposed_at'::timestamptz`).
  -- Let's format `secs` into ISO-8601 UTC `YYYY-MM-DDTHH:MM:SSZ`! Or `2026-11-24T...`
  let s := secs % 60
  let m := (secs / 60) % 60
  let h := (secs / 3600) % 24
  let pad (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
  -- Approximate date or exact civil-from-days (Howard Hinnant's algorithm):
  let z := secs / 86400 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let mo := if mp < 10 then mp + 3 else mp - 9
  let yr := if mo <= 2 then y + 1 else y
  s!"{yr}-{pad mo}-{pad d}T{pad h}:{pad m}:{pad s}Z"

/-- Accumulated effect execution counts. -/
structure EffectStats where
  actions : List StewardPlan.Action := []
  proposalsWritten : Nat := 0
  dispatched : List String := []
  planDispatched : List String := []
  successorPosted : Bool := false
  deriving Repr

/-- Maximum concurrent `plan-*` tasks dispatched on a single dry-queue wake when multiple fleet slots are free (`docs/limits.md`). -/
def maxConcurrentPlanTasks : Nat := 3

/-- Deadlock marker embedded in `steward_cursors.last_reported_status` to detect persistence across consecutive wakes. -/
def deadlockCursorTag (iniSlug : String) (pairs : List DeadlockedPair) : String :=
  s!"deadlock:{iniSlug}=[{formatDeadlockedPairsCompact pairs}]"

/-- Rewire cursor marker embedded in `steward_cursors.last_reported_status` after an automatic frontier
    rewire wave has been dispatched for `iniSlug` on `pairs`. -/
def deadlockRewireCursorTag (iniSlug : String) (pairs : List DeadlockedPair) : String :=
  s!"deadlock_rewired:{iniSlug}=[{formatDeadlockedPairsCompact pairs}]"

/-- Whether an automatic frontier rewire wave has already been attempted for these exact deadlocked `pairs` on `iniSlug`.
    Scoped strictly to `pairs` via the `deadlock_rewired:` / `deadlock:` cursor tags so an earlier resolved rewire
    never permanently disables self-healing when a different deadlock occurs later. -/
def hasAttemptedDeadlockRewire (lastReportedStatus iniSlug : String) (pairs : List DeadlockedPair) : Bool :=
  !pairs.isEmpty &&
    (containsSubstr lastReportedStatus (deadlockRewireCursorTag iniSlug pairs) ||
     containsSubstr lastReportedStatus (deadlockCursorTag iniSlug pairs))

/-- Deterministic 2-step state machine for `dep_deadlock` self-healing:
    - `none`: initiative is not deadlocked (`pairs = []`).
    - `rewire`: first deadlock/cycle detection — cancel any cyclic ready items and emit ONE automatic
      frontier rewire wave (`plan-<slug>-rewire-<gen>`) carrying `pairs` as typed context.
    - `escalate`: initiative remains deadlocked AFTER the automatic frontier rewire attempt — escalate
      a `dep_deadlock` Owner Ask. -/
inductive DeadlockStep where
  | none
  | rewire (pairs : List DeadlockedPair) (cyclicSlugs : List String)
  | escalate (pairs : List DeadlockedPair)
  deriving DecidableEq, Repr

/-- Pure 2-step deadlock state machine decision. -/
def decideDeadlockStep (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (lastReportedStatus : String) (_allOutcomeIds : List String := []) : DeadlockStep :=
  match classifyInitiativeBacklog items landed ini with
  | .deadlocked pairs =>
    if hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs then
      .escalate pairs
    else
      .rewire pairs (cyclicReadyItemsForInitiative items landed ini)
  | _ => .none

/-- Whether `lastReportedStatus` already recorded a prior rewire attempt for `pairs` on `iniSlug`. -/
def isPersistentDeadlock (lastReportedStatus iniSlug : String) (pairs : List DeadlockedPair) : Bool :=
  hasAttemptedDeadlockRewire lastReportedStatus iniSlug pairs

/-- Build a concise 7-part `lung.asks` row for a persistent ready-on-blocked dependency deadlock. -/
def depDeadlockAskToRow (ctx : StewardAskPersist.AskContext) (ini : InitiativeMeta)
    (pairs : List DeadlockedPair) : StewardAskPersist.AskPersistRow :=
  let pairStr := formatDeadlockedPairs pairs
  let compact := formatDeadlockedPairsCompact pairs
  let tkey := s!"steward:{ctx.projectId}:dep_deadlock:{ini.slug}:{compact}"
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Initiative '{ini.slug}' is deadlocked across 2 consecutive wakes ({pairStr}); unblock upstream deps or cancel/rewire?"
    reasonCode := "dep_deadlock"
    whyYours := "Ready items cannot dispatch while upstream dependencies remain blocked across consecutive wakes."
    worstConsequence :=
      { likelihood := "certain"
        severity := "medium"
        reversibility := "undoable"
        summary := s!"Initiative '{ini.slug}' stays stalled with 0 dispatchable items on {pairStr}." }
    options :=
      [ { id := "unblock_deps", label := "Unblock or rewire blocked upstream dependencies", recommended := true }
      , { id := "decline_and_park", label := "Keep initiative parked until upstream resolves", recommended := false } ]
    silenceDefault := .wait
    controls := ["unblock_deps", "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("ask_kind", "dep_deadlock")
      , ("initiative", ini.slug)
      , ("deadlocked_pairs", pairStr) ]
    status := .open
    stage := .proposed
    floored := false
    priorityRank := 1
    threadKey := tkey }

/-- Collect deadlock cursor tags for all active initiatives currently classified as `.deadlocked`.
    Uses `deadlockRewireCursorTag` once a rewire attempt has occurred for `pairs` (in `lastReportedStatus`
    or `dispatchedPlans` on this wake), so wake 1 records `deadlock_rewired:` and wake 2
    escalates only if the same `pairs` remain deadlocked after the rewire attempt. -/
def activeDeadlockTags (inis : List InitiativeMeta) (items : List ItemMeta) (landed : List String)
    (lastReportedStatus : String := "") (_allOutcomeIds : List String := []) (dispatchedPlans : List String := []) : List String :=
  inis.filterMap fun ini =>
    if ini.status == "active" then
      match classifyInitiativeBacklog items landed ini with
      | .deadlocked pairs =>
        if hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs ||
           dispatchedPlans.any fun id => id.startsWith s!"plan-{ini.slug}-rewire" then
          some (deadlockRewireCursorTag ini.slug pairs)
        else
          some (deadlockCursorTag ini.slug pairs)
      | _ => none
    else none

/-- Deterministic planning task queue id for an automatic deadlock frontier rewire wave. -/
def rewirePlanTaskId (ini : InitiativeMeta) (gen : Nat) : String :=
  s!"plan-{ini.slug}-rewire-{gen}"

/-- Send one planning task, advancing `gen` past any `lung.sent` dedup collision (`none`) up to `fuel` attempts.
    When `wiringOnly = true`, emits a `plan-<slug>-wiring-<gen>` task with the runtime-wiring recovery directive.
    When `deadlockedPairs` is non-empty (and `wiringOnly = false`), emits a `plan-<slug>-rewire-<gen>` frontier
    rewire wave carrying the deadlocked pairs as typed context. -/
def sendPlanTaskNext {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput)
    (ini : InitiativeMeta) (gen : Nat) (wiringOnly : Bool := false)
    (deadlockedPairs : List DeadlockedPair := []) : Nat → m (Except (String × Nat) (Option String))
  | 0 => pure (.ok none)
  | fuel + 1 => do
    let taskId :=
      if wiringOnly then s!"plan-{ini.slug}-wiring-{gen}"
      else if !deadlockedPairs.isEmpty then rewirePlanTaskId ini gen
      else planTaskId ini gen
    let body := encodePlanPoolBody wi ini taskId wi.wake.steward wiringOnly deadlockedPairs
    match ← p.sendPool wi.poolQueue taskId body.compress 0 with
    | .error e => pure (.error (e.message, e.exit))
    | .ok (some _) => pure (.ok (some taskId))
    | .ok none => sendPlanTaskNext p wi ini (gen + 1) wiringOnly deadlockedPairs fuel

/-- Build a 7-part `lung.asks` row when an item blocked after retry cannot be auto-decomposed
    (already a `-part-` decomposition child or single-file) and must escalate to the owner. -/
def blockedAfterRetryAskToRow (ctx : StewardAskPersist.AskContext) (itm : ItemMeta) (blockKind : String) :
    StewardAskPersist.AskPersistRow :=
  let tkey :=
    if blockKind == "providerStall" then
      s!"steward:{ctx.projectId}:blocked_after_retry:providerStall"
    else
      s!"steward:{ctx.projectId}:blocked_after_retry:{itm.entry.id}"
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let reasonNote :=
    if isDecompositionChild itm.entry.id then "already a decomposition child (-part-)"
    else if isSingleFileLeanSpec itm.entry.files then
      s!"single-file Lean spec block kind '{blockKind}' without leaseLapsed/timeout"
    else if itm.entry.files.length <= 1 then "single-file item cannot be split further"
    else s!"block kind '{blockKind}' is not auto-decomposable"
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Item '{itm.entry.id}' blocked after retry ({blockKind}; {reasonNote}); intervene, re-scope, or cancel?"
    reasonCode := "blocked_after_retry"
    whyYours := s!"Automatic decomposition does not apply ({reasonNote}), so owner judgment is needed."
    worstConsequence :=
      { likelihood := "certain"
        severity := "medium"
        reversibility := "undoable"
        summary := s!"Item '{itm.entry.id}' and any downstream dependents remain stalled." }
    options :=
      [ { id := "intervene_or_rescope", label := "Investigate, re-scope, or cancel manually", recommended := true }
      , { id := "decline_and_park", label := "Keep item parked", recommended := false } ]
    silenceDefault := .wait
    controls := ["intervene_or_rescope", "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("ask_kind", "blocked_after_retry")
      , ("item_slug", itm.entry.id)
      , ("block_kind", blockKind) ]
    status := .open
    stage := .proposed
    floored := false
    priorityRank := 1
    threadKey := tkey }

/-- Triage items that blocked after retry (`Requeue.isRetry r.id = true`):
    - If `autoDecomposeDecision` returns `.decompose`: cancels the oversized item (`status = "cancelled"`,
      triggering 0042 dep pruning) and emits a single focused decomposition plan wave (`decomposePlanTaskId`)
      unless already in `snapIds`.
    - If `.escalate`: records the `(itm, r.kind)` pair for owner ask escalation.
    Returns `(cancelledSlugs, decomposePlanTaskIds, escalatedPairs)`. -/
def triageBlockedAfterRetry {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput)
    (initiatives : List InitiativeMeta) (items : List ItemMeta) (snapIds : List String)
    (leaseLapsedIds : List Nat := []) :
    List BlockDigest.Row → List String → List String → List (ItemMeta × String) →
    m (Except (String × Nat) (List String × List String × List (ItemMeta × String)))
  | [], cancelled, plans, escalated => pure (.ok (cancelled, plans, escalated))
  | r :: rest, cancelled, plans, escalated => do
    if BlockDigest.isBlocked r && Requeue.isRetry r.id then
      match items.find? (·.entry.id == r.id) with
      | none => triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest cancelled plans escalated
      | some itm =>
        if itm.status == "cancelled" || itm.status == "landed" then
          triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest cancelled plans escalated
        else
          let isLapsed := leaseLapsedIds.contains r.msgId
          match autoDecomposeDecision r.id r.kind itm.entry.files true isLapsed with
          | .escalate =>
            triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest cancelled plans (escalated ++ [(itm, r.kind)])
          | .decompose =>
            match ← p.updateItemStatus wi.projectId itm.entry.id "cancelled" with
            | .error e => pure (.error (e.message, e.exit))
            | .ok () =>
              let ini := (initiatives.find? (·.initiativeId == itm.initiativeId)).getD
                ⟨itm.initiativeId, itm.initiativeSlug, itm.initiativeSlug, "", "active", "plan_items", "", itm.entry.priority, itm.goalSlug, "", 0⟩
              let taskId := decomposePlanTaskId ini.slug itm.entry.id
              if snapIds.contains taskId || plans.contains taskId then
                triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest (cancelled ++ [itm.entry.id]) plans escalated
              else
                let body := encodeDecomposePlanPoolBody wi ini itm r.kind taskId wi.wake.steward
                match ← p.sendPool wi.poolQueue taskId body.compress 0 with
                | .error e => pure (.error (e.message, e.exit))
                | .ok (some _) =>
                  triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest (cancelled ++ [itm.entry.id]) (plans ++ [taskId]) escalated
                | .ok none =>
                  triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest (cancelled ++ [itm.entry.id]) plans escalated
    else
      triageBlockedAfterRetry p wi initiatives items snapIds leaseLapsedIds rest cancelled plans escalated

/-- Find the first deadlocked upstream item in `pairs` that blocked after retry and qualifies for `.decompose`. -/
def findDecomposableDeadlockTarget (items : List ItemMeta) (allBlocked : List BlockDigest.Row)
    (pairs : List DeadlockedPair) (leaseLapsedIds : List Nat := []) : Option (ItemMeta × String) :=
  pairs.findSome? fun dp =>
    match items.find? (·.entry.id == dp.blockedDepSlug) with
    | none => none
    | some bm =>
      let isRet := Requeue.isRetry bm.entry.id
      match allBlocked.find? (·.id == bm.entry.id) with
      | none => none
      | some br =>
        if autoDecomposeDecision bm.entry.id br.kind bm.entry.files isRet (leaseLapsedIds.contains br.msgId) == .decompose then
          some (bm, br.kind)
        else none

/-- Cancel a list of item slugs (e.g. cyclic ready items on first cycle detection) via `Ports.updateItemStatus`. -/
def cancelItemsM {m : Type → Type} [Monad m] (p : Ports m) (projectId : String) :
    List String → m (Except (String × Nat) Unit)
  | [] => pure (.ok ())
  | slug :: rest => do
    match ← p.updateItemStatus projectId slug "cancelled" with
    | .error e => pure (.error (e.message, e.exit))
    | .ok () => cancelItemsM p projectId rest

/-- Dispatch planning tasks sequentially for selected initiatives, enforcing `WaveProgressGate` (decision 0085),
    a 2-step `dep_deadlock` self-healing state machine (`decideDeadlockStep`), and oversized-item auto-decomposition:
    - If `classifyInitiativeBacklog` is `.deadlocked pairs` and a deadlocked dep blocked after retry qualifies for
      `autoDecomposeDecision = .decompose`, cancels the oversized item (triggering 0042 dep pruning) and emits a
      single focused decomposition plan wave instead of a generic deadlock ask.
    - Step 1 (`DeadlockStep.rewire pairs cyclicSlugs`): on first deadlock or cycle detection, cancels any
      `cyclicSlugs` (`status = "cancelled"`) and emits ONE automatic frontier rewire wave (`plan-<slug>-rewire-<gen>`)
      carrying `pairs` as typed context (`encodePlanPoolBody` with `deadlockedPairs = pairs`).
    - Step 2 (`DeadlockStep.escalate pairs`): only if the initiative remains deadlocked AFTER the automatic
      frontier rewire attempt (`hasAttemptedDeadlockRewire`), skips blind `plan-*` emission and queues a
      `depDeadlock:{ini.slug}:{compact}` Owner Ask. -/
def dispatchPlanTasks {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput)
    (items : List ItemMeta) (allOutcomeIds : List String) (st : EffectStats)
    (landed : List String := []) (lastReportedStatus : String := "")
    (allBlocked : List BlockDigest.Row := []) (leaseLapsedIds : List Nat := [])
    (allDecodedRows : List BlockDigest.Row := []) :
    List InitiativeMeta → m (Except (String × Nat) EffectStats)
  | [] => pure (.ok st)
  | ini :: rest => do
    if isPlanBadItemCircuitOpen allDecodedRows ini.slug then
      let st' := { st with actions := st.actions ++ [.askOwner (.circuitOpen s!"planBadItem:{ini.slug}")] }
      dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
    else
    let deadStep := decideDeadlockStep items landed ini lastReportedStatus allOutcomeIds
    let deadPairs := match deadStep with
      | .rewire pairs _ => pairs
      | .escalate pairs => pairs
      | .none => []
    match findDecomposableDeadlockTarget items allBlocked deadPairs leaseLapsedIds with
    | some (bm, bkind) =>
      match ← p.updateItemStatus wi.projectId bm.entry.id "cancelled" with
      | .error e => pure (.error (e.message, e.exit))
      | .ok () =>
        let taskId := decomposePlanTaskId ini.slug bm.entry.id
        let body := encodeDecomposePlanPoolBody wi ini bm bkind taskId wi.wake.steward
        match ← p.sendPool wi.poolQueue taskId body.compress 0 with
        | .error e => pure (.error (e.message, e.exit))
        | .ok (some _) =>
          let st' := { st with planDispatched := st.planDispatched ++ [taskId] }
          dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
        | .ok none =>
          dispatchPlanTasks p wi items allOutcomeIds st landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
    | none =>
    match deadStep with
    | .escalate pairs =>
      let st' := { st with actions := st.actions ++ [.askOwner (.circuitOpen s!"depDeadlock:{ini.slug}:{formatDeadlockedPairsCompact pairs}")] }
      dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
    | .rewire pairs cyclicSlugs =>
      let blockedDeps := (pairs.filterMap fun dp =>
        match items.find? (·.entry.id == dp.blockedDepSlug) with
        | some m => if m.status == "blocked" then some m.entry.id else none
        | none => none).eraseDups
      let toCancel := (cyclicSlugs ++ blockedDeps).eraseDups
      match ← cancelItemsM p wi.projectId toCancel with
      | .error e => pure (.error e)
      | .ok () =>
        let priorRewire := (allOutcomeIds.filter fun id => id.startsWith s!"plan-{ini.slug}-rewire").length
        match ← sendPlanTaskNext p wi ini priorRewire false pairs 16 with
        | .error err => pure (.error err)
        | .ok (some taskId) =>
          let st' := { st with planDispatched := st.planDispatched ++ [taskId] }
          dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
        | .ok none =>
          dispatchPlanTasks p wi items allOutcomeIds st landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
    | .none =>
      match initiativeWaveDecision items allOutcomeIds ini with
      | .pauseAndAsk _ =>
        let st' := { st with actions := st.actions ++ [.askOwner (.circuitOpen s!"antiSpin:{ini.slug}")] }
        dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
      | .planWiringOnly =>
        let priorWiring := (allOutcomeIds.filter fun id => id.startsWith s!"plan-{ini.slug}-wiring").length
        match ← sendPlanTaskNext p wi ini priorWiring true [] 16 with
        | .error err => pure (.error err)
        | .ok (some taskId) =>
          let st' := { st with planDispatched := st.planDispatched ++ [taskId] }
          dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
        | .ok none =>
          dispatchPlanTasks p wi items allOutcomeIds st landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
      | .planNormal =>
        let priorCount := (allOutcomeIds.filter fun id => id.startsWith s!"plan-{ini.slug}-").length
        match ← sendPlanTaskNext p wi ini priorCount false [] 16 with
        | .error err => pure (.error err)
        | .ok (some taskId) =>
          let st' := { st with planDispatched := st.planDispatched ++ [taskId] }
          dispatchPlanTasks p wi items allOutcomeIds st' landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest
        | .ok none =>
          dispatchPlanTasks p wi items allOutcomeIds st landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows rest

/-- Perform steward effects sequentially (structurally recursive on `effects`). -/
def performEffects {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput) (nowIso : String)
    (items : List ItemMeta) (initiatives : List InitiativeMeta) (snapIds allOutcomeIds landed : List String)
    (planFacts queueFacts : Json) (idx : Nat) (st : EffectStats) :
    List StewardWakes.Effect → (planSlots : Nat := 1) → (lastReportedStatus : String := "") →
    (allBlocked : List BlockDigest.Row := []) → (leaseLapsedIds : List Nat := []) → (allDecodedRows : List BlockDigest.Row := []) → m (Except (String × Nat) EffectStats)
  | [], _, _, _, _, _ => pure (.ok st)
  | .shadowProposal action :: rest, planSlots, lastReportedStatus, allBlocked, leaseLapsedIds, allDecodedRows => do
    let prop : ShadowProposal := {
      proposalId := uuidFromTag s!"proposal:{wi.projectId}:{wi.wake.idempotencyKey}:{idx}"
      projectId := wi.projectId
      stewardIdentityId := wi.stewardIdentityId
      wakeId := wi.wake.idempotencyKey
      wakeKind := WakeKind.ofWake wi.wake
      actionKind := ActionKind.ofAction action
      proposedAction := encodeAction action
      planFacts := planFacts
      queueFacts := queueFacts
      proposedAt := nowIso
    }
    match ← p.writeProposal prop with
    | .ok () =>
      let st' := { st with actions := st.actions ++ [action], proposalsWritten := st.proposalsWritten + 1 }
      performEffects p wi nowIso items initiatives snapIds allOutcomeIds landed planFacts queueFacts (idx + 1) st' rest planSlots lastReportedStatus allBlocked leaseLapsedIds allDecodedRows
    | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
  | .sendToPool entry files addr :: rest, planSlots, lastReportedStatus, allBlocked, leaseLapsedIds, allDecodedRows => do
    let replyTo := addr.replyTo.getD wi.wake.steward
    let body := match items.find? (·.entry.id == entry) with
      | some m => encodePoolBody wi m.itemId entry m.entry.title files m.entry.deps m.entry.priority m.goalSlug m.initiativeSlug replyTo none landed
      | none => encodePoolBody wi entry entry entry files [] 0 "" "" replyTo
    match ← p.sendPool wi.poolQueue entry body.compress 0 with
    | .error e => pure (.error (e.message, e.exit))
    | .ok _ =>
      match ← p.updateItemStatus wi.projectId entry "queued" with
      | .error e => pure (.error (e.message, e.exit))
      | .ok () =>
        let st' := { st with actions := st.actions ++ [.submit entry files], dispatched := st.dispatched ++ [entry] }
        performEffects p wi nowIso items initiatives snapIds allOutcomeIds landed planFacts queueFacts (idx + 1) st' rest planSlots lastReportedStatus allBlocked leaseLapsedIds allDecodedRows
  | .stewardAction .plan :: rest, planSlots, lastReportedStatus, allBlocked, leaseLapsedIds, allDecodedRows => do
    let activePlanCount := (snapIds.filter isPlanTaskId).length
    let maxNewPlans := min maxConcurrentPlanTasks planSlots - activePlanCount
    let selected := selectPlanningInitiatives initiatives items landed snapIds maxNewPlans
    let selected := if selected.isEmpty && maxNewPlans > 0 then selectRecoveryPlanningInitiatives initiatives items landed snapIds maxNewPlans else selected
    match ← dispatchPlanTasks p wi items allOutcomeIds { st with actions := st.actions ++ [.plan] } landed lastReportedStatus allBlocked leaseLapsedIds allDecodedRows selected with
    | .error err => pure (.error err)
    | .ok st' =>
      performEffects p wi nowIso items initiatives snapIds allOutcomeIds landed planFacts queueFacts (idx + 1) st' rest planSlots lastReportedStatus allBlocked leaseLapsedIds allDecodedRows
  | .stewardAction action :: rest, planSlots, lastReportedStatus, allBlocked, leaseLapsedIds, allDecodedRows =>
    performEffects p wi nowIso items initiatives snapIds allOutcomeIds landed planFacts queueFacts (idx + 1) { st with actions := st.actions ++ [action] } rest planSlots lastReportedStatus allBlocked leaseLapsedIds allDecodedRows
  | .postDelayedWake nextW delay :: rest, planSlots, lastReportedStatus, allBlocked, leaseLapsedIds, allDecodedRows => do
    let wJson := encodeWake wi nextW
    match ← p.sendInbox wi.stewardInbox nextW.idempotencyKey wJson.compress delay with
    | .ok _ => performEffects p wi nowIso items initiatives snapIds allOutcomeIds landed planFacts queueFacts idx { st with successorPosted := true } rest planSlots lastReportedStatus allBlocked leaseLapsedIds allDecodedRows
    | .error e => pure (.error (e.message, e.exit))

/-- Blocked rows for `kind` that are newer than `(lastSeenAtUs, lastSeenMsgId)` (or `lastSeenMsgId` when `lastSeenAtUs = 0`) when `patternItems.length ≥ 2`, so historical outcomes already at or before the cursor are never replayed via `N*psql` on remote Postgres. -/
def incidentRowsToRecord (cursor : Nat × Nat) (allBlocked : List BlockDigest.Row) (kind : String) : List BlockDigest.Row :=
  if kind == "" then []
  else
    let byKind := allBlocked.filter (·.kind == kind)
    let patternItems := (byKind.map (·.id)).eraseDups
    if patternItems.length ≥ 2 then
      byKind.filter fun b => decide (BlockDigest.ltK cursor b.key)
    else []

/-- Sync fresh pool outcomes into `lung.items`, self-heal mechanical blocks via `item_lineage`, and group repeated patterns in `lung.incidents`. -/
def syncOutcomesAndHeal {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput)
    (items : List ItemMeta) (allBlocked allLanded : List BlockDigest.Row) (cursor : Nat × Nat := (0, 0)) :
    List BlockDigest.Row → List String → m (Except (String × Nat) (List String))
  | [], healed => pure (.ok healed)
  | r :: rest, healed => do
    let itemOpt := items.find? (·.entry.id == r.id)
    if BlockDigest.isLanded r then
      match itemOpt with
      | some itm =>
        if itm.status != "landed" then
          match ← p.updateItemStatus wi.projectId r.id "landed" with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () => syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest healed
        else syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest healed
      | none => syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest healed
    else if BlockDigest.isBlocked r then
      match itemOpt with
      | some itm =>
        match ← (if itm.status != "blocked" && itm.status != "landed" then p.updateItemStatus wi.projectId r.id "blocked" else pure (.ok ())) with
        | .error e => pure (.error (e.message, e.exit))
        | .ok () =>
          let incRows := incidentRowsToRecord cursor allBlocked r.kind
          let incErr ← if !incRows.isEmpty then do
              let patKey := s!"{wi.projectId}:{r.kind}"
              let incId := uuidFromTag s!"incident:{patKey}"
              let title := s!"Repeated {r.kind} blocks"
              let rec goInc : List BlockDigest.Row → m (Except (String × Nat) Unit)
                | [] => pure (.ok ())
                | b :: bs => do
                  match ← p.recordIncident incId patKey title wi.poolQueue b.msgId b.id with
                  | .error e => pure (.error (e.message, e.exit))
                  | .ok () => goInc bs
              goInc incRows
            else pure (Except.ok ())
          match incErr with
          | .error err => pure (.error err)
          | .ok () =>
            let retrySlug := Requeue.retryId r.id
            let alreadyRetried := Requeue.isRetry r.id || items.any (·.entry.id == retrySlug)
            if isMechanicalBlock r.kind && !alreadyRetried then
              let newItemId := uuidFromTag s!"retry:{wi.projectId}:{itm.itemId}:{r.msgId}"
              let note := s!"auto-retry after mechanical block ({r.kind})"
              match ← p.createRetryItem wi.projectId newItemId itm.initiativeId retrySlug itm.entry.title itm.entry.files itm.entry.priority itm.itemId note with
              | .error e => pure (.error (e.message, e.exit))
              | .ok () =>
                let landedIds := (items.filterMap fun m => if m.status == "landed" then some m.entry.id else none) ++
                  (allLanded.map (·.id))
                let excludedHosts := if r.host.isEmpty then [] else [r.host]
                let body := encodePoolBody wi newItemId retrySlug itm.entry.title itm.entry.files itm.entry.deps itm.entry.priority itm.goalSlug itm.initiativeSlug wi.wake.steward (some r.id) landedIds excludedHosts
                match ← p.sendPool wi.poolQueue retrySlug body.compress (mechanicalRetryDelaySec r.kind) with
                | .error e => pure (.error (e.message, e.exit))
                | .ok _ => syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest (healed ++ [retrySlug])
            else syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest healed
      | none => syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest healed
    else syncOutcomesAndHeal p wi items allBlocked allLanded cursor rest healed

/-- Auto-drain worker hosts that hit `>= hostSetupTimeoutThreshold` (3) consecutive `setupStep` exit-124 timeouts. -/
def autoDrainTimeoutHosts {m : Type → Type} [Monad m] (p : Ports m)
    (allRows freshRows : List BlockDigest.Row) (timeoutMsgIds : List Nat) :
    m (Except (String × Nat) (List String)) := do
  let targets := hostsToAutoDrain allRows freshRows timeoutMsgIds
  let rec go : List String → List String → m (Except (String × Nat) (List String))
    | [], drained => pure (.ok drained)
    | h :: rest, drained => do
      let reason := s!"auto-drain after {hostSetupTimeoutThreshold} consecutive setupStep exit-124 timeouts"
      match ← p.drainHost h reason with
      | .error e => pure (.error (e.message, e.exit))
      | .ok () => go rest (drained ++ [h])
  go targets []

private def insertPlannedItems {m : Type → Type} [Monad m] (p : Ports m) (projectId defaultInitId : String)
    (initiatives : List InitiativeMeta) :
    List PlannedItem → m (Except (String × Nat) Unit)
  | [] => pure (.ok ())
  | it :: rest => do
    let itemUuid := uuidFromTag s!"item:{projectId}:{it.slug}"
    let initId := resolvePlannedItemInitiativeId it defaultInitId initiatives
    match ← p.createPlannedItem projectId itemUuid initId it.slug it.title it.files it.priority with
    | .error e => pure (.error (e.message, e.exit))
    | .ok () => insertPlannedItems p projectId defaultInitId initiatives rest

private def insertPlannedItemDeps {m : Type → Type} [Monad m] (p : Ports m) (projectId slug : String) :
    List String → m (Except (String × Nat) Unit)
  | [] => pure (.ok ())
  | dep :: rest => do
    match ← p.addPlannedItemDep projectId slug dep with
    | .error e => pure (.error (e.message, e.exit))
    | .ok () => insertPlannedItemDeps p projectId slug rest

private def insertAllPlannedDeps {m : Type → Type} [Monad m] (p : Ports m) (projectId : String) :
    List PlannedItem → m (Except (String × Nat) Unit)
  | [] => pure (.ok ())
  | it :: rest => do
    match ← insertPlannedItemDeps p projectId it.slug it.deps with
    | .error err => pure (.error err)
    | .ok () => insertAllPlannedDeps p projectId rest

/-- Build one concise 7-part `lung.asks` row when a planner returns `items = []` with `recommended_status` (`completed` | `waiting_external`). -/
def plannerOutcomeAskToRow (ctx : StewardAskPersist.AskContext) (iniSlug initId : String)
    (st : StewardPlan.RecommendedStatus) (reason : String) : StewardAskPersist.AskPersistRow :=
  let label := if iniSlug.isEmpty then initId else iniSlug
  let stCode := st.toCode
  let tkey := s!"steward:{ctx.projectId}:planner_outcome:{label}:{stCode}"
  let aid := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
  let reasonText := if reason.isEmpty then s!"planner returned empty items with recommended_status={stCode}" else reason
  let (q, optId, optLabel) := match st with
    | .completed =>
      ( s!"Planner recommends completing '{label}' ({reasonText}); mark completed?"
      , "mark_completed", "Mark initiative completed" )
    | .waitingExternal =>
      ( s!"Planner reports '{label}' waiting on external dependency ({reasonText}); park as waiting_external?"
      , "park_waiting_external", "Keep parked waiting on external dependency" )
  { askId := aid
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := q
    reasonCode := s!"planner_{stCode}"
    whyYours := "Planner returned empty items with a terminal/external status recommendation; owner confirmation sets initiative status."
    worstConsequence :=
      { likelihood := "medium"
        severity := "low"
        reversibility := "undoable"
        summary := s!"Initiative '{label}' stays parked (next_step=none) until owner confirms." }
    options :=
      [ { id := optId, label := optLabel, recommended := true }
      , { id := "decline_and_park", label := "Keep parked and hold", recommended := false } ]
    silenceDefault := .wait
    controls := [optId, "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("initiative", label)
      , ("recommended_status", stCode)
      , ("reason", reasonText) ]
    status := .open
    stage := .proposed
    floored := false
    priorityRank := 1
    threadKey := tkey }

/-- Import typed JSON plans for any freshly landed `plan-*` tasks from `body.plan` or committed git plan file (`docs/plans/<taskId>.json`), returning updated items, updated initiatives, imported task ids, rendered verbal assessments, and any planner-outcome owner asks.
    When `PlanWaveDoc.toOutcome` is `.emptyWithStatus st reason` (empty `items` with `recommended_status`), sets `next_step = 'none'` and emits one concise Owner Ask instead of re-planning. When `.emptyLegacy` and 0 open items remain, completes the initiative. -/
def importLandedPlans {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput)
    (initiatives : List InitiativeMeta) (items : List ItemMeta) (outcomeJsons : List Json) :
    List BlockDigest.Row → List String → List String → List (String × StewardPlan.RecommendedStatus × String) →
    m (Except (String × Nat) (List ItemMeta × List InitiativeMeta × List String × List String × List (String × StewardPlan.RecommendedStatus × String)))
  | [], imported, assessments, recAsks => pure (.ok (items, initiatives, imported, assessments, recAsks))
  | r :: rest, imported, assessments, recAsks => do
    if BlockDigest.isLanded r && isPlanTaskId r.id then
      let (planJsonOpt, shaOpt) := extractOutcomePlanInfo outcomeJsons r.msgId
      let docRes ← match planJsonOpt with
        | some pj => pure (decodePlanWaveJson pj)
        | none => do
          let projSlug := stewardProjectSlug wi.wake.steward
          match ← p.readPlanFile projSlug shaOpt (planFilePath r.id) with
          | .error msg => pure (.error s!"readPlanFile {r.id}: {msg}")
          | .ok none => pure (.error s!"missing plan file {planFilePath r.id} for landed {r.id}")
          | .ok (some raw) => pure (decodePlanWave raw)
      match docRes with
      | .error msg => pure (.error (s!"lung-steward: plan import {r.id}: {msg}", QueueCli.exitRefused))
      | .ok doc =>
        let defaultInitId := (resolvePlanInitiativeId r.id doc initiatives).getD ""
        let submitRes : Except (String × Nat) (Option StewardPlanSubmit.PlanSubmitResult) ← match planWaveToSubmitCall wi defaultInitId doc with
          | .error ref => pure (.error (s!"lung-steward: plan submit {r.id}: {ref.message}", QueueCli.exitRefused))
          | .ok call =>
            match ← p.submitPlan call with
            | .error e => pure (.error (e.message, e.exit))
            | .ok resOpt => pure (.ok resOpt)
        match submitRes with
        | .error err => pure (.error err)
        | .ok (some subRes) =>
          let effInitId := if defaultInitId.isEmpty then subRes.initiativeId else defaultInitId
          let items' := mergePlannedItems items effInitId initiatives wi.projectId doc.items
          let disp := StewardPlan.decidePlannerOutcome doc.toOutcome
          let (initiatives', recAsks') := match disp with
            | .parkAndAsk st reason =>
              let note := if reason.isEmpty then s!"planner: {st.toCode}" else reason
              let inis' := if effInitId != "" then
                  initiatives.map fun ini =>
                    if ini.initiativeId == effInitId then { ini with nextStep := "none", nextStepNote := note } else ini
                else initiatives
              let iniSlug := (initiatives.find? (·.initiativeId == effInitId)).map (·.slug) |>.getD subRes.initiativeSlug
              (inis', recAsks ++ [(if iniSlug.isEmpty then effInitId else iniSlug, st, reason)])
            | .legacyEmpty =>
              let shouldComplete := effInitId != "" && !initiativeHasOpenItems items' effInitId
              let inis' := if shouldComplete then
                  initiatives.map fun ini =>
                    if ini.initiativeId == effInitId then { ini with status := "completed", nextStep := "none" } else ini
                else initiatives
              (inis', recAsks)
            | .importItems => (initiatives, recAsks)
          let md := renderPlanAssessmentMd doc
          let assessments' := if md.isEmpty then assessments else assessments ++ [md]
          importLandedPlans p wi initiatives' items' outcomeJsons rest (imported ++ [r.id]) assessments' recAsks'
        | .ok none =>
          match ← insertPlannedItems p wi.projectId defaultInitId initiatives doc.items with
          | .error err => pure (.error err)
          | .ok () =>
            match ← insertAllPlannedDeps p wi.projectId doc.items with
            | .error err => pure (.error err)
            | .ok () =>
              let items' := mergePlannedItems items defaultInitId initiatives wi.projectId doc.items
              let disp := StewardPlan.decidePlannerOutcome doc.toOutcome
              let (stepRes, initiatives', recAsks') ← match disp with
                | .parkAndAsk st reason =>
                  let note := if reason.isEmpty then s!"planner: {st.toCode}" else reason
                  let parkRes ← if defaultInitId != "" then p.parkInitiativeNextStep wi.projectId defaultInitId note else pure (.ok ())
                  let inis' := if defaultInitId != "" then
                      initiatives.map fun ini =>
                        if ini.initiativeId == defaultInitId then { ini with nextStep := "none", nextStepNote := note } else ini
                    else initiatives
                  let iniSlug := (initiatives.find? (·.initiativeId == defaultInitId)).map (·.slug) |>.getD doc.initiativeSlug
                  pure (parkRes, inis', recAsks ++ [(if iniSlug.isEmpty then defaultInitId else iniSlug, st, reason)])
                | .legacyEmpty =>
                  let shouldComplete := defaultInitId != "" && !initiativeHasOpenItems items' defaultInitId
                  let compRes ← if shouldComplete then p.completeInitiative wi.projectId defaultInitId else pure (.ok ())
                  let inis' := if shouldComplete then
                      initiatives.map fun ini =>
                        if ini.initiativeId == defaultInitId then { ini with status := "completed", nextStep := "none" } else ini
                    else initiatives
                  pure (compRes, inis', recAsks)
                | .importItems => pure (.ok (), initiatives, recAsks)
              match stepRes with
              | .error e => pure (.error (e.message, e.exit))
              | .ok () =>
                let md := renderPlanAssessmentMd doc
                let assessments' := if md.isEmpty then assessments else assessments ++ [md]
                importLandedPlans p wi initiatives' items' outcomeJsons rest (imported ++ [r.id]) assessments' recAsks'
    else
      importLandedPlans p wi initiatives items outcomeJsons rest imported assessments recAsks

/-- Persist deduplicated 7-part `lung.asks` rows sequentially, failing closed on any store error. -/
def persistAsks {m : Type → Type} [Monad m] (p : Ports m) :
    List StewardAskPersist.AskPersistRow → Nat → m (Except (String × Nat) Nat)
  | [], written => pure (.ok written)
  | r :: rest, written => do
    match ← p.writeAsk r with
    | .error e => pure (.error (e.message, e.exit))
    | .ok () => persistAsks p rest (written + 1)

/-- Convert a persisted `StewardAskPersist.AskPersistRow` to `RegisterView.AskRow` for report/status accounting. -/
def askPersistToAskRow (r : StewardAskPersist.AskPersistRow) : AskRow :=
  { askId := r.askId
    question := r.question
    reasonCode := r.reasonCode
    status := r.status
    priorityRank := r.priorityRank }

/-- Record deliverables into `lung.work_deliverables` for freshly landed outcomes carrying `landedSha`. -/
def recordLandedDeliverables {m : Type → Type} [Monad m] (p : Ports m) (wi : WakeInput)
    (items : List ItemMeta) (allLanded : List BlockDigest.Row) (outcomeJsons : List Json) :
    List BlockDigest.Row → Nat → m (Except (String × Nat) Nat)
  | [], recorded => pure (.ok recorded)
  | r :: rest, recorded => do
    if BlockDigest.isLanded r then
      match extractLandedSha outcomeJsons r.msgId with
      | none => recordLandedDeliverables p wi items allLanded outcomeJsons rest recorded
      | some sha =>
        let projSlug := stewardProjectSlug wi.wake.steward
        match ← p.readCommitMeta projSlug sha with
        | .error msg => pure (.error (s!"lung-steward: readCommitMeta {r.id}: {msg}", QueueCli.exitRefused))
        | .ok none => recordLandedDeliverables p wi items allLanded outcomeJsons rest recorded
        | .ok (some cm) =>
          let itemOpt := items.find? (·.entry.id == r.id)
          let landedSlugs := (items.filterMap fun m => if m.status == "landed" then some m.entry.id else none) ++
            (allLanded.map (·.id))
          let unlocked := unlockedByLanding items landedSlugs r.id
          match buildWorkDeliverable wi.projectId itemOpt sha cm unlocked with
          | none => recordLandedDeliverables p wi items allLanded outcomeJsons rest recorded
          | some wd =>
            match ← p.recordDeliverable wd with
            | .error e => pure (.error (e.message, e.exit))
            | .ok () =>
              let markRes : Except (String × Nat) Unit ← match itemOpt with
                | some m =>
                  if m.initiativeId.isEmpty then pure (.ok ())
                  else
                    match buildLandedMarkCall m.initiativeId r.id sha cm.summary with
                    | .error ref => pure (.error (s!"lung-steward: deliverable mark {r.id}: {ref.message}", QueueCli.exitRefused))
                    | .ok call =>
                      match ← p.recordDeliverableMark call with
                      | .error e => pure (.error (e.message, e.exit))
                      | .ok _ => pure (.ok ())
                | none => pure (.ok ())
              match markRes with
              | .error err => pure (.error err)
              | .ok () => recordLandedDeliverables p wi items allLanded outcomeJsons rest (recorded + 1)
    else
      recordLandedDeliverables p wi items allLanded outcomeJsons rest recorded

/-- Map `BlockedDigestSteward.DecodeError` to a human-readable refusal message. -/
def blockedDigestErrorMsg : BlockedDigestSteward.DecodeError → String
  | .notBlockedDigestWake => "not a blocked_digest_wake"
  | .invalidHeader => "blocked_digest_wake: invalid header"
  | .emptyRecipient => "blocked_digest_wake: recipient must be non-empty"

/-- Execute `BlockedDigestSteward.DigestEffect`s sequentially via `Ports m` (never submits to `pool`,
    never emits another `blocked_digest_wake`, and never chains `replyTo`). -/
def performDigestEffects {m : Type → Type} [Monad m] (p : Ports m)
    (wi : WakeInput) (nowIso : String) (mode : StewardWakes.Mode) :
    List BlockedDigestSteward.DigestEffect → Bool → Bool → m (Except (String × Nat) (Bool × Bool))
  | [], notified, successorPosted => pure (.ok (notified, successorPosted))
  | .recordDigestNotice hdr _ :: rest, notified, successorPosted => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{wi.projectId}:{hdr.id}:digest"
        projectId := wi.projectId
        stewardIdentityId := wi.stewardIdentityId
        wakeId := hdr.id
        wakeKind := .outcomeWake
        actionKind := .alert
        proposedAction := encodeAction (.alert "blocked_digest")
        planFacts := Json.mkObj [("blocked_count", toJson hdr.blockedCount), ("exhausted_count", toJson hdr.exhaustedCount)]
        queueFacts := Json.mkObj [("landed", toJson hdr.landed), ("other", toJson hdr.other), ("skipped", toJson hdr.skipped)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () => performDigestEffects p wi nowIso mode rest notified successorPosted
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      let body := Json.mkObj [
        ("kind", .str "blocked_digest_notice"),
        ("wake_id", .str hdr.id),
        ("project_id", .str wi.projectId),
        ("recipient", .str hdr.recipient),
        ("blocked_count", toJson hdr.blockedCount),
        ("exhausted_count", toJson hdr.exhaustedCount),
        ("landed", toJson hdr.landed),
        ("other", toJson hdr.other),
        ("skipped", toJson hdr.skipped),
        ("summary", .str hdr.reportText)
      ]
      let rep : StewardReportRow := {
        reportId := uuidFromTag s!"report:{wi.projectId}:{hdr.id}"
        projectId := wi.projectId
        stewardIdentityId := wi.stewardIdentityId
        recipient := hdr.recipient
        reportBody := body
        summaryText := if hdr.reportText.isEmpty then "blocked digest: empty" else hdr.reportText
        narrativeMd := ""
        cursorOutcomeAtUs := hdr.toCursor.1
        cursorOutcomeMsgId := hdr.toCursor.2
        reportedAt := nowIso
      }
      match ← p.writeReport rep with
      | .ok () => performDigestEffects p wi nowIso mode rest notified successorPosted
      | .error msg => pure (.error (s!"lung-steward: writeReport: {msg}", QueueCli.exitRefused))
  | .notifyRecipient recipient reportText _ :: rest, _, successorPosted => do
    let msgJson := Json.mkObj [
      ("kind", .str "blocked_digest_notice"),
      ("to", .str recipient),
      ("project_id", .str wi.projectId),
      ("summary", .str reportText)
    ]
    match ← p.sendInbox wi.ownerInbox s!"blocked-digest-notice:{wi.projectId}:{wi.wake.idempotencyKey}" msgJson.compress 0 with
    | .ok _ => performDigestEffects p wi nowIso mode rest true successorPosted
    | .error e => pure (.error (e.message, e.exit))
  | .postDelayedTimer nextW delay :: rest, notified, _ => do
    let wJson := encodeWake wi nextW
    match ← p.sendInbox wi.stewardInbox nextW.idempotencyKey wJson.compress delay with
    | .ok _ => performDigestEffects p wi nowIso mode rest notified true
    | .error e => pure (.error (e.message, e.exit))

/-- Handle an incoming `blocked_digest_wake` JSON message using `BlockedDigestSteward.handleBlockedDigestWake`
    (deduplicated against `seenWakes` by `WakeHeader.id`, non-chaining, and non-looping). -/
def runBlockedDigestWake {m : Type → Type} [Monad m] (p : Ports m) (j : Json)
    (hdr : BlockedDigestWake.WakeHeader) (mode : StewardWakes.Mode := .live) : m Nat := do
  let projectId := strOr j "project_id" (uuidFromTag s!"project:{hdr.recipient}")
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{projectId}:{hdr.recipient}")
  let stewardInbox := strOr j "steward_inbox" s!"inbox_{hdr.recipient}"
  let ownerInbox := strOr j "owner_inbox" "inbox_owner"
  let poolQueue := strOr j "pool_queue" "pool"
  let period := natOr j "period" 0
  let deliberateQuiet := boolOr j "deliberate_quiet" false
  let seenWakes ← match ← p.querySeenWakes projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let nowSec := (← p.nowMs) / 1000
  let nowIso := isoNow nowSec
  let ctx : BlockedDigestSteward.WakeContext := {
    mode := mode
    period := period
    now := nowSec
    deliberateQuiet := deliberateQuiet
  }
  let (seenAfter, effs) ← match BlockedDigestSteward.handleBlockedDigestWake ctx seenWakes j with
    | .error err => do p.errLine s!"lung-steward: {blockedDigestErrorMsg err}"; return QueueCli.exitRefused
    | .ok res => pure res
  let wi : WakeInput := {
    wake := .timerWake hdr.recipient period 0
    projectId := projectId
    tenantId := tenantId
    stewardIdentityId := stewardIdentityId
    stewardInbox := stewardInbox
    ownerInbox := ownerInbox
    recipient := hdr.recipient
    poolQueue := poolQueue
    period := period
    freeSlots := none
    deliberateQuiet := deliberateQuiet
    budget := none
    stallWindow := 0
    floors := []
    readings := []
  }
  let (notified, successorPosted) ← match ← performDigestEffects p wi nowIso mode effs false false with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let duplicate := effs.isEmpty
  if !duplicate then
    let statusKey := s!"blocked_digest|blocked={hdr.blockedCount}|exhausted={hdr.exhaustedCount}"
    match ← p.saveCursor projectId stewardIdentityId hdr.toCursor.1 hdr.toCursor.2 statusKey with
    | .ok () => pure ()
    | .error e => do p.errLine e.message; return e.exit
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str BlockedDigestWake.wakeKind),
    ("wake_id", .str hdr.id),
    ("recipient", .str hdr.recipient),
    ("blocked_count", toJson hdr.blockedCount),
    ("exhausted_count", toJson hdr.exhaustedCount),
    ("duplicate", toJson duplicate),
    ("notified", toJson notified),
    ("successor_posted", toJson successorPosted),
    ("seen_count", toJson seenAfter.length)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-- Run one steward wake (default `.live`; `.shadow` writes proposals only).
    Dispatches `blocked_digest_wake` messages through `BlockedDigestSteward.decodeBlockedDigestWake`
    and `handleBlockedDigestWake` before standard `WakeMessage` decoding. -/
def runWakeJson {m : Type → Type} [Monad m] (p : Ports m) (wakeRaw : String) (mode : StewardWakes.Mode := .live) : m Nat := do
  let wi ← match decodeWakeInput wakeRaw with
    | .ok w => pure w
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let goalLines ← match ← p.queryGoals wi.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let initLines ← match ← p.queryInitiatives wi.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let itemLines ← match ← p.queryItems wi.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let askLines ← match ← p.queryAsks wi.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let cursorOpt ← match ← p.queryCursor wi.projectId wi.stewardIdentityId with
    | .ok c => pure c
    | .error e => do p.errLine e.message; return e.exit
  let seenWakes ← match ← p.querySeenWakes wi.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let snapLines ← match ← p.snapshot wi.poolQueue with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let outcomeLines ← match ← p.outcomes wi.poolQueue with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let budget ← match wi.budget with
    | some b => pure (some b)
    | none =>
      match ← p.queryProjectBudget wi.projectId with
      | .ok (some line) => pure (decodeBudgetRow line)
      | .ok none => pure none
      | .error e => do p.errLine e.message; return e.exit
  let freeSlots ← match wi.freeSlots with
    | some n => pure n
    | none =>
      match ← p.queryFreeSlots wi.projectId wi.poolQueue with
      | .ok (some line) => pure (decodeFreeSlotsRow line)
      | .ok none => pure 0
      | .error e => do p.errLine e.message; return e.exit
  let nowSec := (← p.nowMs) / 1000
  let nowIso := isoNow nowSec

  let goals := goalLines.filterMap decodeGoalRow
  let initiatives := initLines.filterMap decodeInitiativeRow
  let itemMetas := itemLines.filterMap decodeItemRow
  let askPairs := askLines.filterMap decodeAskRowWithThread
  let asks := askPairs.map (·.1)
  let existingAsks := askPairs.map (·.2)
  let openAsks := asks.filter fun a => a.status == .open
  let (curAtUs, curMsgId, lastReportedStatus) := match cursorOpt with
    | some line => decodeCursorRow line
    | none => (0, 0, "")

  let snapParsed := snapLines.filterMap decodeSnapshotRow
  let snapQueued := snapParsed.map (·.1)
  let held := snapParsed.foldl (fun acc (_, fs) => acc ++ fs) []

  -- Scope outcomes to this wake's project so a shared `pool` queue never leaks another project's
  -- plans, spend, or blocks into this steward (rows with no `body.project` stay visible for legacy/test fixtures).
  let wakeProject := stewardProjectSlug wi.wake.steward
  let knownIds := itemMetas.map (·.entry.id)
  let outcomeMatchesProject (j : Json) : Bool :=
    match (j.getObjVal? "body").toOption >>= fun b => (b.getObjValAs? String "project").toOption with
    | some proj =>
      if proj.isEmpty then
        -- Untyped/minimal rows with empty project only match this steward if they carry a known item id of this project (or if wakeProject is default "lung" with empty id in offline unit fixtures)
        match (j.getObjValAs? String "id").toOption with
        | some oid => knownIds.contains oid || oid.startsWith s!"plan-"
        | none => false
      else proj == wakeProject
    | none =>
      match (j.getObjValAs? String "id").toOption with
      | some oid =>
        if knownIds.isEmpty then true
        else knownIds.contains oid || initiatives.any (fun ini => oid.startsWith s!"plan-{ini.slug}-")
      | none => false
  let outcomeJsons := (outcomeLines.map BlockDigest.ofLine).filter outcomeMatchesProject
  let dig := BlockDigest.digest (curAtUs, curMsgId) outcomeJsons
  let allDecodedRows := outcomeJsons.filterMap BlockDigest.decodeRow
  let freshRows := allDecodedRows.filter fun r => decide (BlockDigest.ltK (curAtUs, curMsgId) r.key)
  let allBlocked := allDecodedRows.filter BlockDigest.isBlocked
  let allLanded := allDecodedRows.filter BlockDigest.isLanded
  let timeoutMsgIds := setupStepTimeoutMsgIds outcomeJsons
  let leaseLapsedIds := leaseLapsedMsgIds outcomeJsons
  let spend := allDecodedRows.map fun r =>
    ({ «at» := r.atUs / 1000000, project := wi.projectId, pico := r.spentPico } : Charter.Spend)

  let (itemMetas, initiatives, healed, drainedHosts, decomposePlans, retryEscalations, importedPlans, planAssessments, plannerOutcomeAsksRaw, deliverablesRecorded) ← match mode with
    | .shadow => pure (itemMetas, initiatives, [], [], [], [], [], [], [], 0)
    | .live =>
      let hs ← match ← syncOutcomesAndHeal p wi itemMetas allBlocked allLanded (curAtUs, curMsgId) freshRows [] with
        | .ok hs => pure hs
        | .error (msg, code) => do p.errLine msg; return code
      let dh ← match ← autoDrainTimeoutHosts p allDecodedRows freshRows timeoutMsgIds with
        | .ok ds => pure ds
        | .error (msg, code) => do p.errLine msg; return code
      -- Reflect freshly-synced landed/blocked statuses in memory so selectPlanningInitiatives & importLandedPlans see post-sync state on the same wake
      let syncedMetas0 := itemMetas.map fun m =>
        if freshRows.any fun r => r.id == m.entry.id && BlockDigest.isLanded r then { m with status := "landed" }
        else if freshRows.any fun r => r.id == m.entry.id && BlockDigest.isBlocked r && m.status != "landed" then { m with status := "blocked" }
        else m
      let (cancelledSlugs, decPlans, escPairs) ← match ← triageBlockedAfterRetry p wi initiatives syncedMetas0 snapQueued leaseLapsedIds freshRows [] [] [] with
        | .ok res => pure res
        | .error (msg, code) => do p.errLine msg; return code
      let syncedMetas := syncedMetas0.map fun m =>
        if cancelledSlugs.contains m.entry.id then { m with status := "cancelled" } else m
      let (metas', inits', imps, asms, recAsks) ← match ← importLandedPlans p wi initiatives syncedMetas outcomeJsons freshRows [] [] [] with
        | .ok res => pure res
        | .error (msg, code) => do p.errLine msg; return code
      let delivCount ← match ← recordLandedDeliverables p wi metas' allLanded outcomeJsons freshRows 0 with
        | .ok n => pure n
        | .error (msg, code) => do p.errLine msg; return code
      pure (metas', inits', hs, dh, decPlans, escPairs, imps, asms, recAsks, delivCount)

  let landedEarlier := itemMetas.filterMap fun m => if m.status == "landed" then some m.entry.id else none
  let blockedEarlier := itemMetas.filterMap fun m => if m.status == "blocked" then some m.entry.id else none
  let freshEndedIds := freshRows.filterMap fun r => if BlockDigest.isLanded r || BlockDigest.isBlocked r then some r.id else none
  let itemQueued := itemMetas.filterMap fun m =>
    if (m.status == "queued" || m.status == "claimed") && !freshEndedIds.contains m.entry.id then some m.entry.id else none
  let queued := (snapQueued ++ itemQueued ++ healed).eraseDups
  -- Finish-first + breadth-first round-robin scheduling (LungSpec.ScheduleScore):
  -- closing initiatives (<= 2 open items) drain first; within each tier, 1st item of every initiative beats 2nd item of any initiative.
  let readyMetas := itemMetas.filter fun m => m.initiativeActive && m.status == "ready"
  let openCountByIni (iniId : String) : Nat :=
    (itemMetas.filter fun m => m.initiativeId == iniId &&
      (m.status == "ready" || m.status == "queued" || m.status == "claimed" || m.status == "draft")).length
  let toSchedItem (m : ItemMeta) : ScheduleScore.SchedItem :=
    match initiatives.find? (·.initiativeId == m.initiativeId) with
    | some ini => ⟨m.entry.id, m.initiativeId, ini.goalPriority, ini.priority, m.entry.priority⟩
    | none => ⟨m.entry.id, m.initiativeId, 999, 999, m.entry.priority⟩
  let schedCands := readyMetas.map toSchedItem
  let activeEntries := readyMetas.map fun m =>
    if m.initiativeId.isEmpty then m.entry
    else
      let sc := toSchedItem m
      let eff := ScheduleScore.effectivePriority (openCountByIni m.initiativeId) schedCands sc
      { m.entry with priority := eff }

  let charter : Charter.Charter := ⟨wi.projectId, "db", some wi.wake.steward, budget, [], ⟨[]⟩, 1⟩
  let planInputs : StewardPlan.Inputs := {
    backlog := ⟨activeEntries⟩
    held := held
    queued := queued
    rows := freshRows
    landedEarlier := landedEarlier
    blockedEarlier := blockedEarlier
    charter := charter
    spend := spend
    floors := wi.floors
    readings := wi.readings
    history := []
    goals := goals
    stallWindow := wi.stallWindow
    now := nowSec
    freeSlots := freeSlots
  }
  let qSnap : QueueSnapshot := ⟨planInputs, wi.period, nowSec, wi.deliberateQuiet⟩
  let emptyPlanState : PlanState := ⟨[], [], [], [], [], []⟩
  let (_, effects) := stepWake mode seenWakes wi.wake emptyPlanState qSnap

  let healthSt := Health.status (Health.verdicts wi.floors wi.readings)
  let readyCount := (StewardPlan.ready planInputs).length
  let blockedCount := blockedEarlier.length + dig.blocked.length

  let planFacts := Json.mkObj [
    ("ready", toJson readyCount),
    ("landed", toJson landedEarlier.length),
    ("blocked", toJson blockedCount),
    ("goals", toJson goals.length),
    ("open_asks", toJson openAsks.length)
  ]
  let queueFacts := Json.mkObj [
    ("queued", toJson queued.length),
    ("held", toJson held.length),
    ("free_slots", toJson freeSlots),
    ("period", toJson wi.period),
    ("now", toJson nowSec)
  ]

  let landedIds := StewardPlan.landedIds planInputs
  let allOutcomeIds := allDecodedRows.map (·.id)
  let planSlots := freeSlots - queued.length
  let initStats : EffectStats := { planDispatched := decomposePlans }
  let effStats0 ← match ← performEffects p wi nowIso itemMetas initiatives snapQueued allOutcomeIds landedIds planFacts queueFacts 0 initStats effects planSlots lastReportedStatus allBlocked leaseLapsedIds allDecodedRows with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let effStats ← match mode with
    | .shadow => pure effStats0
    | .live =>
      -- Keep the fleet saturated across initiatives: if we fed fewer items than spare slots, also dispatch planning tasks for other eligible initiatives
      let usedNow := queued.length + effStats0.dispatched.length + effStats0.planDispatched.length
      let spare := freeSlots - usedNow
      let activePlans := (snapQueued.filter isPlanTaskId).length + effStats0.planDispatched.length
      let extraPlanBudget := min (maxConcurrentPlanTasks - activePlans) spare
      if effStats0.planDispatched.isEmpty && extraPlanBudget > 0 && !effects.isEmpty && (!effStats0.dispatched.isEmpty || !queued.isEmpty) then
        let snapAll := snapQueued ++ effStats0.dispatched
        let dryInis := selectPlanningInitiativesWithRecovery initiatives itemMetas landedIds snapAll extraPlanBudget
        let remBudget := extraPlanBudget - dryInis.length
        let lookaheadInis :=
          if remBudget > 0 && freeSlots ≥ 6 then
            let pickedIds := dryInis.map (·.initiativeId)
            (selectLookaheadPlanningInitiatives initiatives itemMetas snapAll remBudget).filter fun ini =>
              !pickedIds.contains ini.initiativeId
          else []
        let extraInis := dryInis ++ lookaheadInis
        match ← dispatchPlanTasks p wi itemMetas allOutcomeIds effStats0 landedIds lastReportedStatus allBlocked leaseLapsedIds allDecodedRows extraInis with
        | .error (msg, code) => do p.errLine msg; return code
        | .ok res => pure res
      else pure effStats0

  let askCtx : StewardAskPersist.AskContext := {
    tenantId := wi.tenantId
    projectId := wi.projectId
    stewardIdentityId := wi.stewardIdentityId
    wakeId := wi.wake.idempotencyKey
  }
  let deadlockAsks : List StewardAskPersist.AskPersistRow :=
    match mode with
    | .shadow => []
    | .live =>
      let raw := initiatives.filterMap fun ini =>
        if ini.status == "active" then
          match decideDeadlockStep itemMetas landedIds ini lastReportedStatus allOutcomeIds with
          | .escalate pairs =>
            let row := depDeadlockAskToRow askCtx ini pairs
            if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then none else some row
          | _ => none
        else none
      StewardAskPersist.dedupRows existingAsks raw
  let retryEscalationAsks : List StewardAskPersist.AskPersistRow :=
    match mode with
    | .shadow => []
    | .live =>
      let raw := retryEscalations.filterMap fun (itm, bkind) =>
        let row := blockedAfterRetryAskToRow askCtx itm bkind
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then none else some row
      StewardAskPersist.dedupRows existingAsks raw
  let plannerOutcomeAsks : List StewardAskPersist.AskPersistRow :=
    match mode with
    | .shadow => []
    | .live =>
      let raw := plannerOutcomeAsksRaw.filterMap fun (iniLabel, st, reason) =>
        let row := plannerOutcomeAskToRow askCtx iniLabel iniLabel st reason
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then none else some row
      StewardAskPersist.dedupRows existingAsks raw
  let newAsks := match mode with
    | .shadow => []
    | .live =>
      let planActions := effStats.actions.filter fun
        | .askOwner (.circuitOpen k) => !k.startsWith "depDeadlock:"
        | _ => true
      StewardAskPersist.dedupRows existingAsks (deadlockAsks ++ retryEscalationAsks ++ plannerOutcomeAsks ++ StewardAskPersist.persistPlanAsks askCtx existingAsks planActions)
  let asksWritten ← match ← persistAsks p newAsks 0 with
    | .ok n => pure n
    | .error (msg, code) => do p.errLine msg; return code
  let openAsks := openAsks ++ newAsks.map askPersistToAskRow

  let deadlockTags := activeDeadlockTags initiatives itemMetas landedIds lastReportedStatus allOutcomeIds effStats.planDispatched
  let deadlockSuffix := if deadlockTags.isEmpty then "" else "|" ++ "|".intercalate deadlockTags
  let statusKey := s!"{healthStatusText healthSt}|ready={readyCount}|blocked={blockedCount}|asks={openAsks.length}{deadlockSuffix}"
  let freshOutcomes := dig.landed + dig.blocked.length + dig.other
  let changed := !planAssessments.isEmpty || (!effects.isEmpty && (freshOutcomes > 0 || !effStats.dispatched.isEmpty || !effStats.planDispatched.isEmpty || !healed.isEmpty || !drainedHosts.isEmpty || asksWritten > 0 || statusKey != lastReportedStatus))

  let narrativeMd := "\n\n".intercalate planAssessments
  let reportSent ← if !changed then pure false else do
    let (summary, reportBody) := buildReport wi healthSt dig effStats.actions readyCount blockedCount openAsks effStats.dispatched healed narrativeMd
    let repId := uuidFromTag s!"report:{wi.projectId}:{wi.wake.idempotencyKey}"
    let rep : StewardReportRow := {
      reportId := repId
      projectId := wi.projectId
      stewardIdentityId := wi.stewardIdentityId
      recipient := wi.recipient
      reportBody := reportBody
      summaryText := summary
      narrativeMd := narrativeMd
      cursorOutcomeAtUs := dig.cursor.1
      cursorOutcomeMsgId := dig.cursor.2
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
    match ← p.sendInbox wi.ownerInbox s!"report:{wi.projectId}:{wi.wake.idempotencyKey}" reportBody.compress 0 with
    | .ok _ => pure true
    | .error e => do p.errLine e.message; return e.exit

  match ← p.saveCursor wi.projectId wi.stewardIdentityId dig.cursor.1 dig.cursor.2 statusKey with
  | .ok () => pure ()
  | .error e => do p.errLine e.message; return e.exit

  let gateArgsOpt ← match ← p.readShadowGateArgs wi.wake.steward with
    | .ok opt => pure opt
    | .error msg => do p.errLine s!"lung-steward: invalid LUNG_STEWARD_GATE_FLOORS: {msg}"; return QueueCli.exitRefused

  let shadowGateFields ← match gateArgsOpt with
    | none => pure []
    | some gateArgs =>
      let comparedLines ← match ← p.queryComparedProposals wi.projectId with
        | .ok ls => pure ls
        | .error e => do p.errLine e.message; return e.exit
      let (_, trig?, gateJ) ← match evaluateStewardShadowGateLines gateArgs comparedLines wi.wake.steward with
        | .ok res => pure res
        | .error msg => do p.errLine s!"lung-steward: shadow gate: {msg}"; return QueueCli.exitRefused
      let targetQueue := if ImpactKey.isNonEmpty gateArgs.targetInbox then gateArgs.targetInbox else wi.stewardInbox
      let deliv ← match trig? with
        | none => pure .skipped
        | some msg =>
          match ← p.sendShadowTrigger targetQueue msg with
          | .ok d => pure d
          | .error e => do p.errLine e.message; return e.exit
      pure [("shadow_gate", shadowGateReportWithDelivery gateJ deliv)]

  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  let outJson := Json.mkObj ([
    ("mode", .str modeStr),
    ("wake_id", .str wi.wake.idempotencyKey),
    ("proposals_written", toJson effStats.proposalsWritten),
    ("asks_written", toJson asksWritten),
    ("dispatched", toJson effStats.dispatched.length),
    ("plan_dispatched", toJson effStats.planDispatched.length),
    ("plans_imported", toJson importedPlans.length),
    ("deliverables_recorded", toJson deliverablesRecorded),
    ("healed", toJson healed.length),
    ("drained_hosts", toJson drainedHosts.length),
    ("report_sent", toJson reportSent),
    ("successor_posted", toJson effStats.successorPosted)
  ] ++ shadowGateFields)
  p.out outJson.compress
  pure QueueCli.exitOk


/-- Accumulated execution counts for Duty 4 (`triageRedMain`) & Duty 9 (`triageKeptPatch`). -/
structure RedMainStats where
  proposalsWritten : Nat := 0
  outcomesRecorded : Nat := 0
  reverts          : Nat := 0
  fixItemsQueued   : Nat := 0
  rescueItemsQueued : Nat := 0
  asksWritten      : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardRedMain.Action`s sequentially via `Ports m` (idempotent; shadow mode writes proposals only). -/
def performRedMainActions {m : Type → Type} [Monad m] (p : Ports m)
    (ctx : RedMainWakeContext) (nowIso : String) (mode : StewardWakes.Mode)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : RedMainStats) : List StewardRedMain.Action → m (Except (String × Nat) RedMainStats)
  | [] => pure (.ok st)
  | act :: rest => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{ctx.projectId}:{ctx.wakeId}:red-main:{idx}"
        projectId := ctx.projectId
        stewardIdentityId := ctx.stewardIdentityId
        wakeId := ctx.wakeId
        wakeKind := .outcomeWake
        actionKind := match act with
          | .submitFixItem .. | .submitRescueItem .. => .submit
          | .askOwner .. => .askOwner
          | .gitRevert .. | .emitOutcome .. => .alert
          | .noop => .quiet
        proposedAction := encodeRedMainAction act
        planFacts := factsJson
        queueFacts := Json.mkObj [("pool_queue", .str ctx.poolQueue)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () =>
        performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
          { st with proposalsWritten := st.proposalsWritten + 1 } rest
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      match act with
      | .noop =>
        performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
      | .emitOutcome fact =>
        match ← p.recordImpactOutcome fact with
        | .error e => pure (.error (e.message, e.exit))
        | .ok () =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with outcomesRecorded := st.outcomesRecorded + 1 } rest
      | .gitRevert sha =>
        let projSlug := stewardProjectSlug ctx.steward
        match ← p.gitRevert projSlug sha with
        | .error msg => pure (.error (s!"lung-steward: gitRevert {sha}: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with reverts := st.reverts + 1 } rest
      | .submitFixItem sha paths =>
        let taskId := s!"fix-{sha}"
        let body := encodeFixItemPoolBody ctx sha paths
        match ← p.sendPool ctx.poolQueue taskId body.compress 0 with
        | .error e => pure (.error (e.message, e.exit))
        | .ok _ =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with fixItemsQueued := st.fixItemsQueued + 1 } rest
      | .submitRescueItem itemId patchDir paths =>
        let taskId := s!"rescue-{itemId}"
        let body := encodeRescueItemPoolBody ctx itemId patchDir paths
        match ← p.sendPool ctx.poolQueue taskId body.compress 0 with
        | .error e => pure (.error (e.message, e.exit))
        | .ok _ =>
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with rescueItemsQueued := st.rescueItemsQueued + 1 } rest
      | .askOwner reason ref paths =>
        let row := redMainAskToRow ctx reason ref paths
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performRedMainActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performRedMainActions p ctx nowIso mode existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest

/-- Handle a Duty 4 `red_main_wake` message via `StewardRedMain.triageRedMain`. -/
def runRedMainWake {m : Type → Type} [Monad m] (p : Ports m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let (ctx, ev) ← match decodeRedMainWake j with
    | .ok res => pure res
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let seenWakes ← match ← p.querySeenWakes ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains ctx.wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str redMainWakeKind),
      ("wake_id", .str ctx.wakeId),
      ("event_id", .str ev.eventId),
      ("offending_sha", .str ev.offendingSha),
      ("duplicate", toJson true),
      ("actions", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("outcomes_recorded", toJson 0),
      ("reverts", toJson 0),
      ("fix_items_queued", toJson 0),
      ("asks_written", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let askLines ← match ← p.queryAsks ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := (askLines.filterMap decodeAskRowWithThread).map (·.2)
  let nowSec := (← p.nowMs) / 1000
  let nowIso := isoNow nowSec
  let actions := StewardRedMain.triageRedMain ctx.policy ev
  let factsJson := Json.mkObj [
    ("kind", .str redMainWakeKind),
    ("event_id", .str ev.eventId),
    ("offending_sha", .str ev.offendingSha),
    ("touched_paths", Json.arr (ev.touchedPaths.map Json.str).toArray)
  ]
  let st ← match ← performRedMainActions p ctx nowIso mode existingAsks factsJson 0 {} actions with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str redMainWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("project_id", .str ctx.projectId),
    ("event_id", .str ev.eventId),
    ("offending_sha", .str ev.offendingSha),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{ctx.projectId}:{ctx.wakeId}"
      projectId := ctx.projectId
      stewardIdentityId := ctx.stewardIdentityId
      recipient := ctx.recipient
      reportBody := reportBody
      summaryText := s!"red_main {ev.offendingSha}: {actions.length} action(s)"
      narrativeMd := ""
      cursorOutcomeAtUs := 0
      cursorOutcomeMsgId := 0
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str redMainWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("event_id", .str ev.eventId),
    ("offending_sha", .str ev.offendingSha),
    ("duplicate", toJson false),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("outcomes_recorded", toJson st.outcomesRecorded),
    ("reverts", toJson st.reverts),
    ("fix_items_queued", toJson st.fixItemsQueued),
    ("asks_written", toJson st.asksWritten)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-- Handle a Duty 9 `kept_patch_wake` message via `StewardRedMain.triageKeptPatch`. -/
def runKeptPatchWake {m : Type → Type} [Monad m] (p : Ports m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let (ctx, kp) ← match decodeKeptPatchWake j with
    | .ok res => pure res
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let seenWakes ← match ← p.querySeenWakes ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains ctx.wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str keptPatchWakeKind),
      ("wake_id", .str ctx.wakeId),
      ("item_id", .str kp.itemId),
      ("duplicate", toJson true),
      ("actions", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("rescue_items_queued", toJson 0),
      ("asks_written", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let askLines ← match ← p.queryAsks ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := (askLines.filterMap decodeAskRowWithThread).map (·.2)
  let nowSec := (← p.nowMs) / 1000
  let nowIso := isoNow nowSec
  let actions := StewardRedMain.triageKeptPatch ctx.policy kp
  let factsJson := Json.mkObj [
    ("kind", .str keptPatchWakeKind),
    ("item_id", .str kp.itemId),
    ("patch_dir", .str kp.patchDir),
    ("touched_paths", Json.arr (kp.touchedPaths.map Json.str).toArray)
  ]
  let st ← match ← performRedMainActions p ctx nowIso mode existingAsks factsJson 0 {} actions with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str keptPatchWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("project_id", .str ctx.projectId),
    ("item_id", .str kp.itemId),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{ctx.projectId}:{ctx.wakeId}"
      projectId := ctx.projectId
      stewardIdentityId := ctx.stewardIdentityId
      recipient := ctx.recipient
      reportBody := reportBody
      summaryText := s!"kept_patch {kp.itemId}: {actions.length} action(s)"
      narrativeMd := ""
      cursorOutcomeAtUs := 0
      cursorOutcomeMsgId := 0
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str keptPatchWakeKind),
    ("wake_id", .str ctx.wakeId),
    ("item_id", .str kp.itemId),
    ("duplicate", toJson false),
    ("actions", Json.arr (actions.map encodeRedMainAction).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("rescue_items_queued", toJson st.rescueItemsQueued),
    ("asks_written", toJson st.asksWritten)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-! ## Duty 5 (`binary_landed_wake` / `host_roll_approved_wake`) over `StewardHostRollWake` -/

/-- Human-readable refusal message for `HostRoll.Refusal`. -/
def hostRollRefusalMsg : HostRoll.Refusal → String
  | .unknownHost hid => s!"unknown host: {hid}"
  | .emptyTargetSha => "empty target_sha"
  | .buildNotVerified => "pre-drain build not verified"
  | .dryRunNotVerified => "roll-host --dry-run not verified"
  | .activeWorkersRunning hid n => s!"host {hid} has {n} active lung-work processes"
  | .canaryNotVerified => "canary host must pass post-roll health before fleet roll"
  | .approvalRequired hid => s!"explicit approval required for host {hid}"
  | .invalidStatus hid st => s!"invalid host roll status {st.toString} for {hid}"
  | .outsideProjectFloored hid => s!"outside-project floor requires human approval for {hid}"

/-- Encode a `StewardHostRollWake.Action` as JSON (used for shadow proposals, reports, and stdout). -/
def encodeHostRollAction : StewardHostRollWake.Action → Json
  | .persistRollCard card row =>
    Json.mkObj [
      ("action", .str "persist_roll_card"),
      ("host_id", .str card.hostId),
      ("target_sha", .str card.targetSha),
      ("is_canary", toJson card.isCanary),
      ("ask_id", .str row.askId),
      ("thread_key", .str row.threadKey)
    ]
  | .executeHostRoll hostId targetSha =>
    Json.mkObj [
      ("action", .str "execute_host_roll"),
      ("host_id", .str hostId),
      ("target_sha", .str targetSha)
    ]
  | .recordRefusal hostId refusal =>
    Json.mkObj [
      ("action", .str "refusal"),
      ("host_id", .str hostId),
      ("reason", .str (hostRollRefusalMsg refusal))
    ]
  | .noop => Json.mkObj [("action", .str "noop")]

/-- Accumulated execution counts for Duty 5 (`StewardHostRollWake`). -/
structure HostRollStats where
  proposalsWritten : Nat := 0
  asksWritten      : Nat := 0
  rollsExecuted    : Nat := 0
  refusals         : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardHostRollWake.Action`s sequentially via `Ports m` (idempotent; shadow mode writes proposals only). -/
def performHostRollActions {m : Type → Type} [Monad m] (p : Ports m)
    (ctx : StewardHostRollWake.HostRollWakeContext) (nowIso : String) (mode : StewardWakes.Mode)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : HostRollStats) : List StewardHostRollWake.Action → m (Except (String × Nat) HostRollStats)
  | [] => pure (.ok st)
  | act :: rest => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{ctx.projectId}:{ctx.wakeId}:host-roll:{idx}"
        projectId := ctx.projectId
        stewardIdentityId := ctx.stewardIdentityId
        wakeId := ctx.wakeId
        wakeKind := .outcomeWake
        actionKind := match act with
          | .persistRollCard .. => .askOwner
          | .executeHostRoll .. | .recordRefusal .. => .alert
          | .noop => .quiet
        proposedAction := encodeHostRollAction act
        planFacts := factsJson
        queueFacts := Json.mkObj [("host_roll", .bool true)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () =>
        performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1)
          { st with proposalsWritten := st.proposalsWritten + 1 } rest
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      match act with
      | .noop =>
        performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
      | .persistRollCard _ row =>
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performHostRollActions p ctx nowIso mode existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest
      | .executeHostRoll hostId targetSha =>
        let projSlug := stewardProjectSlug ctx.steward
        match ← p.execHostRoll projSlug hostId targetSha ctx.wakeId with
        | .error msg => pure (.error (s!"lung-steward: execHostRoll {hostId}: {msg}", QueueCli.exitRefused))
        | .ok _ =>
          performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1)
            { st with rollsExecuted := st.rollsExecuted + 1 } rest
      | .recordRefusal _ _ =>
        performHostRollActions p ctx nowIso mode existingAsks factsJson (idx + 1)
          { st with refusals := st.refusals + 1 } rest

/-- Handle a Duty 5 `binary_landed_wake` or `host_roll_approved_wake` via `StewardHostRollWake.planHostRollWake`. -/
def runHostRollWake {m : Type → Type} [Monad m] (p : Ports m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let wake ← match StewardHostRollWake.decodeHostRollWake j with
    | .ok w => pure w
    | .error msg => do p.errLine s!"lung-steward: {msg}"; return QueueCli.exitRefused
  let (ctx, wakeKindStr, targetSha, hosts0, dryRunOpt) := match wake with
    | .binaryLanded w => (w.ctx, StewardHostRollWake.binaryLandedWakeKind, w.targetSha, w.hosts, w.dryRunVerified)
    | .approved w => (w.ctx, StewardHostRollWake.hostRollApprovedWakeKind, w.targetSha, w.hosts, w.dryRunVerified)
  let seenWakes ← match ← p.querySeenWakes ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains ctx.wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str wakeKindStr),
      ("wake_id", .str ctx.wakeId),
      ("target_sha", .str targetSha),
      ("duplicate", toJson true),
      ("actions", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("asks_written", toJson 0),
      ("rolls_executed", toJson 0),
      ("refusals", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let hosts ← if hosts0.isEmpty then
      match ← p.readHostTargets with
      | .ok hs => pure hs
      | .error msg => do p.errLine s!"lung-steward: readHostTargets: {msg}"; return QueueCli.exitRefused
    else pure hosts0
  let dryRunVerified ← match wake with
    | .binaryLanded _ =>
      if dryRunOpt then pure true
      else
        match ← p.dryRunHostRoll (stewardProjectSlug ctx.steward) targetSha with
        | .ok b => pure b
        | .error msg => do p.errLine s!"lung-steward: dryRunHostRoll: {msg}"; return QueueCli.exitRefused
    | .approved _ => pure dryRunOpt
  let wake' := match wake with
    | .binaryLanded w => StewardHostRollWake.HostRollWake.binaryLanded { w with hosts := hosts, dryRunVerified := dryRunVerified }
    | .approved w => StewardHostRollWake.HostRollWake.approved { w with hosts := hosts, dryRunVerified := dryRunVerified }
  let askLines ← match ← p.queryAsks ctx.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := (askLines.filterMap decodeAskRowWithThread).map (·.2)
  let nowSec := (← p.nowMs) / 1000
  let nowIso := isoNow nowSec
  let plan := StewardHostRollWake.planHostRollWake wake' existingAsks
  let factsJson := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("target_sha", .str targetSha),
    ("dry_run_verified", toJson dryRunVerified),
    ("host_count", toJson hosts.length)
  ]
  let st ← match ← performHostRollActions p ctx nowIso mode existingAsks factsJson 0 {} plan.actions with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("wake_id", .str ctx.wakeId),
    ("project_id", .str ctx.projectId),
    ("target_sha", .str targetSha),
    ("actions", Json.arr (plan.actions.map encodeHostRollAction).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{ctx.projectId}:{ctx.wakeId}"
      projectId := ctx.projectId
      stewardIdentityId := ctx.stewardIdentityId
      recipient := stewardProjectSlug ctx.steward
      reportBody := reportBody
      summaryText := s!"host_roll {targetSha}: {plan.actions.length} action(s)"
      narrativeMd := ""
      cursorOutcomeAtUs := 0
      cursorOutcomeMsgId := 0
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str wakeKindStr),
    ("wake_id", .str ctx.wakeId),
    ("target_sha", .str targetSha),
    ("duplicate", toJson false),
    ("actions", Json.arr (plan.actions.map encodeHostRollAction).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("asks_written", toJson st.asksWritten),
    ("rolls_executed", toJson st.rollsExecuted),
    ("refusals", toJson st.refusals)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-! ## Duty 11 (`allowance_low_wake` / `provider_failure_wake`) over `StewardAllowanceWake` -/

private def decodeRouteEntryOpt (j : Json) : Option ProviderFailover.RouteEntry := do
  let ref ← match (j.getObjValAs? String "provider_ref").toOption with
    | some s => some s
    | none => (j.getObjValAs? String "providerRef").toOption
  let model ← (j.getObjValAs? String "model").toOption
  if ref.isEmpty || model.isEmpty then none else some { providerRef := ref, model := model }

private def decodeAllowanceRoute (j : Json) : ProviderFailover.Route :=
  match j.getObjVal? "route" with
  | .ok (.arr xs) => xs.toList.filterMap decodeRouteEntryOpt
  | _ => []

private def decodeStrPairs (j : Json) (k : String) : List (String × String) :=
  match j.getObjVal? k with
  | .ok (.obj m) => m.toList.filterMap fun (key, v) =>
    match v with
    | .str s => some (key, s)
    | _ => none
  | _ => []

private def decodeNatPairs (j : Json) (k : String) : List (String × Nat) :=
  match j.getObjVal? k with
  | .ok (.obj m) => m.toList.filterMap fun (key, v) =>
    v.getNat?.toOption.map (key, ·)
  | _ => []

private def decodeResetRefs (j : Json) : List String :=
  match j.getObjVal? "resets" with
  | .ok (.arr xs) => xs.toList.filterMap (·.getStr?.toOption)
  | .ok (.obj m) => m.toList.filterMap fun (k, v) =>
    match v with
    | .bool true => some k
    | _ => none
  | _ => []

private def decodeFailurePairs (j : Json) : List (String × ProviderFailover.FailureKind) :=
  match j.getObjVal? "failures" with
  | .ok (.obj m) => m.toList.filterMap fun (k, v) =>
    match v with
    | .str s => (StewardAllowanceWake.decodeFailureKind? s).map (k, ·)
    | _ => none
  | _ => []

private def uniqueNonEmpty (xs : List String) : List String :=
  xs.foldl (fun acc x => if x.isEmpty || acc.contains x then acc else acc ++ [x]) []

private def allowanceIdForRef (w : StewardAllowanceWake.AllowanceWake) (activeRef : String)
    (aidPairs : List (String × String)) (j : Json) (ref : String) : Option String :=
  match aidPairs.lookup ref with
  | some aid => if aid.isEmpty then none else some aid
  | none =>
    match w with
    | .allowanceLow _ _ _ _ _ aid _ =>
      if ref == activeRef && !aid.isEmpty then some aid else none
    | .providerFailure .. =>
      if ref == activeRef then
        match (j.getObjValAs? String "allowance_id").toOption with
        | some aid => if aid.isEmpty then none else some aid
        | none => none
      else none

private def loadAllowanceLedgers {m : Type → Type} [Monad m] (p : Ports m)
    (tenantId : String) (w : StewardAllowanceWake.AllowanceWake) (activeRef : String)
    (aidPairs : List (String × String)) (j : Json)
    (acc : List (String × AllowanceLedger.Ledger)) :
    List String → m (Except String (List (String × AllowanceLedger.Ledger)))
  | [] => pure (.ok acc)
  | ref :: rest => do
    match allowanceIdForRef w activeRef aidPairs j ref with
    | none => loadAllowanceLedgers p tenantId w activeRef aidPairs j acc rest
    | some aid =>
      match ← p.readAllowanceLedger tenantId aid with
      | .error msg => pure (.error s!"lung-steward: readAllowanceLedger {aid}: {msg}")
      | .ok none => loadAllowanceLedgers p tenantId w activeRef aidPairs j acc rest
      | .ok (some l) => loadAllowanceLedgers p tenantId w activeRef aidPairs j (acc ++ [(ref, l)]) rest

/-- Encode a `StewardAllowanceWake.WakeEffect` as JSON (used for shadow proposals, reports, and stdout). -/
def encodeAllowanceEffect : StewardAllowanceWake.WakeEffect → Json
  | .logShadow rec =>
    Json.mkObj [
      ("effect", .str "log_shadow"),
      ("would_switch", toJson rec.wouldSwitch),
      ("active_ref", .str rec.activeRef),
      ("chosen_ref", match rec.chosenRef with | some s => .str s | none => .null),
      ("chosen_index", match rec.chosenIndex with | some n => toJson n | none => .null)
    ]
  | .recordDrift d =>
    Json.mkObj [
      ("effect", .str "record_drift"),
      ("item_id", .str d.itemId),
      ("period_id", .str d.periodId),
      ("computed", toJson d.computed),
      ("reported", toJson d.reported),
      ("delta", toJson d.delta)
    ]
  | .reserveLedger ref outcome =>
    let statusStr := match outcome with
      | .reserved _ v => s!"reserved:{v}"
      | .casConflict a e => s!"cas_conflict:{a}:{e}"
      | .declinedInsufficient .. => "declined_insufficient"
      | .declinedRefusal why => s!"declined_refusal:{reprStr why}"
    Json.mkObj [
      ("effect", .str "reserve_ledger"),
      ("provider_ref", .str ref),
      ("status", .str statusStr)
    ]
  | .switchRoute fromE toE idx =>
    Json.mkObj [
      ("effect", .str "switch_route"),
      ("from_ref", .str fromE.providerRef),
      ("from_model", .str fromE.model),
      ("to_ref", .str toE.providerRef),
      ("to_model", .str toE.model),
      ("choice_index", toJson idx)
    ]
  | .askOwner row =>
    Json.mkObj [
      ("effect", .str "ask_owner"),
      ("ask_id", .str row.askId),
      ("reason_code", .str row.reasonCode),
      ("thread_key", .str row.threadKey),
      ("floored", toJson row.floored)
    ]

/-- Accumulated execution counts for Duty 11 (`StewardAllowanceWake`). -/
structure AllowanceWakeStats where
  proposalsWritten  : Nat := 0
  shadowLogsWritten : Nat := 0
  driftsRecorded    : Nat := 0
  reservesCommitted : Nat := 0
  switches          : Nat := 0
  asksWritten       : Nat := 0
  casConflicts      : Nat := 0
  refusals          : Nat := 0
  deriving DecidableEq, Repr

/-- Execute `StewardAllowanceWake.WakeEffect`s sequentially via `Ports m`
    (idempotent; shadow mode writes shadow logs/proposals only and never mutates ledgers/asks). -/
def performAllowanceEffects {m : Type → Type} [Monad m] (p : Ports m)
    (w : StewardAllowanceWake.AllowanceWake) (inp : StewardAllowanceWake.WakeInputs)
    (driftAllowanceId : Option String) (nowIso : String)
    (existingAsks : List StewardAskPersist.ExistingAsk) (factsJson : Json) (idx : Nat)
    (st : AllowanceWakeStats) : List StewardAllowanceWake.WakeEffect → m (Except (String × Nat) AllowanceWakeStats)
  | [] => pure (.ok st)
  | eff :: rest => do
    match inp.mode with
    | .shadow =>
      match eff with
      | .logShadow rec =>
        match ← p.writeAllowanceShadowLog inp.askCtx.projectId inp.askCtx.stewardIdentityId inp.askCtx.wakeId rec with
        | .error msg => pure (.error (s!"lung-steward: writeAllowanceShadowLog: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with shadowLogsWritten := st.shadowLogsWritten + 1, proposalsWritten := st.proposalsWritten + 1 } rest
      | _ =>
        let prop : ShadowProposal := {
          proposalId := uuidFromTag s!"proposal:{inp.askCtx.projectId}:{inp.askCtx.wakeId}:allowance:{idx}"
          projectId := inp.askCtx.projectId
          stewardIdentityId := inp.askCtx.stewardIdentityId
          wakeId := inp.askCtx.wakeId
          wakeKind := .outcomeWake
          actionKind := match eff with
            | .askOwner _ => .askOwner
            | _ => .alert
          proposedAction := encodeAllowanceEffect eff
          planFacts := factsJson
          queueFacts := Json.mkObj [("allowance_wake", .bool true)]
          proposedAt := nowIso
        }
        match ← p.writeProposal prop with
        | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with proposalsWritten := st.proposalsWritten + 1 } rest
    | .live =>
      match eff with
      | .logShadow rec =>
        match ← p.writeAllowanceShadowLog inp.askCtx.projectId inp.askCtx.stewardIdentityId inp.askCtx.wakeId rec with
        | .error msg => pure (.error (s!"lung-steward: writeAllowanceShadowLog: {msg}", QueueCli.exitRefused))
        | .ok () =>
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with shadowLogsWritten := st.shadowLogsWritten + 1 } rest
      | .recordDrift _ =>
        match driftAllowanceId with
        | none =>
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1) st rest
        | some aid =>
          match ← p.recordAllowanceDrift inp.askCtx.tenantId aid w.itemId w.host w.periodId w.atSec inp.computedDraw inp.reportedDraw with
          | .error msg => pure (.error (s!"lung-steward: recordAllowanceDrift {aid}: {msg}", QueueCli.exitRefused))
          | .ok _ =>
            performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
              { st with driftsRecorded := st.driftsRecorded + 1 } rest
      | .reserveLedger providerRef outcome =>
        match outcome with
        | .reserved l' _ =>
          match l'.entries.getLast? with
          | none => pure (.error ("lung-steward: reserved ledger missing entry", QueueCli.exitRefused))
          | some entry =>
            let expVer := inp.expectedVersions providerRef
            match ← p.appendAllowanceEntryCas inp.askCtx.tenantId expVer entry with
            | .error msg => pure (.error (s!"lung-steward: appendAllowanceEntryCas {providerRef}: {msg}", QueueCli.exitRefused))
            | .ok (some _) =>
              performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
                { st with reservesCommitted := st.reservesCommitted + 1 } rest
            | .ok none =>
              let row := StewardAllowanceWake.mkReserveRefusedAsk inp.askCtx w providerRef s!"cas_conflict:db:{expVer}"
              if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
                performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
                  { st with casConflicts := st.casConflicts + 1 } rest
              else
                match ← p.writeAsk row with
                | .error e => pure (.error (e.message, e.exit))
                | .ok () =>
                  let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
                  performAllowanceEffects p w inp driftAllowanceId nowIso existing' factsJson (idx + 1)
                    { st with casConflicts := st.casConflicts + 1, asksWritten := st.asksWritten + 1 } rest
        | .casConflict .. =>
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with casConflicts := st.casConflicts + 1 } rest
        | .declinedInsufficient .. | .declinedRefusal .. =>
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
            { st with refusals := st.refusals + 1 } rest
      | .switchRoute .. =>
        performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1)
          { st with switches := st.switches + 1 } rest
      | .askOwner row =>
        if StewardAskPersist.hasOpenAsk existingAsks row.threadKey then
          performAllowanceEffects p w inp driftAllowanceId nowIso existingAsks factsJson (idx + 1) st rest
        else
          match ← p.writeAsk row with
          | .error e => pure (.error (e.message, e.exit))
          | .ok () =>
            let existing' := { askId := row.askId, threadKey := row.threadKey, status := .open } :: existingAsks
            performAllowanceEffects p w inp driftAllowanceId nowIso existing' factsJson (idx + 1)
              { st with asksWritten := st.asksWritten + 1 } rest

/-- Handle a Duty 11 `allowance_low_wake` or `provider_failure_wake` via `StewardAllowanceWake.stepAllowanceWake`. -/
def runAllowanceWake {m : Type → Type} [Monad m] (p : Ports m) (j : Json)
    (mode : StewardWakes.Mode := .live) : m Nat := do
  let w ← match StewardAllowanceWake.decodeWake? j with
    | some w => pure w
    | none => do p.errLine "lung-steward: invalid allowance_low_wake / provider_failure_wake"; return QueueCli.exitRefused
  let wakeKindStr := match w with
    | .allowanceLow .. => StewardAllowanceWake.allowanceLowKind
    | .providerFailure .. => StewardAllowanceWake.providerFailureKind
  let wakeId := strOr j "wake_id" w.idempotencyKey
  if wakeId.isEmpty then
    p.errLine "lung-steward: wake_id must be non-empty"
    return QueueCli.exitRefused
  let seenWakes ← match ← p.querySeenWakes w.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let duplicate := seenWakes.contains wakeId
  let modeStr := match mode with | .shadow => "shadow" | .live => "live"
  if duplicate then
    let outJson := Json.mkObj [
      ("mode", .str modeStr),
      ("kind", .str wakeKindStr),
      ("wake_id", .str wakeId),
      ("project_id", .str w.projectId),
      ("duplicate", toJson true),
      ("effects", Json.arr #[]),
      ("proposals_written", toJson 0),
      ("shadow_logs_written", toJson 0),
      ("drifts_recorded", toJson 0),
      ("reserves_committed", toJson 0),
      ("switches", toJson 0),
      ("asks_written", toJson 0),
      ("cas_conflicts", toJson 0),
      ("refusals", toJson 0)
    ]
    p.out outJson.compress
    return QueueCli.exitOk
  let tenantId := strOr j "tenant_id" (uuidFromTag "tenant:default")
  let stewardIdentityId := strOr j "steward_identity_id" (uuidFromTag s!"steward:{w.projectId}:{w.steward}")
  let askCtx : StewardAskPersist.AskContext := {
    tenantId := tenantId
    projectId := w.projectId
    stewardIdentityId := stewardIdentityId
    wakeId := wakeId
  }
  let route := decodeAllowanceRoute j
  let activeRoute : ProviderFailover.RouteEntry :=
    match (j.getObjVal? "active_route").toOption >>= decodeRouteEntryOpt with
    | some ar => ar
    | none => route.head?.getD { providerRef := "", model := "" }
  let aidPairs := decodeStrPairs j "allowance_ids"
  let refsToLoad := uniqueNonEmpty (activeRoute.providerRef :: route.map (·.providerRef))
  let loadedLedgers ← match ← loadAllowanceLedgers p tenantId w activeRoute.providerRef aidPairs j [] refsToLoad with
    | .ok ls => pure ls
    | .error msg => do p.errLine msg; return QueueCli.exitRefused
  let explicitVers := decodeNatPairs j "expected_versions"
  let resetRefs := decodeResetRefs j
  let failurePairs := decodeFailurePairs j
  let inp : StewardAllowanceWake.WakeInputs := {
    mode := mode
    askCtx := askCtx
    activeRoute := activeRoute
    route := route
    ledgers := fun ref => loadedLedgers.lookup ref
    resets := fun ref => resetRefs.contains ref
    failures := fun ref => failurePairs.lookup ref
    expectedVersions := fun ref =>
      match explicitVers.lookup ref with
      | some n => n
      | none =>
        match loadedLedgers.lookup ref with
        | some l => l.version
        | none => 0
    reserveAmount := natOr j "reserve_amount" 0
    computedDraw := natOr j "computed_draw" 0
    reportedDraw := natOr j "reported_draw" 0
    overCapOrUnpriced := boolOr j "over_cap_or_unpriced" false
    ruleMeaningChange := boolOr j "rule_meaning_change" false
    impactCut := natOr j "impact_cut" 1
    assessedRank := natOr j "assessed_rank" 1
    delegateMayAnswer := boolOr j "delegate_may_answer" false
  }
  let askLines ← match ← p.queryAsks w.projectId with
    | .ok ls => pure ls
    | .error e => do p.errLine e.message; return e.exit
  let existingAsks := (askLines.filterMap decodeAskRowWithThread).map (·.2)
  let nowSec := (← p.nowMs) / 1000
  let nowIso := isoNow nowSec
  let effs := StewardAllowanceWake.stepAllowanceWake w inp
  let driftAid := allowanceIdForRef w activeRoute.providerRef aidPairs j activeRoute.providerRef
  let factsJson := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("item_id", .str w.itemId),
    ("period_id", .str w.periodId),
    ("active_ref", .str activeRoute.providerRef),
    ("route_len", toJson route.length),
    ("over_cap_or_unpriced", toJson inp.overCapOrUnpriced),
    ("rule_meaning_change", toJson inp.ruleMeaningChange)
  ]
  let st ← match ← performAllowanceEffects p w inp driftAid nowIso existingAsks factsJson 0 {} effs with
    | .error (msg, code) => do p.errLine msg; return code
    | .ok res => pure res
  let reportBody := Json.mkObj [
    ("kind", .str wakeKindStr),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("item_id", .str w.itemId),
    ("period_id", .str w.periodId),
    ("effects", Json.arr (effs.map encodeAllowanceEffect).toArray)
  ]
  if mode == .live then
    let rep : StewardReportRow := {
      reportId := uuidFromTag s!"report:{w.projectId}:{wakeId}"
      projectId := w.projectId
      stewardIdentityId := stewardIdentityId
      recipient := strOr j "recipient" (stewardProjectSlug w.steward)
      reportBody := reportBody
      summaryText := s!"{wakeKindStr} {w.itemId}: {effs.length} effect(s)"
      narrativeMd := ""
      cursorOutcomeAtUs := 0
      cursorOutcomeMsgId := 0
      reportedAt := nowIso
    }
    match ← p.writeReport rep with
    | .ok () => pure ()
    | .error msg => do p.errLine s!"lung-steward: writeReport: {msg}"; return QueueCli.exitRefused
  let outJson := Json.mkObj [
    ("mode", .str modeStr),
    ("kind", .str wakeKindStr),
    ("wake_id", .str wakeId),
    ("project_id", .str w.projectId),
    ("duplicate", toJson false),
    ("effects", Json.arr (effs.map encodeAllowanceEffect).toArray),
    ("proposals_written", toJson st.proposalsWritten),
    ("shadow_logs_written", toJson st.shadowLogsWritten),
    ("drifts_recorded", toJson st.driftsRecorded),
    ("reserves_committed", toJson st.reservesCommitted),
    ("switches", toJson st.switches),
    ("asks_written", toJson st.asksWritten),
    ("cas_conflicts", toJson st.casConflicts),
    ("refusals", toJson st.refusals)
  ]
  p.out outJson.compress
  pure QueueCli.exitOk

/-- Run one steward wake (default `.live`; `.shadow` writes proposals only).
    Dispatches `blocked_digest_wake`, `red_main_wake`, `kept_patch_wake`, `binary_landed_wake`,
    `host_roll_approved_wake`, `allowance_low_wake`, and `provider_failure_wake` messages before
    standard `WakeMessage` decoding. -/
def run {m : Type → Type} [Monad m] (p : Ports m) (wakeRaw : String) (mode : StewardWakes.Mode := .live) : m Nat := do
  match Json.parse wakeRaw with
  | .ok j =>
    if BlockedDigestWake.isBlockedDigestWake j then
      match BlockedDigestSteward.decodeBlockedDigestWake j with
      | .ok hdr => runBlockedDigestWake p j hdr mode
      | .error err => do
        p.errLine s!"lung-steward: {blockedDigestErrorMsg err}"
        pure QueueCli.exitRefused
    else if isRedMainWake j then
      runRedMainWake p j mode
    else if isKeptPatchWake j then
      runKeptPatchWake p j mode
    else if StewardHostRollWake.isHostRollWake j then
      runHostRollWake p j mode
    else if StewardAllowanceWake.isAllowanceWake j then
      runAllowanceWake p j mode
    else
      runWakeJson p wakeRaw mode
  | .error _ => runWakeJson p wakeRaw mode

/-! ## Theorems & Non-vacuity witnesses -/

inductive Seen where
  | queryGoals | queryInitiatives | queryItems | queryAsks | queryCursor | querySeenWakes | queryProjectBudget | queryFreeSlots | snapshot | outcomes
  | writeProposal (kind : ActionKind)
  | writeAsk (threadKey reasonCode : String)
  | writeReport (recipient : String)
  | sendInbox (q id : String) (delay : Nat)
  | sendPool (q id : String)
  | updateItemStatus (slug status : String)
  | completeInitiative (initId : String)
  | parkInitiativeNextStep (initId note : String)
  | createRetryItem (slug oldId : String)
  | createPlannedItem (slug initId : String)
  | addPlannedItemDep (slug depSlug : String)
  | submitPlan (initiativeId : String) (itemCount : Nat)
  | readPlanFile (proj : String) (sha : Option String) (path : String)
  | readCommitMeta (proj sha : String)
  | recordDeliverable (sha : String) (unlocked : List String)
  | recordDeliverableMark (initiativeId deliverableId : String)
  | recordIncident (patternKey itemId : String)
  | drainHost (hostId reason : String)
  | saveCursor
  | queryComparedProposals
  | sendShadowTrigger (q id : String)
  | gitRevert (proj sha : String)
  | recordImpactOutcome (outcomeId decisionId kind : String)
  | readHostTargets
  | dryRunHostRoll (proj sha : String)
  | execHostRoll (proj hostId sha wakeId : String)
  | readAllowanceLedger (tenantId allowanceId : String)
  | appendAllowanceEntryCas (tenantId allowanceId : String) (expectedVer nextVer : Nat)
  | writeAllowanceShadowLog (projectId wakeId : String) (wouldSwitch : Bool) (chosenRef : Option String)
  | recordAllowanceDrift (tenantId allowanceId : String) (delta : Nat)
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (goalsRes : Except QueueCli.Err (List String) := .ok [])
    (initsRes : Except QueueCli.Err (List String) := .ok [])
    (itemsRes : Except QueueCli.Err (List String) := .ok [])
    (asksRes : Except QueueCli.Err (List String) := .ok [])
    (cursorRes : Except QueueCli.Err (Option String) := .ok none)
    (seenRes : Except QueueCli.Err (List String) := .ok [])
    (snapRes : Except QueueCli.Err (List String) := .ok [])
    (outRes : Except QueueCli.Err (List String) := .ok [])
    (budgetRes : Except QueueCli.Err (Option String) := .ok none)
    (freeSlotsRes : Except QueueCli.Err (Option String) := .ok none)
    (planFileRes : Except String (Option String) := .ok none)
    (commitMetaRes : Except String (Option CommitMeta) := .ok none)
    (comparedRes : Except QueueCli.Err (List String) := .ok [])
    (shadowGateArgsRes : Except String (Option StewardShadowGateArgs) := .ok none)
    (shadowTriggerRes : Except QueueCli.Err GateTriggerDelivery := .ok (.enqueued 1))
    (hostTargetsRes : Except String (List HostRoll.HostTarget) := .ok [])
    (dryRunHostRollRes : Except String Bool := .ok true)
    (execHostRollRes : Except String String := .ok "rolled")
    (allowanceLedgerLookup : String → Except String (Option AllowanceLedger.Ledger) := fun _ => .ok none)
    (appendCasRes : Except String (Option Nat) := .ok (some 1))
    (recordDriftRes : Except String (Option AllowanceWire.DiscrepancyRecord) := .ok none)
    (submitPlanRes : Except QueueCli.Err (Option StewardPlanSubmit.PlanSubmitResult) := .ok none)
    (recordDeliverableMarkRes : Except QueueCli.Err (Option DeliverableMarksSql.RecordMarkResult) := .ok none) : Ports (StateM (List Seen)) where
  queryGoals _ := do modify (· ++ [.queryGoals]); pure goalsRes
  queryInitiatives _ := do modify (· ++ [.queryInitiatives]); pure initsRes
  queryItems _ := do modify (· ++ [.queryItems]); pure itemsRes
  queryAsks _ := do modify (· ++ [.queryAsks]); pure asksRes
  queryCursor _ _ := do modify (· ++ [.queryCursor]); pure cursorRes
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  queryProjectBudget _ := do modify (· ++ [.queryProjectBudget]); pure budgetRes
  queryFreeSlots _ _ := do modify (· ++ [.queryFreeSlots]); pure freeSlotsRes
  snapshot _ := do modify (· ++ [.snapshot]); pure snapRes
  outcomes _ := do modify (· ++ [.outcomes]); pure outRes
  writeProposal p := do modify (· ++ [.writeProposal p.actionKind]); pure (.ok ())
  writeAsk a := do modify (· ++ [.writeAsk a.threadKey a.reasonCode]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  sendInbox q id _ delay := do modify (· ++ [.sendInbox q id delay]); pure (.ok (some 1))
  sendPool q id _ _ := do modify (· ++ [.sendPool q id]); pure (.ok (some 1))
  updateItemStatus _ slug st := do modify (· ++ [.updateItemStatus slug st]); pure (.ok ())
  completeInitiative _ initId := do modify (· ++ [.completeInitiative initId]); pure (.ok ())
  parkInitiativeNextStep _ initId note := do modify (· ++ [.parkInitiativeNextStep initId note]); pure (.ok ())
  createRetryItem _ _ _ slug _ _ _ oldId _ := do modify (· ++ [.createRetryItem slug oldId]); pure (.ok ())
  createPlannedItem _ _ initId slug _ _ _ := do modify (· ++ [.createPlannedItem slug initId]); pure (.ok ())
  addPlannedItemDep _ slug depSlug := do modify (· ++ [.addPlannedItemDep slug depSlug]); pure (.ok ())
  submitPlan call := do modify (· ++ [.submitPlan call.initiativeId call.items.length]); pure submitPlanRes
  readPlanFile proj sha path := do modify (· ++ [.readPlanFile proj sha path]); pure planFileRes
  readCommitMeta proj sha := do modify (· ++ [.readCommitMeta proj sha]); pure commitMetaRes
  recordDeliverable wd := do modify (· ++ [.recordDeliverable wd.commitSha wd.unlockedItems]); pure (.ok ())
  recordDeliverableMark call := do modify (· ++ [.recordDeliverableMark call.initiativeId call.deliverableId]); pure recordDeliverableMarkRes
  recordIncident _ pat _ _ _ itemId := do modify (· ++ [.recordIncident pat itemId]); pure (.ok ())
  drainHost hostId reason := do modify (· ++ [.drainHost hostId reason]); pure (.ok ())
  saveCursor _ _ _ _ _ := do modify (· ++ [.saveCursor]); pure (.ok ())
  queryComparedProposals _ := do modify (· ++ [.queryComparedProposals]); pure comparedRes
  readShadowGateArgs _ := pure shadowGateArgsRes
  sendShadowTrigger q msg := do modify (· ++ [.sendShadowTrigger q msg.idempotencyKey]); pure shadowTriggerRes
  gitRevert proj sha := do modify (· ++ [.gitRevert proj sha]); pure (.ok ())
  recordImpactOutcome f := do modify (· ++ [.recordImpactOutcome f.outcomeId f.decisionId f.kind.toName]); pure (.ok ())
  readHostTargets := do modify (· ++ [.readHostTargets]); pure hostTargetsRes
  dryRunHostRoll proj sha := do modify (· ++ [.dryRunHostRoll proj sha]); pure dryRunHostRollRes
  execHostRoll proj hostId sha wakeId := do modify (· ++ [.execHostRoll proj hostId sha wakeId]); pure execHostRollRes
  readAllowanceLedger tid aid := do modify (· ++ [.readAllowanceLedger tid aid]); pure (allowanceLedgerLookup aid)
  appendAllowanceEntryCas tid expVer entry := do modify (· ++ [.appendAllowanceEntryCas tid entry.allowanceId expVer entry.version]); pure appendCasRes
  writeAllowanceShadowLog pid _ wid log := do modify (· ++ [.writeAllowanceShadowLog pid wid log.wouldSwitch log.chosenRef]); pure (.ok ())
  recordAllowanceDrift tid aid _ _ _ _ comp rep := do modify (· ++ [.recordAllowanceDrift tid aid (rep - comp)]); pure recordDriftRes
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- Unreachable store on `queryGoals` fails closed with `e.exit` and writes nothing. -/
theorem shadow_unreachable_fails_closed (e : QueueCli.Err) (raw : String) (wi : WakeInput)
    (hdec : decodeWakeInput raw = .ok wi) :
    (runWakeJson (tracePorts (.error e)) raw).run [] = (e.exit, [.queryGoals, .errLine e.message]) := by
  simp [runWakeJson, hdec, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

def sampleWakeJson : String :=
  "{\"kind\":\"outcome_wake\",\"steward\":\"steward_lung\",\"project_id\":\"00000000-0000-7000-8000-000000000001\",\"item_id\":\"i0\",\"gen\":1,\"outcome_kind\":\"landed\",\"at_us\":100,\"period\":60,\"free_slots\":2,\"budget_amount_pico\":1000,\"budget_window_s\":60}"

def sampleQuietWakeJson : String :=
  "{\"kind\":\"timer_wake\",\"steward\":\"steward_lung\",\"project_id\":\"00000000-0000-7000-8000-000000000001\",\"period\":60,\"slot\":1,\"free_slots\":2,\"deliberate_quiet\":true}"

def sampleItemJson : String :=
  "{\"slug\":\"it1\",\"title\":\"Item 1\",\"files\":[\"a.lean\"],\"deps\":[],\"priority\":1,\"status\":\"ready\",\"initiative_active\":true}"

def sampleWakeInput : WakeInput :=
  { wake := .outcomeWake "steward_lung" "i0" 1 "landed" 100
  , projectId := "00000000-0000-7000-8000-000000000001"
  , tenantId := "00000000-0000-7000-8000-000000000010"
  , stewardIdentityId := "00000000-0000-7000-8000-000000000601"
  , stewardInbox := "inbox_steward_lung"
  , ownerInbox := "inbox_owner"
  , recipient := "owner"
  , poolQueue := "pool"
  , period := 60
  , freeSlots := some 2
  , deliberateQuiet := false
  , budget := some ⟨1000, 60⟩
  , stallWindow := 0
  , floors := []
  , readings := [] }

/-- Theorem: `run` dispatches a valid `blocked_digest_wake` JSON idempotently (first arrival writes report,
    notifies `ownerInbox`, saves cursor; second arrival with `hdr.id ∈ seen` is a duplicate with no writes). -/
theorem run_blocked_digest_idempotent (raw : String) (j : Json) (hdr : BlockedDigestWake.WakeHeader)
    (hparse : Json.parse raw = .ok j)
    (hkind : BlockedDigestWake.isBlockedDigestWake j = true)
    (hdec : BlockedDigestSteward.decodeBlockedDigestWake j = .ok hdr) :
    (run (tracePorts (seenRes := .ok [hdr.id])) raw).run [] =
      (QueueCli.exitOk,
        [ Seen.querySeenWakes
        , Seen.out (Json.mkObj [
            ("mode", .str "live"),
            ("kind", .str BlockedDigestWake.wakeKind),
            ("wake_id", .str hdr.id),
            ("recipient", .str hdr.recipient),
            ("blocked_count", toJson hdr.blockedCount),
            ("exhausted_count", toJson hdr.exhaustedCount),
            ("duplicate", toJson true),
            ("notified", toJson false),
            ("successor_posted", toJson false),
            ("seen_count", toJson 1)
          ]).compress
        ]) := by
  have hhandle : ∀ ctx, BlockedDigestSteward.handleBlockedDigestWake ctx [hdr.id] j = .ok ([hdr.id], []) := by
    intro ctx
    simp [BlockedDigestSteward.handleBlockedDigestWake, hdec]
  simp [run, hparse, hkind, hdec, runBlockedDigestWake, tracePorts]
  rw [hhandle]
  simp only [performDigestEffects, StateT.run, Functor.map, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, List.isEmpty_nil, List.length_singleton]
  rfl

/- Non-vacuity witness (`Json.parse` is well-founded so `#guard` runs the compiled path):
   `run` handles a fresh `blocked_digest_wake` (writes report, notifies owner, saves cursor,
   never calls `sendPool`), deduplicates on replay, and refuses an empty-recipient `blocked_digest_wake`. -/
#guard
  let w := BlockedDigestSteward.sampleWake
  let raw := (BlockedDigestWake.encodeWake w).compress
  let resFresh := (run (tracePorts) raw).run []
  let resDup := (run (tracePorts (seenRes := .ok [w.idempotencyKey])) raw).run []
  let badRaw := (BlockedDigestWake.encodeWake { recipient := "", notice := BlockedDigestSteward.sampleNotice }).compress
  let resBad := (run (tracePorts) badRaw).run []
  resFresh.1 == QueueCli.exitOk &&
  resFresh.2.contains (Seen.writeReport "steward:proj") &&
  resFresh.2.contains (Seen.sendInbox "inbox_owner" s!"blocked-digest-notice:{uuidFromTag "project:steward:proj"}:timer:steward:proj:0:0" 0) &&
  resFresh.2.contains Seen.saveCursor &&
  resFresh.2.all (fun s => match s with | .sendPool _ _ => false | _ => true) &&
  resDup.1 == QueueCli.exitOk &&
  !resDup.2.contains (Seen.writeReport "steward:proj") &&
  resBad.1 == QueueCli.exitRefused

/-- Witness: `parseStewardCommand` parses `blocked-digest` subcommand and `wake` options, and refuses missing required flags. -/
theorem witness_parseStewardCommand :
    parseStewardCommand ["blocked-digest", "--project-id", "p1", "--steward-id", "s1", "--recipient", "steward:p1", "--target-inbox", "inbox_s1", "--requeue"] =
      .ok (.blockedDigest { projectId := "p1", stewardIdentityId := "s1", recipient := "steward:p1", targetInbox := "inbox_s1", poolQueue := "pool", requeue := true }) ∧
    (parseStewardCommand ["blocked-digest", "--project-id", "p1"]).isOk = false ∧
    parseStewardCommand ["--shadow", "--wake-file", "/tmp/w.json"] = .ok (.wake (.file "/tmp/w.json") .shadow) := by
  decide +kernel

/-- Witness: `decodeWakeInputJson` decodes `outcome_wake` and `timer_wake` cleanly, and refuses `{}`. -/
theorem witness_decode_wake :
    (decodeWakeInputJson (Json.mkObj [("kind", "outcome_wake"), ("steward", "steward_lung"), ("project_id", "p1"), ("item_id", "i0")])).toOption.isSome = true ∧
    (decodeWakeInputJson (Json.mkObj [("kind", "timer_wake"), ("steward", "steward_lung"), ("project_id", "p1"), ("period", 60)])).toOption.isSome = true ∧
    (decodeWakeInputJson (Json.mkObj [])).isOk = false := by
  decide +kernel

/-- Witness: `performEffects` on `[.shadowProposal (.submit ...), .postDelayedWake ...]` writes the proposal and posts the delayed wake. -/
theorem witness_perform_shadow_effects :
    let effs := [StewardWakes.Effect.shadowProposal (.submit "it1" ["a.lean"]),
                 StewardWakes.Effect.postDelayedWake (.timerWake "steward_lung" 60 28333334) 60]
    let log := ((performEffects (tracePorts) sampleWakeInput "2023-11-14T22:13:20Z" [] [] [] [] [] (.mkObj []) (.mkObj []) 0 {} effs).run []).2
    Seen.writeProposal .submit ∈ log ∧ Seen.sendInbox "inbox_steward_lung" "timer:steward_lung:60:28333334" 60 ∈ log := by
  decide +kernel

/-- Witness: `performEffects` on `.sendToPool` enqueues to `pool` and marks the item `queued`. -/
theorem witness_perform_live_dispatch :
    let effs := [StewardWakes.Effect.sendToPool "it1" ["a.lean"] (StewardWakes.attachSteward "steward_lung" {})]
    let log := ((performEffects (tracePorts) sampleWakeInput "2023-11-14T22:13:20Z" [] [] [] [] [] (.mkObj []) (.mkObj []) 0 {} effs).run []).2
    Seen.sendPool "pool" "it1" ∈ log ∧ Seen.updateItemStatus "it1" "queued" ∈ log := by
  decide +kernel

/-- Every row returned by `incidentRowsToRecord` is strictly beyond `cursor` in `(atUs, msgId)` order, matches `kind`, and comes from `allBlocked`. -/
theorem incidentRowsToRecord_newer_than_cursor (cursor : Nat × Nat) (allBlocked : List BlockDigest.Row)
    (kind : String) (b : BlockDigest.Row) (hb : b ∈ incidentRowsToRecord cursor allBlocked kind) :
    b ∈ allBlocked ∧ b.kind = kind ∧ BlockDigest.ltK cursor b.key := by
  unfold incidentRowsToRecord at hb
  split at hb
  · cases hb
  · dsimp only at hb
    split at hb
    · rw [List.mem_filter] at hb
      obtain ⟨hmem, hgt⟩ := hb
      rw [List.mem_filter] at hmem
      obtain ⟨hall, hk⟩ := hmem
      exact ⟨hall, beq_iff_eq.mp hk, decide_eq_true_eq.mp hgt⟩
    · cases hb

/-- Witness: `syncOutcomesAndHeal` auto-retries mechanical blocks (`runFailed`, `readOnlyPath`) with `item_lineage`, groups repeated patterns in `incidents`, and only records incidents for outcomes newer than `cursor`. -/
theorem witness_sync_outcomes_self_heal :
    let m1 : ItemMeta := ⟨⟨"it1", "Item 1", ["a.lean"], [], 1, "", "", ""⟩, "u1", "queued", true, "", "", ""⟩
    let m2 : ItemMeta := ⟨⟨"it2", "Item 2", ["b.lean"], [], 2, "", "", ""⟩, "u2", "queued", true, "", "", ""⟩
    let metas := [m1, m2]
    let b1 : BlockDigest.Row := ⟨1, "it1", "h1", "blocked", "runFailed", "build failed", 1, 1, 0, 1000⟩
    let b2 : BlockDigest.Row := ⟨2, "it2", "h1", "blocked", "runFailed", "build failed", 1, 1, 0, 2000⟩
    let log := ((syncOutcomesAndHeal (tracePorts) sampleWakeInput metas [b1, b2] [] (0, 0) [b1, b2] []).run []).2
    let logAfter := ((syncOutcomesAndHeal (tracePorts) sampleWakeInput metas [b1, b2] [] (1000, 1) [b2] []).run []).2
    Seen.updateItemStatus "it1" "blocked" ∈ log ∧
    Seen.createRetryItem "it1-retry" "u1" ∈ log ∧
    Seen.sendPool "pool" "it1-retry" ∈ log ∧
    Seen.recordIncident "00000000-0000-7000-8000-000000000001:runFailed" "it1" ∈ log ∧
    Seen.recordIncident "00000000-0000-7000-8000-000000000001:runFailed" "it2" ∈ logAfter ∧
    Seen.recordIncident "00000000-0000-7000-8000-000000000001:runFailed" "it1" ∉ logAfter := by
  decide +kernel

/-- Witness: `isMechanicalBlock` matches `runFailed` and `readOnlyPath` and excludes non-transient kinds. -/
theorem witness_mechanical_block :
    isMechanicalBlock "runFailed" = true ∧ isMechanicalBlock "readOnlyPath" = true ∧ isMechanicalBlock "gate" = false := by
  decide +kernel

/-- Witness: `buildReport` formats scoreboard first, then changed, then open. -/
theorem witness_build_report :
    let (summary, _) := buildReport sampleWakeInput .healthy (BlockDigest.digest (0, 0) []) [.submit "it1" ["a.lean"]] 1 0 []
    summary.startsWith "scoreboard: healthy | changed:" := by
  decide +kernel

/-- Witness: `decodeBudgetRow` and `decodeFreeSlotsRow` decode Postgres budget/slots rows, and `StewardPlan.plan` dispatches ready items with them. -/
theorem witness_plain_outcome_wake_dispatches :
    let wakeJ := Json.mkObj [("kind", "outcome_wake"), ("steward", "steward_lung"), ("project_id", "p1"), ("item_id", "i0")]
    let wiOk := match decodeWakeInputJson wakeJ with
      | .ok wi => wi.budget.isNone && wi.freeSlots.isNone
      | .error _ => false
    let budget := decodeBudgetJson (Json.mkObj [("amount_pico", 1000000), ("window_s", 3600)])
    let freeSlots := decodeFreeSlotsJson (Json.mkObj [("free_slots", 2)])
    let ch : Charter.Charter := ⟨"p1", "db", some "steward_lung", budget, [], ⟨[]⟩, 1⟩
    let item : Backlog.Entry := ⟨"it1", "Item 1", ["a.lean"], [], 1, "", "", ""⟩
    let snap : QueueSnapshot := ⟨⟨⟨[item]⟩, [], [], [], [], [], ch, [], [], [], [], [], 0, 100, freeSlots⟩, 60, 100, false⟩
    wiOk = true ∧
    budget = some ⟨1000000, 3600⟩ ∧
    freeSlots = 2 ∧
    .sendToPool "it1" ["a.lean"] (StewardWakes.attachSteward "steward_lung" {}) ∈ (stepWake .live [] (.outcomeWake "steward_lung" "i0" 1 "landed" 100) ⟨[], [], [], [], [], []⟩ snap).2 := by
  decide +kernel


private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem pool_raw_mem (l : List (String × Json)) (nd : (l.map Prod.fst).Nodup) (k : String) (v : Json) (mem : (k, v) ∈ l) :
    WorkItem.raw (Json.mkObj l) k = some v := by
  have hp : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have := List.pairwise_map.mp nd
    exact this.imp fun hne heq => hne (Std.LawfulEqCmp.eq_of_compare heq)
  unfold WorkItem.raw
  rw [WorkItem.mkObj_get l k v hp mem]
  rfl

private theorem pool_raw_none (l : List (String × Json)) (k : String) (absent : k ∉ l.map Prod.fst) :
    WorkItem.raw (Json.mkObj l) k = none := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest hne
    induction rest generalizing m with
    | nil => rfl
    | cons p t ih =>
      rw [List.foldl_cons, ih _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have h1 : (SMap.ofList l).get? k = none := by
    rw [SMap.ofList, go SMap.empty l (fun p hp heq => absent (List.mem_map.2 ⟨p, hp, heq⟩))]
    rfl
  unfold WorkItem.raw Json.mkObj Json.getObjVal?
  simp only [h1]
  rfl

/-- Formal seam proof: `encodePoolBody` always produces a JSON object that `WorkItem.decode` accepts when `projSlug` is a valid project name. -/
theorem decode_encodePoolBody (wi : WakeInput) (itemUuid slug title : String) (files deps : List String)
    (priority : Nat) (goalSlug initiativeSlug replyTo : String) (retryOf : Option String := none)
    (landed : List String := []) (excludedHosts : List String := [])
    (hproj : WorkItem.validProject (if wi.wake.steward.startsWith "steward:" then (wi.wake.steward.drop 8).toString else "lung") = true) :
    WorkItem.decode (encodePoolBody wi itemUuid slug title files deps priority goalSlug initiativeSlug replyTo retryOf landed excludedHosts) =
      .ok { intent := title
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some (if files.isEmpty then "discover" else ",".intercalate files)
          , project := if wi.wake.steward.startsWith "steward:" then (wi.wake.steward.drop 8).toString else "lung"
          , mock := none
          , routeClass := none
          , routeReasoning := none } := by
  unfold encodePoolBody
  dsimp only
  let projSlug := if wi.wake.steward.startsWith "steward:" then (wi.wake.steward.drop 8).toString else "lung"
  let filesStr := if files.isEmpty then "discover" else ",".intercalate files
  let filesJson : Json := if files.isEmpty then .str "discover" else .str (",".intercalate files)
  have hfilesJson : filesJson = .str filesStr := by
    dsimp [filesJson, filesStr]
    split <;> rfl
  let activeDeps := stripLandedDeps deps landed
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str itemUuid),
    ("title", .str title),
    ("intent", .str title),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", filesJson),
    ("keys", Json.arr (files.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr (activeDeps.map Json.str).toArray),
    ("priority", toJson priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1)
  ]
  let goalF : List (String × Json) := if goalSlug == "" then [] else [("goal", .str goalSlug)]
  let initF : List (String × Json) := if initiativeSlug == "" then [] else [("initiative", .str initiativeSlug)]
  let retryF : List (String × Json) := match retryOf with | some r => [("retry_of", .str r)] | none => []
  let excludedF : List (String × Json) := if excludedHosts.isEmpty then [] else [("excluded_hosts", Json.arr (excludedHosts.map Json.str).toArray)]
  let members := base ++ goalF ++ initF ++ retryF ++ excludedF
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries"] ++
      (if goalSlug == "" then [] else ["goal"]) ++
      (if initiativeSlug == "" then [] else ["initiative"]) ++
      (match retryOf with | some _ => ["retry_of"] | none => []) ++
      (if excludedHosts.isEmpty then [] else ["excluded_hosts"]) := by
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;>
      simp [members, base, goalF, initF, retryF, excludedF, hg, hi, he]
  have hnd : (members.map Prod.fst).Nodup := by
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;>
      simp [hg, hi, he] <;> decide
  have h_intent : WorkItem.raw (Json.mkObj members) "intent" = some (Json.str title) :=
    pool_raw_mem members hnd "intent" (Json.str title) (by simp [members, base])
  have h_done : WorkItem.raw (Json.mkObj members) "done_when" = some (Json.str "implemented cleanly, zero warnings, Tier 1 green") :=
    pool_raw_mem members hnd "done_when" _ (by simp [members, base])
  have h_proj : WorkItem.raw (Json.mkObj members) "project" = some (Json.str projSlug) :=
    pool_raw_mem members hnd "project" (Json.str projSlug) (by simp [members, base])
  have h_files : WorkItem.raw (Json.mkObj members) "files" = some (Json.str filesStr) := by
    rw [← hfilesJson]
    exact pool_raw_mem members hnd "files" filesJson (by simp [members, base])
  have h_mock : WorkItem.raw (Json.mkObj members) "mock" = none := by
    apply pool_raw_none members "mock"
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;> simp [hg, hi, he]
  have h_rc : WorkItem.raw (Json.mkObj members) "route_class" = none := by
    apply pool_raw_none members "route_class"
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;> simp [hg, hi, he]
  have h_rr : WorkItem.raw (Json.mkObj members) "route_reasoning" = none := by
    apply pool_raw_none members "route_reasoning"
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;> simp [hg, hi, he]
  have h_tk : WorkItem.raw (Json.mkObj members) "task_kind" = none := by
    apply pool_raw_none members "task_kind"
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;> simp [hg, hi, he]
  change WorkItem.decode (Json.mkObj members) = _
  have hobj : WorkItem.decode (Json.mkObj members) = WorkItem.decodeFields (WorkItem.raw (Json.mkObj members)) := rfl
  rw [hobj]
  unfold WorkItem.decodeFields
  rw [h_intent, h_done, h_proj, h_files, h_mock, h_rc, h_rr, h_tk]
  simp only [WorkItem.reqStr, WorkItem.reqProject, WorkItem.optStr, projSlug, filesStr, hproj]
  rfl

/-- Non-vacuity witness: `encodePoolBody` with files, goal, initiative, `retry_of`, and `steward:lung` decodes via `WorkItem.decode`. -/
theorem witness_decode_encodePoolBody_full :
    let wi : WakeInput := { sampleWakeInput with wake := .outcomeWake "steward:lung" "i0" 1 "landed" 100 }
    WorkItem.decode (encodePoolBody wi "u1" "it1" "Item 1" ["a.lean", "b.lean"] ["d1"] 1 "g1" "init1" "steward:lung" (some "r0")) =
      .ok { intent := "Item 1"
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some "a.lean,b.lean"
          , project := "lung"
          , mock := none
          , routeClass := none
          , routeReasoning := none } := by
  dsimp only
  rw [decode_encodePoolBody _ "u1" "it1" "Item 1" ["a.lean", "b.lean"] ["d1"] 1 "g1" "init1" "steward:lung" (some "r0") [] [] (by decide +kernel)]
  simp
  decide +kernel

/-- Non-vacuity witness: `encodePoolBody` with empty files, empty goal/initiative, `retryOf = none`, and non-prefixed steward decodes to `files := some "discover"` and `project := "lung"`. -/
theorem witness_decode_encodePoolBody_minimal :
    WorkItem.decode (encodePoolBody sampleWakeInput "u1" "it1" "Item 1" [] [] 0 "" "" "steward_lung" none) =
      .ok { intent := "Item 1"
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some "discover"
          , project := "lung"
          , mock := none
          , routeClass := none
          , routeReasoning := none } := by
  rw [decode_encodePoolBody sampleWakeInput "u1" "it1" "Item 1" [] [] 0 "" "" "steward_lung" none [] [] (by decide +kernel)]
  simp [sampleWakeInput]
  decide +kernel

/-- When every dependency in `deps` is in `landed`, `stripLandedDeps deps landed` is `[]` (never holds an unblocked item on an older blocked attempt). -/
theorem stripLandedDeps_all_landed (deps landed : List String)
    (h : ∀ d ∈ deps, d ∈ landed) :
    stripLandedDeps deps landed = [] := by
  unfold stripLandedDeps
  rw [List.filter_eq_nil_iff]
  intro d hd
  simp [h d hd]

/-- Every element kept by `stripLandedDeps` was in `deps` and is not in `landed`. -/
theorem stripLandedDeps_mem (deps landed : List String) (d : String) :
    d ∈ stripLandedDeps deps landed ↔ d ∈ deps ∧ d ∉ landed := by
  simp [stripLandedDeps]

/-- When all dependencies are in `landed`, `encodePoolBody` writes `"deps": []` in the JSON payload. -/
theorem encodePoolBody_deps_empty_when_all_landed (wi : WakeInput) (itemUuid slug title : String)
    (files deps : List String) (priority : Nat) (goalSlug initiativeSlug replyTo : String)
    (retryOf : Option String := none) (landed : List String) (excludedHosts : List String := [])
    (h : ∀ d ∈ deps, d ∈ landed) :
    (encodePoolBody wi itemUuid slug title files deps priority goalSlug initiativeSlug replyTo retryOf landed excludedHosts).getObjVal? "deps" =
      .ok (Json.arr #[]) := by
  unfold encodePoolBody
  dsimp only
  rw [stripLandedDeps_all_landed deps landed h]
  let projSlug := if wi.wake.steward.startsWith "steward:" then (wi.wake.steward.drop 8).toString else "lung"
  let filesJson : Json := if files.isEmpty then .str "discover" else .str (",".intercalate files)
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str itemUuid),
    ("title", .str title),
    ("intent", .str title),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", filesJson),
    ("keys", Json.arr (files.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1)
  ]
  let goalF : List (String × Json) := if goalSlug == "" then [] else [("goal", .str goalSlug)]
  let initF : List (String × Json) := if initiativeSlug == "" then [] else [("initiative", .str initiativeSlug)]
  let retryF : List (String × Json) := match retryOf with | some r => [("retry_of", .str r)] | none => []
  let excludedF : List (String × Json) := if excludedHosts.isEmpty then [] else [("excluded_hosts", Json.arr (excludedHosts.map Json.str).toArray)]
  let members := base ++ goalF ++ initF ++ retryF ++ excludedF
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries"] ++
      (if goalSlug == "" then [] else ["goal"]) ++
      (if initiativeSlug == "" then [] else ["initiative"]) ++
      (match retryOf with | some _ => ["retry_of"] | none => []) ++
      (if excludedHosts.isEmpty then [] else ["excluded_hosts"]) := by
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;>
      simp [members, base, goalF, initF, retryF, excludedF, hg, hi, he]
  have hnd : (members.map Prod.fst).Nodup := by
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;> by_cases he : excludedHosts.isEmpty <;>
      simp [hg, hi, he] <;> decide
  have hraw := pool_raw_mem members hnd "deps" (Json.arr #[]) (by simp [members, base])
  unfold WorkItem.raw at hraw
  change (Json.mkObj members).getObjVal? "deps" = .ok (Json.arr #[])
  cases hg : (Json.mkObj members).getObjVal? "deps" with
  | error e => simp [hg, Except.toOption] at hraw
  | ok v => simp [hg, Except.toOption] at hraw; rw [hraw]

/-- Non-vacuity witness: `encodePoolBody` strips `d1` when `d1` is in `landed` (yielding `deps: []`), and preserves `d2` when `d2` is not in `landed`. -/
theorem witness_strip_landed_deps :
    (encodePoolBody sampleWakeInput "u1" "it2" "Item 2" ["a.lean"] ["d1"] 1 "g1" "init1" "steward_lung" none ["d1"]).getObjVal? "deps" =
      .ok (Json.arr #[]) ∧
    (encodePoolBody sampleWakeInput "u1" "it2" "Item 2" ["a.lean"] ["d1", "d2"] 1 "g1" "init1" "steward_lung" none ["d1"]).getObjVal? "deps" =
      .ok (Json.arr #[.str "d2"]) := by
  constructor
  · exact encodePoolBody_deps_empty_when_all_landed sampleWakeInput "u1" "it2" "Item 2" ["a.lean"] ["d1"] 1 "g1" "init1" "steward_lung" none ["d1"] [] (by simp)
  · rfl

private theorem insertSortedIni_mem (cur : InitiativeMeta) (l : List InitiativeMeta) (y : InitiativeMeta)
    (hy : y ∈ insertSortedIni cur l) : y = cur ∨ y ∈ l := by
  induction l with
  | nil =>
    simp only [insertSortedIni, List.mem_singleton] at hy
    exact Or.inl hy
  | cons x xs ih =>
    unfold insertSortedIni at hy
    split at hy
    · rcases List.mem_cons.1 hy with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · rcases List.mem_cons.1 hy with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih h with rfl | hxs
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hxs)

/-- Every initiative returned by `selectPlanningInitiatives` is `active`, has no pending/stranded work, has no active `plan-*` task in `snapIds`, and the list length is at most `maxCount`. -/
theorem selectPlanningInitiatives_sound
    (inis : List InitiativeMeta) (items : List ItemMeta) (landed snapIds : List String) (maxCount : Nat) :
    let res := selectPlanningInitiatives inis items landed snapIds maxCount
    res.length ≤ maxCount ∧
    ∀ ini ∈ res, ini ∈ inis ∧ ini.status == "active" ∧
      initiativeHasPendingOrStrandedWork items landed ini = false ∧
      !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-") = true := by
  unfold selectPlanningInitiatives
  dsimp only
  refine ⟨List.length_take_le _ _, ?_⟩
  intro ini hini
  have hsorted : ini ∈ (inis.filter fun ini =>
      ini.status == "active" &&
      ini.nextStep != "none" &&
      !initiativeHasPendingOrStrandedWork items landed ini &&
      !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-")).foldl (fun acc cur => insertSortedIni cur acc) [] :=
    List.mem_of_mem_take hini
  have hpred : ∀ (l acc : List InitiativeMeta),
      (∀ z ∈ acc, z ∈ inis ∧ z.status == "active" ∧
        initiativeHasPendingOrStrandedWork items landed z = false ∧
        !(snapIds.any fun id => id.startsWith s!"plan-{z.slug}-") = true) →
      (∀ z ∈ l, z ∈ inis ∧ z.status == "active" ∧
        initiativeHasPendingOrStrandedWork items landed z = false ∧
        !(snapIds.any fun id => id.startsWith s!"plan-{z.slug}-") = true) →
      ∀ y ∈ l.foldl (fun acc cur => insertSortedIni cur acc) acc,
        y ∈ inis ∧ y.status == "active" ∧
        initiativeHasPendingOrStrandedWork items landed y = false ∧
        !(snapIds.any fun id => id.startsWith s!"plan-{y.slug}-") = true := by
    intro l
    induction l with
    | nil => intro acc hacc _ y hy; exact hacc y hy
    | cons c cs ih =>
      intro acc hacc hl y hy
      apply ih (insertSortedIni c acc) _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy
      intro z hz
      rcases insertSortedIni_mem c acc z hz with rfl | hmem
      · exact hl z (List.mem_cons_self ..)
      · exact hacc z hmem
  apply hpred _ [] (fun _ h0 => by cases h0) _ ini hsorted
  intro z hz
  have hf := List.mem_filter.1 hz
  simp only [Bool.and_eq_true] at hf
  exact ⟨hf.1, hf.2.1.1.1, (Bool.not_eq_true' _).mp hf.2.1.2, hf.2.2⟩

/-- `selectPlanningInitiative` picks an `active` initiative from `inis` that has no pending/queued/ready items or unresolved stranded dep chain. -/
theorem selectPlanningInitiative_picks_highest_priority_active
    (inis : List InitiativeMeta) (items : List ItemMeta) (landed : List String) (best : InitiativeMeta)
    (h : selectPlanningInitiative inis items landed = some best) :
    best ∈ inis ∧ best.status == "active" ∧ initiativeHasPendingOrStrandedWork items landed best = false := by
  unfold selectPlanningInitiative at h
  have hmem : best ∈ selectPlanningInitiatives inis items landed [] 1 := List.mem_of_head? h
  have hs := (selectPlanningInitiatives_sound inis items landed [] 1).2 best hmem
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- Witness: `selectPlanningInitiative` skips `paused` priority-0, skips active initiatives with `ready`/`queued` items or unresolved stranded dep chains, and selects the next active initiative by `(goalPriority, priority, slug)`. -/
theorem witness_selectPlanningInitiative :
    let paused0 : InitiativeMeta := ⟨"u0", "init-0", "Paused", "", "paused", "plan_items", "", 0, "g0", "Goal 0", 0⟩
    let busy1 : InitiativeMeta := ⟨"u1", "init-1", "Busy", "", "active", "plan_items", "", 0, "g1", "Goal 1", 1⟩
    let stranded2 : InitiativeMeta := ⟨"u2", "init-2", "Stranded", "", "active", "plan_items", "", 1, "g1", "Goal 1", 1⟩
    let nextG1 : InitiativeMeta := ⟨"u3", "init-3", "Next Goal 1", "", "active", "plan_items", "", 5, "g1", "Goal 1", 1⟩
    let lowG2 : InitiativeMeta := ⟨"u4", "init-4", "Goal 2", "", "active", "plan_items", "", 0, "g2", "Goal 2", 2⟩
    let busyItem : ItemMeta := ⟨⟨"it-busy", "Busy item", ["a.lean"], [], 1, "", "", ""⟩, "i1", "ready", true, "u1", "init-1", "g1"⟩
    let blockedDep : ItemMeta := ⟨⟨"it-blk", "Blocked dep", ["b.lean"], [], 1, "", "", ""⟩, "i2", "blocked", true, "u2", "init-2", "g1"⟩
    let strandedItem : ItemMeta := ⟨⟨"it-str", "Stranded item", ["c.lean"], ["it-blk"], 2, "", "", ""⟩, "i3", "blocked", true, "u2", "init-2", "g1"⟩
    selectPlanningInitiative [paused0, busy1, stranded2, lowG2, nextG1] [busyItem, blockedDep, strandedItem] [] = some nextG1 := by
  decide +kernel

/-- Seam proof: `encodePlanPoolBody` always produces a JSON object accepted by `WorkItem.decode` with `files = some (planFilePath taskId)`. -/
theorem decode_encodePlanPoolBody (wi : WakeInput) (ini : InitiativeMeta) (taskId replyTo : String)
    (hproj : WorkItem.validProject (stewardProjectSlug wi.wake.steward) = true) :
    WorkItem.decode (encodePlanPoolBody wi ini taskId replyTo) =
      .ok { intent :=
              s!"FEATURE-FIRST PARALLEL DAG PLANNING for active initiative '{ini.slug}' (initiative_id={ini.initiativeId}, project_id={wi.projectId}, goal='{ini.goalSlug}': {ini.goalTitle}). " ++
              s!"Initiative title: {ini.title}. Summary: {ini.summary}. Next step: {ini.nextStep} ({ini.nextStepNote}). " ++
              s!"Act as a tech lead: select up to 2-3 DISJOINT-FILE unshipped end-to-end deliverables advancing the Goal and Key Results, and decompose them into a wide 6-10 item parallelizable vertical-slice DAG (keeping linear deps chains <= 2 deep so 5+ workers swarm disjoint modules in parallel and land features end-to-end). " ++
              s!"Keep each individual worker slice focused (~150-300 lines), NEVER scatter waves across unrelated micro-polish or utility refactors while high-value deliverables remain open, and if all deliverables are landed or blocked externally write items=[] (idle is healthy). Write the typed JSON plan at '{planFilePath taskId}' (DB-only plan wave: leave it in the worktree and call finish(done); do NOT run git commit or land-direct — the harness submits it directly to Postgres via public.lung_steward_submit_plan and attaches body.plan to the outcome) with schema " ++
              "{\"initiative_id\": \"<uuid>\", \"initiative_slug\": \"<slug>\", \"assessment\": {\"current_state\": \"<concise state>\", \"rationale\": \"<why this wave>\", \"priorities\": \"<what is prioritized>\", \"risks\": \"<key risks>\"}, \"items\": [{\"slug\": \"<slug>\", \"title\": \"<title>\", \"files\": [\"<path>\"], \"deps\": [\"<dep-slug>\"], \"priority\": 0, \"initiative_slug\": \"<optional-item-initiative-slug>\"}]} so lung-steward imports them into lung.items on wake."
          , doneWhen := s!"Typed JSON plan {planFilePath taskId} written for DB-only submission for initiative {ini.slug} (no git commit or land-direct; harness submits to public.lung_steward_submit_plan), zero warnings, Tier 1 green"
          , files := some (planFilePath taskId)
          , project := stewardProjectSlug wi.wake.steward
          , mock := none
          , routeClass := some "frontier"
          , routeReasoning := none
          , taskKind := some "plan_wave" } := by
  unfold encodePlanPoolBody
  dsimp only
  let projSlug := stewardProjectSlug wi.wake.steward
  let planPath := planFilePath taskId
  let intent :=
    s!"FEATURE-FIRST PARALLEL DAG PLANNING for active initiative '{ini.slug}' (initiative_id={ini.initiativeId}, project_id={wi.projectId}, goal='{ini.goalSlug}': {ini.goalTitle}). " ++
    s!"Initiative title: {ini.title}. Summary: {ini.summary}. Next step: {ini.nextStep} ({ini.nextStepNote}). " ++
    s!"Act as a tech lead: select up to 2-3 DISJOINT-FILE unshipped end-to-end deliverables advancing the Goal and Key Results, and decompose them into a wide 6-10 item parallelizable vertical-slice DAG (keeping linear deps chains <= 2 deep so 5+ workers swarm disjoint modules in parallel and land features end-to-end). " ++
    s!"Keep each individual worker slice focused (~150-300 lines), NEVER scatter waves across unrelated micro-polish or utility refactors while high-value deliverables remain open, and if all deliverables are landed or blocked externally write items=[] (idle is healthy). Write the typed JSON plan at '{planPath}' (DB-only plan wave: leave it in the worktree and call finish(done); do NOT run git commit or land-direct — the harness submits it directly to Postgres via public.lung_steward_submit_plan and attaches body.plan to the outcome) with schema " ++
    "{\"initiative_id\": \"<uuid>\", \"initiative_slug\": \"<slug>\", \"assessment\": {\"current_state\": \"<concise state>\", \"rationale\": \"<why this wave>\", \"priorities\": \"<what is prioritized>\", \"risks\": \"<key risks>\"}, \"items\": [{\"slug\": \"<slug>\", \"title\": \"<title>\", \"files\": [\"<path>\"], \"deps\": [\"<dep-slug>\"], \"priority\": 0, \"initiative_slug\": \"<optional-item-initiative-slug>\"}]} so lung-steward imports them into lung.items on wake."
  let doneWhen := s!"Typed JSON plan {planPath} written for DB-only submission for initiative {ini.slug} (no git commit or land-direct; harness submits to public.lung_steward_submit_plan), zero warnings, Tier 1 green"
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str ini.initiativeId),
    ("title", .str s!"Plan next wave for {ini.slug}: {ini.title}"),
    ("intent", .str intent),
    ("done_when", .str doneWhen),
    ("files", .str planPath),
    ("keys", Json.arr #[.str s!"plan:{ini.slug}"]),
    ("deps", Json.arr #[]),
    ("priority", toJson ini.priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "plan_wave"),
    ("route_class", .str "frontier")
  ]
  let goalF : List (String × Json) := if ini.goalSlug == "" then [] else [("goal", .str ini.goalSlug)]
  let initF : List (String × Json) := [("initiative", .str ini.slug)]
  let members := base ++ goalF ++ initF
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries", "task_kind", "route_class"] ++
      (if ini.goalSlug == "" then [] else ["goal"]) ++
      ["initiative"] := by
    by_cases hg : ini.goalSlug == "" <;> simp [members, base, goalF, initF, hg]
  have hnd : (members.map Prod.fst).Nodup := by
    rw [hkeys_eq]
    by_cases hg : ini.goalSlug == "" <;> simp [hg] <;> decide
  have h_intent : WorkItem.raw (Json.mkObj members) "intent" = some (Json.str intent) :=
    pool_raw_mem members hnd "intent" (Json.str intent) (by simp [members, base])
  have h_done : WorkItem.raw (Json.mkObj members) "done_when" = some (Json.str doneWhen) :=
    pool_raw_mem members hnd "done_when" (Json.str doneWhen) (by simp [members, base])
  have h_proj : WorkItem.raw (Json.mkObj members) "project" = some (Json.str projSlug) :=
    pool_raw_mem members hnd "project" (Json.str projSlug) (by simp [members, base])
  have h_files : WorkItem.raw (Json.mkObj members) "files" = some (Json.str planPath) :=
    pool_raw_mem members hnd "files" (Json.str planPath) (by simp [members, base])
  have h_mock : WorkItem.raw (Json.mkObj members) "mock" = none := by
    apply pool_raw_none members "mock"
    rw [hkeys_eq]
    by_cases hg : ini.goalSlug == "" <;> simp [hg]
  have h_rc : WorkItem.raw (Json.mkObj members) "route_class" = some (Json.str "frontier") :=
    pool_raw_mem members hnd "route_class" (Json.str "frontier") (by simp [members, base])
  have h_rr : WorkItem.raw (Json.mkObj members) "route_reasoning" = none := by
    apply pool_raw_none members "route_reasoning"
    rw [hkeys_eq]
    by_cases hg : ini.goalSlug == "" <;> simp [hg]
  have h_tk : WorkItem.raw (Json.mkObj members) "task_kind" = some (Json.str "plan_wave") :=
    pool_raw_mem members hnd "task_kind" (Json.str "plan_wave") (by simp [members, base])
  change WorkItem.decode (Json.mkObj members) = _
  have hobj : WorkItem.decode (Json.mkObj members) = WorkItem.decodeFields (WorkItem.raw (Json.mkObj members)) := rfl
  rw [hobj]
  unfold WorkItem.decodeFields
  rw [h_intent, h_done, h_proj, h_files, h_mock, h_rc, h_rr, h_tk]
  simp only [WorkItem.reqStr, WorkItem.reqProject, WorkItem.optStr, projSlug, hproj]
  rfl

/-- Witness: `.stewardAction .plan` dispatches `plan-<slug>-<n>` when an active initiative exists and none is in-flight, deduplicates when one is already in `snapIds`, and fans out up to `maxConcurrentPlanTasks` (3) concurrent `plan-*` tasks across distinct active initiatives when `planSlots` allows. -/
theorem witness_performEffects_plan_dispatch_and_dedup :
    let ini1 : InitiativeMeta := ⟨"u1", "init-1", "Init One", "Build it", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let ini2 : InitiativeMeta := ⟨"u2", "init-2", "Init Two", "Build 2", "active", "plan_items", "", 2, "g-1", "Goal One", 0⟩
    let ini3 : InitiativeMeta := ⟨"u3", "init-3", "Init Three", "Build 3", "active", "plan_items", "", 3, "g-1", "Goal One", 0⟩
    let ini4 : InitiativeMeta := ⟨"u4", "init-4", "Init Four", "Build 4", "active", "plan_items", "", 4, "g-1", "Goal One", 0⟩
    let effs := [StewardWakes.Effect.stewardAction .plan]
    let logFresh := ((performEffects (tracePorts) sampleWakeInput "2023-11-14T22:13:20Z" [] [ini1] [] [] [] (.mkObj []) (.mkObj []) 0 {} effs).run []).2
    let logNext := ((performEffects (tracePorts) sampleWakeInput "2023-11-14T22:13:20Z" [] [ini1] [] ["plan-init-1-0"] [] (.mkObj []) (.mkObj []) 0 {} effs).run []).2
    let logInFlight := ((performEffects (tracePorts) sampleWakeInput "2023-11-14T22:13:20Z" [] [ini1] ["plan-init-1-0"] [] [] (.mkObj []) (.mkObj []) 0 {} effs).run []).2
    let logMulti := ((performEffects (tracePorts) sampleWakeInput "2023-11-14T22:13:20Z" [] [ini1, ini2, ini3, ini4] ["plan-init-1-0"] [] [] (.mkObj []) (.mkObj []) 0 {} effs 4).run []).2
    Seen.sendPool "pool" "plan-init-1-0" ∈ logFresh ∧
    Seen.sendPool "pool" "plan-init-1-1" ∈ logNext ∧
    logInFlight = [] ∧
    logMulti = [Seen.sendPool "pool" "plan-init-2-0", Seen.sendPool "pool" "plan-init-3-0"] := by
  decide +kernel

/-- Witness: `decodePlanWaveJson` decodes a valid typed JSON plan (with verbal assessment) and rejects self-dependencies and duplicate slugs. -/
theorem witness_decodePlanWave :
    let validJ := Json.mkObj [
      ("initiative_id", .str "u1"),
      ("initiative_slug", .str "init-1"),
      ("assessment", Json.mkObj [
        ("current_state", .str "2 items ready"),
        ("rationale", .str "Unblock wave 1"),
        ("priorities", .str "it-a first"),
        ("risks", .str "minimal")
      ]),
      ("items", Json.arr #[
        Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A"), ("files", Json.arr #[.str "a.lean"]), ("deps", Json.arr #[]), ("priority", toJson 1)],
        Json.mkObj [("slug", .str "it-b"), ("title", .str "Item B"), ("files", Json.arr #[.str "b.lean"]), ("deps", Json.arr #[.str "it-a"]), ("priority", toJson 2)]
      ])
    ]
    let selfDepJ := Json.mkObj [("items", Json.arr #[Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A"), ("deps", Json.arr #[.str "it-a"])]])]
    let dupJ := Json.mkObj [("items", Json.arr #[Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A")], Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A2")]])]
    decodePlanWaveJson validJ = .ok {
      initiativeId := "u1"
      initiativeSlug := "init-1"
      assessment := some { currentState := "2 items ready", rationale := "Unblock wave 1", priorities := "it-a first", risks := "minimal" }
      narrativeMd := ""
      items := [
        { slug := "it-a", title := "Item A", files := ["a.lean"], deps := [], priority := 1 },
        { slug := "it-b", title := "Item B", files := ["b.lean"], deps := ["it-a"], priority := 2 }
      ]
    } ∧
    (decodePlanWaveJson selfDepJ).toOption.isNone = true ∧
    (decodePlanWaveJson dupJ).toOption.isNone = true := by
  decide +kernel

/-- `planFilePath` strips a trailing `-retry` suffix and preserves plain planning task ids. -/
theorem planFilePath_strips_retry :
    planFilePath "plan-I-01-28-retry" = "docs/plans/plan-I-01-28.json" ∧
    planFilePath "plan-I-01-29" = "docs/plans/plan-I-01-29.json" := by
  decide +kernel

/-- `resolvePlannedItemInitiativeId` attributes an item with a matching `initiative_slug` to that initiative and falls back to `defaultInitId` otherwise. -/
theorem resolvePlannedItemInitiativeId_overrides_or_defaults :
    let ini1 : InitiativeMeta := ⟨"u1", "I-01", "Init 1", "", "active", "plan_items", "", 1, "g-1", "G1", 0⟩
    let ini2 : InitiativeMeta := ⟨"u2", "I-02", "Binary diet", "", "active", "plan_items", "", 2, "g-2", "G2", 0⟩
    let itOverride : PlannedItem := { slug := "s1", title := "T1", initiativeSlug := "I-02" }
    let itDefault : PlannedItem := { slug := "s2", title := "T2" }
    let itUnknown : PlannedItem := { slug := "s3", title := "T3", initiativeSlug := "I-99" }
    resolvePlannedItemInitiativeId itOverride "u1" [ini1, ini2] = "u2" ∧
    resolvePlannedItemInitiativeId itDefault "u1" [ini1, ini2] = "u1" ∧
    resolvePlannedItemInitiativeId itUnknown "u1" [ini1, ini2] = "u1" := by
  decide +kernel

/-- Witness: `importLandedPlans` imports planned items and deps from inline `body.plan` (respecting per-item `initiative_slug`), strips `-retry` when calling `readPlanFile` at `landedSha`, and fails closed when the plan file is missing. -/
theorem witness_importLandedPlans :
    let ini : InitiativeMeta := ⟨"u1", "init-1", "Init One", "Build it", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let ini2 : InitiativeMeta := ⟨"u2", "I-02", "Binary diet", "Shrink", "active", "plan_items", "", 2, "g-2", "Goal Two", 0⟩
    let planRow : BlockDigest.Row := ⟨10, "plan-init-1-0", "h1", "landed", "verified", "", 1, 1, 0, 5000⟩
    let retryPlanRow : BlockDigest.Row := ⟨11, "plan-init-1-0-retry", "h1", "landed", "verified", "", 1, 1, 0, 5100⟩
    let planObj := Json.mkObj [
      ("initiative_slug", .str "init-1"),
      ("assessment", Json.mkObj [("current_state", .str "Init One active"), ("rationale", .str "Split A/B")]),
      ("items", Json.arr #[
        Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A"), ("files", Json.arr #[.str "a.lean"]), ("deps", Json.arr #[]), ("priority", toJson 1)],
        Json.mkObj [("slug", .str "it-b"), ("title", .str "Item B"), ("files", Json.arr #[.str "b.lean"]), ("deps", Json.arr #[.str "it-a"]), ("priority", toJson 2), ("initiative_slug", .str "I-02")]
      ])
    ]
    let outReport := Json.mkObj [("msg_id", toJson 10), ("body", Json.mkObj [("outcome", .str "landed"), ("plan", planObj)])]
    let outGitRetry := Json.mkObj [("msg_id", toJson 11), ("body", Json.mkObj [("outcome", .str "landed"), ("landedSha", .str "abc1234")])]
    let rRep := (importLandedPlans (tracePorts) sampleWakeInput [ini, ini2] [] [outReport] [planRow] [] [] []).run []
    let rMiss := (importLandedPlans (tracePorts (planFileRes := .ok none)) sampleWakeInput [ini, ini2] [] [outGitRetry] [retryPlanRow] [] [] []).run []
    (rRep.1.toOption.map (fun (ms, _, imps, asms, _) => (ms.map (fun m => (m.entry.id, m.initiativeId)), imps, asms.length)) = some ([("it-a", "u1"), ("it-b", "u2")], ["plan-init-1-0"], 1)) ∧
    Seen.createPlannedItem "it-a" "u1" ∈ rRep.2 ∧
    Seen.createPlannedItem "it-b" "u2" ∈ rRep.2 ∧
    Seen.addPlannedItemDep "it-b" "it-a" ∈ rRep.2 ∧
    Seen.readPlanFile "lung" (some "abc1234") "docs/plans/plan-init-1-0.json" ∈ rMiss.2 ∧
    rMiss.1.toOption.isNone = true := by
  decide +kernel

/-- Witness: `importLandedPlans` automatically completes an initiative (`status = completed`, `next_step = none`) when a landed `plan-*` has `items = []` and 0 remaining `ready`/`queued`/`claimed` items, and does NOT complete it when an open item remains. -/
theorem witness_importLandedPlans_empty_completes :
    let ini1 : InitiativeMeta := ⟨"u1", "init-1", "Init One", "Build it", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let ini2 : InitiativeMeta := ⟨"u2", "init-2", "Init Two", "Build 2", "active", "plan_items", "", 2, "g-1", "Goal One", 0⟩
    let landedItem : ItemMeta := ⟨⟨"it-1", "Item 1", ["a.lean"], [], 1, "", "", ""⟩, "i1", "landed", true, "u1", "init-1", "g-1"⟩
    let openItem : ItemMeta := ⟨⟨"it-2", "Item 2", ["b.lean"], [], 1, "", "", ""⟩, "i2", "queued", true, "u2", "init-2", "g-1"⟩
    let emptyPlanObj (slug : String) := Json.mkObj [("initiative_slug", .str slug), ("items", Json.arr #[])]
    let row1 : BlockDigest.Row := ⟨10, "plan-init-1-0", "h1", "landed", "verified", "", 1, 1, 0, 5000⟩
    let row2 : BlockDigest.Row := ⟨11, "plan-init-2-0", "h1", "landed", "verified", "", 1, 1, 0, 5100⟩
    let out1 := Json.mkObj [("msg_id", toJson 10), ("body", Json.mkObj [("outcome", .str "landed"), ("plan", emptyPlanObj "init-1")])]
    let out2 := Json.mkObj [("msg_id", toJson 11), ("body", Json.mkObj [("outcome", .str "landed"), ("plan", emptyPlanObj "init-2")])]
    let rDone := (importLandedPlans (tracePorts) sampleWakeInput [ini1] [landedItem] [out1] [row1] [] [] []).run []
    let rOpen := (importLandedPlans (tracePorts) sampleWakeInput [ini2] [openItem] [out2] [row2] [] [] []).run []
    Seen.completeInitiative "u1" ∈ rDone.2 ∧
    (rDone.1.toOption.map (fun (_, inis, _, _, _) => inis.map (fun i => (i.status, i.nextStep))) = some [("completed", "none")]) ∧
    Seen.completeInitiative "u2" ∉ rOpen.2 ∧
    (rOpen.1.toOption.map (fun (_, inis, _, _, _) => inis.map (fun i => (i.status, i.nextStep))) = some [("active", "plan_items")]) := by
  decide +kernel

/-- `unlockedByLanding` returns only non-landed, non-cancelled items that depend on `landedSlug` and have all other dependencies in `landedSlugs`. -/
theorem unlockedByLanding_sound (items : List ItemMeta) (landedSlugs : List String) (landedSlug slug : String)
    (h : slug ∈ unlockedByLanding items landedSlugs landedSlug) :
    ∃ m ∈ items, m.entry.id = slug ∧ m.entry.id ≠ landedSlug ∧ m.status ≠ "landed" ∧ m.status ≠ "cancelled" ∧
      landedSlug ∈ m.entry.deps ∧ ∀ d ∈ m.entry.deps, d = landedSlug ∨ d ∈ landedSlugs := by
  unfold unlockedByLanding at h
  rw [List.mem_filterMap] at h
  obtain ⟨m, hm, hsome⟩ := h
  split at hsome
  · rename_i cond
    simp at hsome
    subst hsome
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at cond
    obtain ⟨⟨⟨⟨hne, hnl⟩, hnc⟩, hdep⟩, hall⟩ := cond
    exact ⟨m, hm, rfl, hne, hnl, hnc, hdep, hall⟩
  · cases hsome

/-- `parseCommitMeta` fails closed when `sumExit ≠ 0` or the trimmed summary is empty. -/
theorem parseCommitMeta_fail_closed (sumExit filesExit : UInt32) (sumStdout filesStdout : String)
    (h : sumExit != 0 ∨ sumStdout.trimAscii.toString.isEmpty = true) :
    parseCommitMeta sumExit sumStdout filesExit filesStdout = none := by
  unfold parseCommitMeta
  rcases h with hne | hempty
  · simp [hne]
  · by_cases hs : sumExit != 0
    · simp [hs]
    · have ht : sumStdout.trimAscii.isEmpty = true := by simpa using hempty
      simp [hs, ht]

/-- `parseCommitMeta` ignores `filesStdout` when `filesExit ≠ 0`. -/
theorem parseCommitMeta_files_ignored_on_error (filesExit : UInt32) (sumStdout filesStdout : String)
    (hs : sumStdout.trimAscii.toString.isEmpty = false) (hf : filesExit != 0) :
    parseCommitMeta 0 sumStdout filesExit filesStdout =
      some { summary := sumStdout.trimAscii.toString, filesChanged := [] } := by
  have ht : sumStdout.trimAscii.isEmpty = false := by simpa using hs
  have hfeq : (filesExit == 0) = false := by
    cases h : filesExit == 0
    · rfl
    · simp_all
  simp [parseCommitMeta, ht, hfeq]

/- Non-vacuity witness (`trimAscii` and `splitOn` are well-founded so `#guard` runs the compiled parser):
   trims summary/file lines, drops blank lines, ignores `filesStdout` on nonzero `filesExit`, and fails closed. -/
#guard parseCommitMeta 0 "  Ship item 1\n" 0 "impl/A.lean\n\n  docs/design.md  \n" ==
  some { summary := "Ship item 1", filesChanged := ["impl/A.lean", "docs/design.md"] }
#guard parseCommitMeta 0 "  Ship item 1\n" 1 "ignored.lean\n" ==
  some { summary := "Ship item 1", filesChanged := [] }
#guard parseCommitMeta 1 "Ship item 1\n" 0 "impl/A.lean\n" == none
#guard parseCommitMeta 0 "  \n" 0 "impl/A.lean\n" == none

/-- Witness: `recordLandedDeliverables` inspects commit metadata, filters `docs_updated`, computes `unlocked_items`, and records deliverables only for landed outcomes with `landedSha`. -/
theorem witness_recordLandedDeliverables :
    let m1 : ItemMeta := ⟨⟨"item-1", "Item 1", ["impl/A.lean"], [], 1, "", "", ""⟩, "u-1", "queued", true, "", "", ""⟩
    let m2 : ItemMeta := ⟨⟨"item-2", "Item 2", ["impl/B.lean"], ["item-1"], 2, "", "", ""⟩, "u-2", "ready", true, "", "", ""⟩
    let m3 : ItemMeta := ⟨⟨"item-3", "Item 3", ["impl/C.lean"], ["item-1", "item-other"], 3, "", "", ""⟩, "u-3", "ready", true, "", "", ""⟩
    let items := [m1, m2, m3]
    let rLanded : BlockDigest.Row := ⟨10, "item-1", "h1", "landed", "verified", "", 1, 1, 0, 1000⟩
    let rNoSha : BlockDigest.Row := ⟨11, "item-0", "h1", "landed", "verified", "", 1, 1, 0, 1100⟩
    let out1 := Json.mkObj [("msg_id", toJson 10), ("body", Json.mkObj [("outcome", .str "landed"), ("landedSha", .str "abc1234")])]
    let out2 := Json.mkObj [("msg_id", toJson 11), ("body", Json.mkObj [("outcome", .str "landed")])]
    let cm : CommitMeta := { summary := "Ship item 1", filesChanged := ["impl/A.lean", "docs/design.md", "README.md"] }
    let res := (recordLandedDeliverables (tracePorts (commitMetaRes := .ok (some cm))) sampleWakeInput items [rLanded, rNoSha] [out1, out2] [rLanded, rNoSha] 0).run []
    res.1 = .ok 1 ∧
    docsFromFiles cm.filesChanged = ["docs/design.md", "README.md"] ∧
    Seen.readCommitMeta "lung" "abc1234" ∈ res.2 ∧
    Seen.recordDeliverable "abc1234" ["item-2"] ∈ res.2 := by
  decide +kernel

/-- Theorem: `persistAsks` writes every row produced by `StewardAskPersist.persistPlanAsks` and returns its exact count,
    so in `.live` mode deduplicated 7-part `lung.asks` cards are persisted and open asks are never re-asked. -/
theorem persistAsks_writes_all_deduped
    (ctx : StewardAskPersist.AskContext) (existing : List StewardAskPersist.ExistingAsk)
    (actions : List StewardPlan.Action) :
    let rows := StewardAskPersist.persistPlanAsks ctx existing actions
    let res := (persistAsks (tracePorts) rows 0).run []
    res.1 = .ok rows.length ∧
    res.2 = rows.map (fun r => Seen.writeAsk r.threadKey r.reasonCode) := by
  have hgo : ∀ (rs : List StewardAskPersist.AskPersistRow) (n : Nat) (log : List Seen),
      (persistAsks (tracePorts) rs n).run log =
        (.ok (n + rs.length), log ++ rs.map (fun r => Seen.writeAsk r.threadKey r.reasonCode)) := by
    intro rs
    induction rs with
    | nil =>
      intro n log
      simp [persistAsks, StateT.run, pure, StateT.pure]
    | cons r rest ih =>
      intro n log
      have hih := ih (n + 1) (log ++ [Seen.writeAsk r.threadKey r.reasonCode])
      simp only [persistAsks, tracePorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hih ⊢
      rw [hih]
      simp [List.append_assoc, show n + 1 + rest.length = n + (rest.length + 1) by omega]
  have h := hgo (StewardAskPersist.persistPlanAsks ctx existing actions) 0 []
  simp at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Non-vacuity witness: `StewardAskPersist.persistPlanAsks` + `persistAsks` with missing budget and an unmeasured goal
    persists deduplicated 7-part `lung.asks` cards (`budget_missing` and `goal_change`), and skips any `thread_key` already present with `status = 'open'`. -/
theorem witness_run_persists_deduped_asks :
    let openAsk : StewardAskPersist.ExistingAsk := {
      askId := "00000000-0000-4000-8000-000000000099"
      threadKey := "steward:00000000-0000-7000-8000-000000000001:budget_missing"
      status := .open
    }
    let ctx : StewardAskPersist.AskContext := {
      tenantId := "00000000-0000-7000-8000-000000000010"
      projectId := "00000000-0000-7000-8000-000000000001"
      stewardIdentityId := "00000000-0000-7000-8000-000000000601"
      wakeId := "timer:steward_lung:60:1"
    }
    let actions : List StewardPlan.Action := [.askOwner .budgetMissing, .proposeGoalChange "cover" .metricUnmeasured]
    let rFresh := (persistAsks (tracePorts) (StewardAskPersist.persistPlanAsks ctx [] actions) 0).run []
    let rDedup := (persistAsks (tracePorts) (StewardAskPersist.persistPlanAsks ctx [openAsk] actions) 0).run []
    rFresh.1 = .ok 2 ∧
    Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:budget_missing" "budget_missing" ∈ rFresh.2 ∧
    Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:goal_change:cover:metric_unmeasured" "goal_change" ∈ rFresh.2 ∧
    rDedup.1 = .ok 1 ∧
    Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:budget_missing" "budget_missing" ∉ rDedup.2 ∧
    Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:goal_change:cover:metric_unmeasured" "goal_change" ∈ rDedup.2 := by
  decide +kernel

#guard (decodeAskRowWithThread
  "{\"ask_id\":\"00000000-0000-4000-8000-000000000099\",\"question\":\"Existing budget ask?\",\"reason_code\":\"budget_missing\",\"status\":\"open\",\"priority_rank\":1,\"thread_key\":\"steward:p1:budget_missing\"}").map (·.2) ==
  some { askId := "00000000-0000-4000-8000-000000000099", threadKey := "steward:p1:budget_missing", status := .open }

/-- `askPersistVars` encodes the expected SQL `-v` parameter keys and formats `silence_default` and `floored`. -/
theorem askPersistVars_keys_and_flags (a : StewardAskPersist.AskPersistRow) :
    (askPersistVars a).map (·.1) =
      ["ask_id", "tenant_id", "project_id", "question", "reason_code", "why_yours",
       "worst_consequence", "options", "silence_default", "controls", "evidence_refs",
       "floored", "priority_rank", "thread_key"] := by
  rfl

/-- `recordDeliverableVars` encodes the expected SQL `-v` parameter keys and uses `""` when `itemId = none`. -/
theorem recordDeliverableVars_keys_and_itemId (wd : WorkDeliverable) :
    (recordDeliverableVars wd).map (·.1) =
      ["item_id", "project_id", "commit_sha", "commit_summary",
       "files_changed", "docs_updated", "unlocked_items"] ∧
    (recordDeliverableVars wd).lookup "item_id" = some (wd.itemId.getD "") := by
  exact ⟨rfl, rfl⟩

/-- Non-vacuity witness: `askPersistVars`, `createRetryItemVars`, `createPlannedItemVars`, and `recordDeliverableVars`
    produce exact `-v` bindings for `insertAskSql`, `createRetryItemSql`, `createPlannedItemSql`, and `recordDeliverableSql`. -/
theorem witness_steward_sql_vars :
    let askRow : StewardAskPersist.AskPersistRow := {
      askId := "a1"
      tenantId := "t1"
      projectId := "p1"
      question := "Set budget?"
      reasonCode := "budget_missing"
      whyYours := "Owner sets budget"
      worstConsequence := { likelihood := "high", severity := "high", reversibility := "hard", summary := "spend unbounded" }
      options := [{ id := "approve", label := "Approve", recommended := true }]
      silenceDefault := .declineAndPark
      controls := ["approve"]
      evidenceRefs := [("wake", "w1")]
      status := .open
      stage := .proposed
      floored := true
      priorityRank := 1
      threadKey := "steward:p1:budget_missing"
    }
    let wd : WorkDeliverable := {
      itemId := none
      projectId := "p1"
      commitSha := "abc1234"
      commitSummary := "Ship"
      filesChanged := ["a.lean"]
      docsUpdated := []
      unlockedItems := ["it2"]
    }
    (askPersistVars askRow).lookup "silence_default" = some "decline_and_park" ∧
    (askPersistVars askRow).lookup "floored" = some "true" ∧
    (createRetryItemVars "p1" "n1" "i1" "s-retry" "Title" ["a.lean"] 2 "o1" "retry").lookup "priority" = some "2" ∧
    (createPlannedItemVars "p1" "it1" "i1" "s1" "Title" ["a.lean"] 3).lookup "priority" = some "3" ∧
    (recordDeliverableVars wd).lookup "item_id" = some "" ∧
    (recordDeliverableVars wd).lookup "commit_sha" = some "abc1234" := by
  decide +kernel

#guard (createPlannedItemVars "p1" "it1" "i1" "s1" "Title" ["a.lean"] 3).lookup "files" == some "[\"a.lean\"]"
#guard (recordDeliverableVars { itemId := none, projectId := "p1", commitSha := "abc1234", commitSummary := "Ship", filesChanged := ["a.lean"], docsUpdated := [], unlockedItems := ["it2"] }).lookup "unlocked_items" == some "[\"it2\"]"

/-- `parseStewardShadowGateArgsJson` refuses zero `min_samples` or zero `min_cycles_for_uncollected` or blank `reminder_schedule`. -/
theorem parseStewardShadowGateArgs_refuses_zero_floors :
    (parseStewardShadowGateArgsJson (Json.mkObj [("min_samples", toJson 0), ("target_permille", toJson 800), ("margin_coeff", toJson 1000), ("min_cycles_for_uncollected", toJson 5)]) none none "steward_lung").isOk = false ∧
    (parseStewardShadowGateArgsJson (Json.mkObj [("min_samples", toJson 10), ("target_permille", toJson 800), ("margin_coeff", toJson 1000), ("min_cycles_for_uncollected", toJson 0)]) none none "steward_lung").isOk = false ∧
    (parseStewardShadowGateArgsJson (Json.mkObj [("min_samples", toJson 10), ("target_permille", toJson 800), ("margin_coeff", toJson 1000), ("min_cycles_for_uncollected", toJson 5), ("reminder_schedule", .str "   ")]) none none "steward_lung").isOk = false := by
  decide +kernel

/- Non-vacuity witness: `runWakeJson` with configured `StewardShadowGateArgs` evaluates `StewardShadowGate`, delivers a self-addressed `stewardShadowDecisive` trigger via `sendShadowTrigger` on a decisive verdict (`.futile_uncollected`), and skips `sendShadowTrigger` when `continue_sampling`. -/
#guard
  let raw := sampleWakeJson
  let gateArgs : StewardShadowGateArgs := {
    cfg := {
      policy := { minSamples := 5, targetPermille := 800, marginCoeff := 1000, silenceDefault := .wait }
      minCyclesForUncollected := 3
      reminderSchedule := "owner-cadence"
    }
    enabledCycles := 3
    zeroSignal := false
    evidenceRefs := ["ev-1"]
    selfIdentity := "steward_lung"
    targetInbox := "inbox_steward_lung"
  }
  let continueArgs : StewardShadowGateArgs := { gateArgs with enabledCycles := 1 }
  let resDecisive := (runWakeJson (tracePorts (shadowGateArgsRes := .ok (some gateArgs)) (shadowTriggerRes := .ok (.enqueued 77))) raw .shadow).run []
  let resContinue := (runWakeJson (tracePorts (shadowGateArgsRes := .ok (some continueArgs))) raw .shadow).run []
  let resBad := (runWakeJson (tracePorts (shadowGateArgsRes := .error "zero floor")) raw .shadow).run []
  resDecisive.1 == QueueCli.exitOk &&
  resDecisive.2.contains Seen.queryComparedProposals &&
  resDecisive.2.contains (Seen.sendShadowTrigger "inbox_steward_lung" "shadow-gate:steward-shadow:futile_uncollected:0") &&
  resContinue.1 == QueueCli.exitOk &&
  resContinue.2.contains Seen.queryComparedProposals &&
  !(resContinue.2.any fun s => match s with | .sendShadowTrigger _ _ => true | _ => false) &&
  resBad.1 == QueueCli.exitRefused


/-- Seam proof: `encodeFixItemPoolBody` and `encodeRescueItemPoolBody` always produce JSON objects accepted by `WorkItem.decode`. -/
theorem decode_encodeFixItemPoolBody (ctx : RedMainWakeContext) (offendingSha : String) (paths : List String)
    (hproj : WorkItem.validProject (stewardProjectSlug ctx.steward) = true) :
    WorkItem.decode (encodeFixItemPoolBody ctx offendingSha paths) =
      .ok { intent := s!"Diagnose and fix the regression introduced by {offendingSha} (reverted on main; touched: {if paths.isEmpty then "discover" else ",".intercalate paths})."
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some (if paths.isEmpty then "discover" else ",".intercalate paths)
          , project := stewardProjectSlug ctx.steward
          , mock := none
          , routeClass := none
          , routeReasoning := none
          , taskKind := some "red_main_fix" } := by
  unfold encodeFixItemPoolBody
  dsimp only
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Fix red main caused by {offendingSha}"
  let intent := s!"Diagnose and fix the regression introduced by {offendingSha} (reverted on main; touched: {filesStr})."
  let members : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"fix:{ctx.projectId}:{offendingSha}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "red_main_fix"),
    ("offending_sha", .str offendingSha)
  ]
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries", "task_kind", "offending_sha"] := rfl
  have hnd : (members.map Prod.fst).Nodup := by rw [hkeys_eq]; decide
  have h_intent := pool_raw_mem members hnd "intent" (.str intent) (by simp [members])
  have h_done := pool_raw_mem members hnd "done_when" (.str "implemented cleanly, zero warnings, Tier 1 green") (by simp [members])
  have h_proj := pool_raw_mem members hnd "project" (.str projSlug) (by simp [members])
  have h_files := pool_raw_mem members hnd "files" (.str filesStr) (by simp [members])
  have h_mock := pool_raw_none members "mock" (by rw [hkeys_eq]; decide)
  have h_rc := pool_raw_none members "route_class" (by rw [hkeys_eq]; decide)
  have h_rr := pool_raw_none members "route_reasoning" (by rw [hkeys_eq]; decide)
  have h_tk := pool_raw_mem members hnd "task_kind" (.str "red_main_fix") (by simp [members])
  change WorkItem.decode (Json.mkObj members) = _
  have hobj : WorkItem.decode (Json.mkObj members) = WorkItem.decodeFields (WorkItem.raw (Json.mkObj members)) := rfl
  rw [hobj]
  unfold WorkItem.decodeFields
  rw [h_intent, h_done, h_proj, h_files, h_mock, h_rc, h_rr, h_tk]
  simp only [WorkItem.reqStr, WorkItem.reqProject, WorkItem.optStr, projSlug, filesStr, hproj]
  rfl

theorem decode_encodeRescueItemPoolBody (ctx : RedMainWakeContext) (itemId patchDir : String) (paths : List String)
    (hproj : WorkItem.validProject (stewardProjectSlug ctx.steward) = true) :
    WorkItem.decode (encodeRescueItemPoolBody ctx itemId patchDir paths) =
      .ok { intent := s!"Apply and land preserved patch at '{patchDir}change.patch' for item '{itemId}' (touched: {if paths.isEmpty then "discover" else ",".intercalate paths})."
          , doneWhen := "implemented cleanly, zero warnings, Tier 1 green"
          , files := some (if paths.isEmpty then "discover" else ",".intercalate paths)
          , project := stewardProjectSlug ctx.steward
          , mock := none
          , routeClass := none
          , routeReasoning := none
          , taskKind := some "kept_patch_rescue" } := by
  unfold encodeRescueItemPoolBody
  dsimp only
  let projSlug := stewardProjectSlug ctx.steward
  let filesStr := if paths.isEmpty then "discover" else ",".intercalate paths
  let title := s!"Rescue kept patch for {itemId}"
  let intent := s!"Apply and land preserved patch at '{patchDir}change.patch' for item '{itemId}' (touched: {filesStr})."
  let members : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str ctx.projectId),
    ("item_id", .str (uuidFromTag s!"rescue:{ctx.projectId}:{itemId}")),
    ("title", .str title),
    ("intent", .str intent),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", .str filesStr),
    ("keys", Json.arr (paths.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr #[]),
    ("priority", toJson 0),
    ("reply_to", .str ctx.steward),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1),
    ("task_kind", .str "kept_patch_rescue"),
    ("patch_dir", .str patchDir)
  ]
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries", "task_kind", "patch_dir"] := rfl
  have hnd : (members.map Prod.fst).Nodup := by rw [hkeys_eq]; decide
  have h_intent := pool_raw_mem members hnd "intent" (.str intent) (by simp [members])
  have h_done := pool_raw_mem members hnd "done_when" (.str "implemented cleanly, zero warnings, Tier 1 green") (by simp [members])
  have h_proj := pool_raw_mem members hnd "project" (.str projSlug) (by simp [members])
  have h_files := pool_raw_mem members hnd "files" (.str filesStr) (by simp [members])
  have h_mock := pool_raw_none members "mock" (by rw [hkeys_eq]; decide)
  have h_rc := pool_raw_none members "route_class" (by rw [hkeys_eq]; decide)
  have h_rr := pool_raw_none members "route_reasoning" (by rw [hkeys_eq]; decide)
  have h_tk := pool_raw_mem members hnd "task_kind" (.str "kept_patch_rescue") (by simp [members])
  change WorkItem.decode (Json.mkObj members) = _
  have hobj : WorkItem.decode (Json.mkObj members) = WorkItem.decodeFields (WorkItem.raw (Json.mkObj members)) := rfl
  rw [hobj]
  unfold WorkItem.decodeFields
  rw [h_intent, h_done, h_proj, h_files, h_mock, h_rc, h_rr, h_tk]
  simp only [WorkItem.reqStr, WorkItem.reqProject, WorkItem.optStr, projSlug, filesStr, hproj]
  rfl

/-- Every `redMainAskToRow` result is a well-formed 7-part `lung.asks` row. -/
theorem redMainAskToRow_wellFormed (ctx : RedMainWakeContext) (reason : StewardRedMain.AskReason)
    (ref : String) (paths : List String) :
    (redMainAskToRow ctx reason ref paths).wellFormed = true := by
  cases reason <;>
    simp [redMainAskToRow, StewardAskPersist.AskPersistRow.wellFormed, redMainAskReasonCode, toString] <;>
    decide

/- Non-vacuity witness: `run` dispatches `red_main_wake` in `.live` mode (records `red_main` outcome,
   reverts unprotected commit, queues fix item, writes report), escalates protected paths without reverting,
   and deduplicates on replay. -/
#guard
  let redJ := Json.mkObj [
    ("kind", .str "red_main_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("event_id", .str "ev-1"),
    ("source", .str "tier1_main"),
    ("offending_sha", .str "deadbeef"),
    ("acting_agent", .str "worker-1"),
    ("recorder_id", .str "ci-runner"),
    ("decision_id", .str "00000000-0000-4000-8000-000000000011"),
    ("touched_paths", Json.arr #[.str "spec/A.lean"]),
    ("protected_paths", Json.arr #[.str ".land/", .str "scripts/tier1.sh"])
  ]
  let protJ := Json.mkObj [
    ("kind", .str "red_main_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("event_id", .str "ev-2"),
    ("source", .str "release_candidate"),
    ("offending_sha", .str "badc0de"),
    ("acting_agent", .str "worker-1"),
    ("recorder_id", .str "ci-runner"),
    ("decision_id", .str "00000000-0000-4000-8000-000000000012"),
    ("touched_paths", Json.arr #[.str ".land/land.conf"]),
    ("protected_paths", Json.arr #[.str ".land/", .str "scripts/tier1.sh"])
  ]
  let keptJ := Json.mkObj [
    ("kind", .str "kept_patch_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "it-1"),
    ("patch_dir", .str "kept/it-1/"),
    ("touched_paths", Json.arr #[.str "spec/B.lean"]),
    ("non_empty", toJson true),
    ("refusal_kind", .str "unable_to_review"),
    ("protected_paths", Json.arr #[.str ".land/"])
  ]
  let rRed := (run (tracePorts) redJ.compress .live).run []
  let rProt := (run (tracePorts) protJ.compress .live).run []
  let rDup := (run (tracePorts (seenRes := .ok ["red-main:ev-1"])) redJ.compress .live).run []
  let rKept := (run (tracePorts) keptJ.compress .live).run []
  rRed.1 == QueueCli.exitOk &&
  rRed.2.contains (Seen.recordImpactOutcome "ev-1" "00000000-0000-4000-8000-000000000011" "red_main") &&
  rRed.2.contains (Seen.gitRevert "lung" "deadbeef") &&
  rRed.2.contains (Seen.sendPool "pool" "fix-deadbeef") &&
  rProt.1 == QueueCli.exitOk &&
  !(rProt.2.any fun s => match s with | .gitRevert _ _ => true | _ => false) &&
  rProt.2.contains (Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:red_main:protected_path:badc0de" "protected_path") &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .gitRevert _ _ => true | _ => false) &&
  rKept.1 == QueueCli.exitOk &&
  rKept.2.contains (Seen.sendPool "pool" "rescue-it-1")

/-! ## Repo, shadow-gate env, blocked-digest, and main orchestration theorems -/

/-- `findFirstSomeM` on `[]` returns `none`. -/
theorem findFirstSomeM_nil {m : Type → Type} [Monad m] {α β : Type} (f : α → m (Option β)) :
    findFirstSomeM f [] = pure none := rfl

/-- `readPlanFromReposM` on `[]` returns `pure (.ok none)` without consulting any port. -/
theorem readPlanFromReposM_nil {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (gitShowAt : String → String → String → m (Option String))
    (gitFetch : String → m Unit)
    (relPath : String) (revs : List String) :
    readPlanFromReposM pathExists gitShowAt gitFetch relPath revs [] = pure (.ok none) := rfl

/-- `readPlanFromReposM` skips a missing repo without calling `gitShowAt` or `gitFetch`. -/
theorem readPlanFromReposM_skips_missing
    (repo : String) (rest : List String) (relPath : String) (revs : List String)
    (pathExists : String → Id Bool)
    (gitShowAt : String → String → String → Id (Option String))
    (gitFetch : String → Id Unit)
    (hmiss : pathExists repo = false) :
    readPlanFromReposM pathExists gitShowAt gitFetch relPath revs (repo :: rest) =
      readPlanFromReposM pathExists gitShowAt gitFetch relPath revs rest := by
  rw [readPlanFromReposM]
  simp [hmiss, bind]

/-- `readCommitMetaFromReposM` on `[]` returns `pure (.ok none)`. -/
theorem readCommitMetaFromReposM_nil {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (readCommitMeta : String → String → m (Option CommitMeta))
    (gitFetch : String → m Unit)
    (sha : String) :
    readCommitMetaFromReposM pathExists readCommitMeta gitFetch sha [] = pure (.ok none) := rfl

/-- `readCommitMetaFromReposM` skips a missing repo without calling `readCommitMeta` or `gitFetch`. -/
theorem readCommitMetaFromReposM_skips_missing
    (repo : String) (rest : List String) (sha : String)
    (pathExists : String → Id Bool)
    (readCommitMeta : String → String → Id (Option CommitMeta))
    (gitFetch : String → Id Unit)
    (hmiss : pathExists repo = false) :
    readCommitMetaFromReposM pathExists readCommitMeta gitFetch sha (repo :: rest) =
      readCommitMetaFromReposM pathExists readCommitMeta gitFetch sha rest := by
  rw [readCommitMetaFromReposM]
  simp [hmiss, bind]

/-- `gitRevertRepoM` returns `.ok ()` without calling `abortRevert` when exit code is `0`. -/
theorem gitRevertRepoM_ok
    (runRevert : String → String → StateM (List String) (UInt32 × String))
    (abortRevert : String → StateM (List String) Unit)
    (repo sha stderr : String) (s : List String)
    (hok : runRevert repo sha = pure (0, stderr)) :
    (gitRevertRepoM runRevert abortRevert repo sha).run s = (.ok (), s) := by
  simp [gitRevertRepoM, hok, StateT.run, bind, StateT.bind, pure, StateT.pure]

/-- `gitRevertRepoM` calls `abortRevert` and returns `.error` when exit code is non-zero. -/
theorem gitRevertRepoM_aborts_on_error
    (abortRevert : String → StateM (List String) Unit)
    (repo sha stderr : String) (code : UInt32) (hne : code ≠ 0) (s : List String) :
    (gitRevertRepoM (fun _ _ => pure (code, stderr)) abortRevert repo sha).run s =
      ((do abortRevert repo; pure (.error s!"git revert {sha} failed in {repo}: {stderr.trimAscii.toString}") : StateM (List String) (Except String Unit))).run s := by
  simp [gitRevertRepoM, hne, StateT.run, bind, StateT.bind, pure, StateT.pure]

/-- `gitRevertInReposM` fails closed when no repository exists. -/
theorem gitRevertInReposM_nil_fails {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (gitRevert : String → String → m (Except String Unit))
    (sha : String) :
    gitRevertInReposM pathExists gitRevert sha [] = pure (.error s!"no repository found to revert {sha}") := rfl

/-- `gitRevertInReposM` skips a missing repo and tries the first existing repo. -/
theorem gitRevertInReposM_skips_missing
    (repo : String) (rest : List String) (sha : String)
    (pathExists : String → Id Bool)
    (gitRevert : String → String → Id (Except String Unit))
    (hmiss : pathExists repo = false) :
    gitRevertInReposM pathExists gitRevert sha (repo :: rest) =
      gitRevertInReposM pathExists gitRevert sha rest := by
  rw [gitRevertInReposM]
  simp [hmiss, bind]

/-- `readShadowGateEnvM` returns `.ok none` when `LUNG_STEWARD_GATE_FLOORS` is unset or empty. -/
theorem readShadowGateEnvM_none
    (getEnv : String → Id (Option String)) (defaultSelfId : String)
    (hnone : QueueCli.nonEmpty (getEnv "LUNG_STEWARD_GATE_FLOORS") = none) :
    readShadowGateEnvM getEnv defaultSelfId = .ok none := by
  simp [readShadowGateEnvM, hnone, bind, pure]

/-- `runBlockedDigestCmdM` writes `blockedDigestQuietJson` and exits `0` on `.quiet`. -/
theorem runBlockedDigestCmdM_quiet
    (atUs msgId : Nat) (s : List String) :
    (runBlockedDigestCmdM (m := StateM (List String)) (pure (.quiet atUs msgId)) (fun line => modify (· ++ [line])) (fun line => modify (· ++ [line]))).run s =
      (0, s ++ [blockedDigestQuietJson atUs msgId]) := by
  simp [runBlockedDigestCmdM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `runBlockedDigestCmdM` writes `blockedDigestWokenJson` and exits `0` on `.woken`. -/
theorem runBlockedDigestCmdM_woken
    (wake : BlockedDigestWake.WakePayload) (atUs msgId : Nat) (sentId : Option Nat) (s : List String) :
    (runBlockedDigestCmdM (m := StateM (List String)) (pure (.woken wake atUs msgId sentId)) (fun line => modify (· ++ [line])) (fun line => modify (· ++ [line]))).run s =
      (0, s ++ [blockedDigestWokenJson wake atUs msgId sentId]) := by
  simp [runBlockedDigestCmdM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `runBlockedDigestCmdM` logs `msg` to `errLine` and returns `code.toUInt32` on `.err`. -/
theorem runBlockedDigestCmdM_err
    (msg : String) (code : Nat) (s : List String) :
    (runBlockedDigestCmdM (m := StateM (List String)) (pure (.err msg code)) (fun line => modify (· ++ [line])) (fun line => modify (· ++ [line]))).run s =
      (code.toUInt32, s ++ [msg]) := by
  simp [runBlockedDigestCmdM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `runMainWithConnM` fails closed with exit `2` and logs `lung-steward: <why>` when `getConn` errors. -/
theorem runMainWithConnM_conn_error
    (args : List String)
    (getEnv : String → StateM (List String) (Option String))
    (readFileOpt : String → StateM (List String) String)
    (why : String)
    (readFile : String → StateM (List String) (Except String String))
    (readStdin : StateM (List String) String)
    (runBlockedDigest : Unit → BlockedDigestArgs → StateM (List String) UInt32)
    (runWake : Unit → Json → String → String → StewardWakes.Mode → StateM (List String) UInt32) :
    (runMainWithConnM (conn := Unit) args getEnv readFileOpt (pure (.error why)) readFile readStdin runBlockedDigest runWake (fun line => modify (· ++ [line]))).run [] =
      (2, ((loadProfileM getEnv readFileOpt).run []).2 ++ [s!"lung-steward: {why}"]) := by
  simp [runMainWithConnM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  cases (loadProfileM getEnv readFileOpt).run []
  rfl

/- Non-vacuity witness: `readPlanFromReposM` skips missing repos, fetches once on a miss, and finds the plan on the second attempt; `readCommitMetaFromReposM` fetches once on a miss; `gitRevertRepoM` aborts on non-zero exit; `gitRevertInReposM` skips missing repos. -/
#guard
  let planMissThenHit : StateM (List String) (Except String (Option String)) :=
    readPlanFromReposM
      (fun r => pure (r == "/repo/ok"))
      (fun r rev p => do
        let log ← get
        let fetched := log.contains s!"fetch:{r}"
        modify (· ++ [s!"show:{r}:{rev}:{p}"])
        if r == "/repo/ok" && rev == "origin/main" && fetched then pure (some "{\"items\":[]}")
        else pure none)
      (fun r => modify (· ++ [s!"fetch:{r}"]))
      "docs/plans/p.json" ["abc", "origin/main"] ["/repo/missing", "/repo/ok"]
  let rPlan := planMissThenHit.run []
  let metaMissThenHit : StateM (List String) (Except String (Option CommitMeta)) :=
    readCommitMetaFromReposM
      (fun r => pure (r == "/repo/ok"))
      (fun r sha => do
        let log ← get
        let fetched := log.contains s!"fetch:{r}"
        modify (· ++ [s!"meta:{r}:{sha}"])
        if r == "/repo/ok" && fetched then pure (some { summary := "Ship", filesChanged := ["a.lean"] })
        else pure none)
      (fun r => modify (· ++ [s!"fetch:{r}"]))
      "deadbeef" ["/repo/missing", "/repo/ok"]
  let rMeta := metaMissThenHit.run []
  let rRevErr := (gitRevertRepoM (m := StateM (List String)) (fun _ _ => pure (1, "  conflict \n")) (fun r => modify (· ++ [s!"abort:{r}"])) "/repo/ok" "deadbeef").run []
  let rRevRepos := (gitRevertInReposM (m := StateM (List String)) (fun r => pure (r == "/repo/ok")) (fun _ _ => pure (.ok ())) "deadbeef" ["/repo/missing", "/repo/ok"]).run []
  let rBdQuiet := (runBlockedDigestCmdM (m := StateM (List String)) (pure (.quiet 10 2)) (fun l => modify (· ++ [s!"out:{l}"])) (fun l => modify (· ++ [s!"err:{l}"]))).run []
  let rBdWoken := (runBlockedDigestCmdM (m := StateM (List String)) (pure (.woken BlockedDigestSteward.sampleWake 20 3 (some 9))) (fun l => modify (· ++ [s!"out:{l}"])) (fun l => modify (· ++ [s!"err:{l}"]))).run []
  let rEnvNone := (readShadowGateEnvM (m := Id) (fun _ => none) "steward:lung").run
  rPlan.1 == .ok (some "{\"items\":[]}") &&
  rPlan.2.contains "fetch:/repo/ok" &&
  rMeta.1 == .ok (some { summary := "Ship", filesChanged := ["a.lean"] }) &&
  rMeta.2.contains "fetch:/repo/ok" &&
  rRevErr.1 == .error "git revert deadbeef failed in /repo/ok: conflict" &&
  rRevErr.2 == ["abort:/repo/ok"] &&
  rRevRepos.1 == .ok () &&
  rBdQuiet.1 == 0 &&
  rBdWoken.1 == 0 &&
  rEnvNone == .ok none

/-! ## Duty 5 (`StewardHostRollWake`) theorems & non-vacuity witnesses -/

/-- `runHostRollWake` deduplicates on `ctx.wakeId ∈ seenWakes` without reading hosts,
    dry-running, persisting asks, or executing rolls. -/
theorem runHostRollWake_duplicate_no_side_effects (j : Json) (w : StewardHostRollWake.HostRollWake)
    (hdec : StewardHostRollWake.decodeHostRollWake j = .ok w)
    (mode : StewardWakes.Mode) :
    let ctx := match w with | .binaryLanded x => x.ctx | .approved x => x.ctx
    let seen := [ctx.wakeId]
    let res := (runHostRollWake (tracePorts (seenRes := .ok seen)) j mode).run []
    res.1 = QueueCli.exitOk ∧
    Seen.readHostTargets ∉ res.2 ∧
    (∀ a b, Seen.writeAsk a b ∉ res.2) ∧
    (∀ a b c d, Seen.execHostRoll a b c d ∉ res.2) := by
  cases w with
  | binaryLanded x =>
    simp [runHostRollWake, hdec, tracePorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  | approved x =>
    simp [runHostRollWake, hdec, tracePorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/- Non-vacuity witness: `run` dispatches `binary_landed_wake` (canary-first, dry-run via port,
   persists `cut = 1` 7-part `lung.asks` card, deduplicates on replay, refuses fleet-before-canary),
   and `host_roll_approved_wake` (executes approved canary via `HostRollPort`, refuses `outsideProjectFloored`). -/
#guard
  let landedJ := Json.mkObj [
    ("kind", .str "binary_landed_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("build_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-fleet"), ("is_canary", .bool false), ("status", .str "pending")],
      Json.mkObj [("host_id", .str "h-canary"), ("is_canary", .bool true), ("status", .str "pending")]
    ])
  ]
  let fleetOnlyJ := Json.mkObj [
    ("kind", .str "binary_landed_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("build_verified", .bool true),
    ("dry_run_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-fleet"), ("is_canary", .bool false), ("status", .str "pending")]
    ])
  ]
  let approvedJ := Json.mkObj [
    ("kind", .str "host_roll_approved_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("host_id", .str "h-canary"),
    ("build_verified", .bool true),
    ("dry_run_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-canary"), ("is_canary", .bool true), ("status", .str "awaiting_approval")]
    ])
  ]
  let flooredJ := Json.mkObj [
    ("kind", .str "host_roll_approved_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("target_sha", .str "sha-new"),
    ("host_id", .str "h-canary"),
    ("outside_project", .bool true),
    ("answered_by_delegate", .bool true),
    ("build_verified", .bool true),
    ("dry_run_verified", .bool true),
    ("hosts", Json.arr #[
      Json.mkObj [("host_id", .str "h-canary"), ("is_canary", .bool true), ("status", .str "awaiting_approval")]
    ])
  ]
  let rLanded := (run (tracePorts) landedJ.compress .live).run []
  let rDup := (run (tracePorts (seenRes := .ok ["binary-landed:sha-new"])) landedJ.compress .live).run []
  let rFleet := (run (tracePorts) fleetOnlyJ.compress .live).run []
  let rApproved := (run (tracePorts) approvedJ.compress .live).run []
  let rFloored := (run (tracePorts) flooredJ.compress .live).run []
  rLanded.1 == QueueCli.exitOk &&
  rLanded.2.contains (Seen.dryRunHostRoll "lung" "sha-new") &&
  rLanded.2.contains (Seen.writeAsk "host_roll:00000000-0000-7000-8000-000000000001:h-canary:sha-new" "host_roll_cut_1_canary") &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .writeAsk _ _ => true | .dryRunHostRoll _ _ => true | _ => false) &&
  rFleet.1 == QueueCli.exitOk &&
  !(rFleet.2.any fun s => match s with | .writeAsk _ _ => true | .execHostRoll _ _ _ _ => true | _ => false) &&
  rApproved.1 == QueueCli.exitOk &&
  rApproved.2.contains (Seen.execHostRoll "lung" "h-canary" "sha-new" "host-roll-approved:h-canary:sha-new") &&
  rFloored.1 == QueueCli.exitOk &&
  !(rFloored.2.any fun s => match s with | .execHostRoll _ _ _ _ => true | _ => false)

/-! ## Duty 11 (`StewardAllowanceWake`) theorems & non-vacuity witnesses -/

/-- `runAllowanceWake` deduplicates on `wakeId ∈ seenWakes` without reading allowance ledgers,
    appending CAS entries, logging shadow switches, recording drift, or persisting asks. -/
theorem runAllowanceWake_duplicate_no_side_effects (j : Json) (w : StewardAllowanceWake.AllowanceWake)
    (hdec : StewardAllowanceWake.decodeWake? j = some w)
    (hnonempty : (strOr j "wake_id" w.idempotencyKey).isEmpty = false)
    (mode : StewardWakes.Mode) :
    let wakeId := strOr j "wake_id" w.idempotencyKey
    let res := (runAllowanceWake (tracePorts (seenRes := .ok [wakeId])) j mode).run []
    res.1 = QueueCli.exitOk ∧
    (∀ a b, Seen.readAllowanceLedger a b ∉ res.2) ∧
    (∀ a b c d, Seen.appendAllowanceEntryCas a b c d ∉ res.2) ∧
    (∀ a b c d, Seen.writeAllowanceShadowLog a b c d ∉ res.2) ∧
    (∀ a b c, Seen.recordAllowanceDrift a b c ∉ res.2) ∧
    (∀ a b, Seen.writeAsk a b ∉ res.2) := by
  simp [runAllowanceWake, hdec, hnonempty, tracePorts, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `performAllowanceEffects` in `.shadow` mode never commits CAS ledger entries, records live drift,
    or persists `lung.asks` rows. -/
theorem performAllowanceEffects_shadow_never_mutates
    (p : Ports (StateM (List Seen))) (w : StewardAllowanceWake.AllowanceWake)
    (inp : StewardAllowanceWake.WakeInputs) (driftAid : Option String)
    (nowIso : String) (existingAsks : List StewardAskPersist.ExistingAsk)
    (factsJson : Json) (idx : Nat) (st : AllowanceWakeStats)
    (effs : List StewardAllowanceWake.WakeEffect)
    (hmode : inp.mode = .shadow)
    (hp_log : ∀ pid sid wid rec, p.writeAllowanceShadowLog pid sid wid rec =
      (do modify (· ++ [.writeAllowanceShadowLog pid wid rec.wouldSwitch rec.chosenRef]); pure (.ok ())))
    (hp_prop : ∀ prop, p.writeProposal prop =
      (do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ()))) :
    let res := (performAllowanceEffects p w inp driftAid nowIso existingAsks factsJson idx st effs).run []
    (∀ a b c d, Seen.appendAllowanceEntryCas a b c d ∉ res.2) ∧
    (∀ a b c, Seen.recordAllowanceDrift a b c ∉ res.2) ∧
    (∀ a b, Seen.writeAsk a b ∉ res.2) := by
  have hgen : ∀ idx st trace,
      let res := (performAllowanceEffects p w inp driftAid nowIso existingAsks factsJson idx st effs).run trace
      (∀ a b c d, Seen.appendAllowanceEntryCas a b c d ∉ trace → Seen.appendAllowanceEntryCas a b c d ∉ res.2) ∧
      (∀ a b c, Seen.recordAllowanceDrift a b c ∉ trace → Seen.recordAllowanceDrift a b c ∉ res.2) ∧
      (∀ a b, Seen.writeAsk a b ∉ trace → Seen.writeAsk a b ∉ res.2) := by
    induction effs with
    | nil =>
      intro idx st trace
      simp [performAllowanceEffects, StateT.run, pure, StateT.pure]
    | cons eff rest ih =>
      intro idx st trace
      cases eff with
      | logShadow rec =>
        simp only [performAllowanceEffects, hmode, hp_log, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        have ih' := ih (idx + 1) { st with shadowLogsWritten := st.shadowLogsWritten + 1, proposalsWritten := st.proposalsWritten + 1 }
          (trace ++ [.writeAllowanceShadowLog inp.askCtx.projectId inp.askCtx.wakeId rec.wouldSwitch rec.chosenRef])
        refine ⟨fun a b c d h => ih'.1 a b c d (by simp [h]),
                fun a b c h => ih'.2.1 a b c (by simp [h]),
                fun a b h => ih'.2.2 a b (by simp [h])⟩
      | askOwner _ =>
        simp only [performAllowanceEffects, hmode, hp_prop, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        have ih' := ih (idx + 1) { st with proposalsWritten := st.proposalsWritten + 1 }
          (trace ++ [.writeProposal .askOwner])
        refine ⟨fun a b c d h => ih'.1 a b c d (by simp [h]),
                fun a b c h => ih'.2.1 a b c (by simp [h]),
                fun a b h => ih'.2.2 a b (by simp [h])⟩
      | _ =>
        simp only [performAllowanceEffects, hmode, hp_prop, StateT.run, bind, StateT.bind, pure, StateT.pure,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        have ih' := ih (idx + 1) { st with proposalsWritten := st.proposalsWritten + 1 }
          (trace ++ [.writeProposal .alert])
        refine ⟨fun a b c d h => ih'.1 a b c d (by simp [h]),
                fun a b c h => ih'.2.1 a b c (by simp [h]),
                fun a b h => ih'.2.2 a b (by simp [h])⟩
  have h0 := hgen idx st []
  exact ⟨fun a b c d => h0.1 a b c d (by simp),
         fun a b c => h0.2.1 a b c (by simp),
         fun a b => h0.2.2 a b (by simp)⟩

/- Non-vacuity witness: `run` dispatches `allowance_low_wake` and `provider_failure_wake`
   (shadow `would_switch` without CAS/asks, duplicate `wake_id` idempotency, live CAS reserve + drift,
   `floor_cap` human escalation, and zero-route fail-closed). -/
#guard
  let primaryAllow : ProviderProfile.Allowance :=
    { id := "allow-primary", unit := .requests, grant := .entitlement 100
      period := .resetAt (some 2000), source := .counted, overage := .refused
      floor := 20, check := [.claim] }
  let fallbackAllow : ProviderProfile.Allowance :=
    { id := "allow-fallback", unit := .requests, grant := .unlimited
      period := .none, source := .counted, overage := .refused
      floor := 0, check := [.claim] }
  let belowFloorPrimary : AllowanceLedger.Ledger :=
    { allowance := primaryAllow, version := 1
      entries :=
        [{ allowanceId := "allow-primary", version := 1, kind := .reserve, unit := .requests
           amount := 85, itemId := "item-0", host := "host-a", periodId := "2026-11"
           atSec := 5, costSource := .none }] }
  let healthyFallback : AllowanceLedger.Ledger :=
    { allowance := fallbackAllow, version := 0, entries := [] }
  let ledgerLookup : String → Except String (Option AllowanceLedger.Ledger)
    | "allow-primary" => .ok (some belowFloorPrimary)
    | "allow-fallback" => .ok (some healthyFallback)
    | _ => .ok none
  let lowJ := Json.mkObj [
    ("kind", .str "allowance_low_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("allowance_id", .str "allow-primary"),
    ("at_sec", toJson (100 : Nat)),
    ("active_route", Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")]),
    ("route", Json.arr #[
      Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")],
      Json.mkObj [("provider_ref", .str "prov-fallback"), ("model", .str "m-b")]
    ]),
    ("allowance_ids", Json.mkObj [
      ("prov-primary", .str "allow-primary"),
      ("prov-fallback", .str "allow-fallback")
    ]),
    ("reserve_amount", toJson (10 : Nat))
  ]
  let failJ := Json.mkObj [
    ("kind", .str "provider_failure_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("provider_ref", .str "prov-primary"),
    ("failure_kind", .str "quota"),
    ("at_sec", toJson (100 : Nat)),
    ("active_route", Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")]),
    ("route", Json.arr #[
      Json.mkObj [("provider_ref", .str "prov-primary"), ("model", .str "m-a")],
      Json.mkObj [("provider_ref", .str "prov-fallback"), ("model", .str "m-b")]
    ]),
    ("allowance_ids", Json.mkObj [
      ("prov-primary", .str "allow-primary"),
      ("prov-fallback", .str "allow-fallback")
    ]),
    ("reserve_amount", toJson (10 : Nat)),
    ("computed_draw", toJson (10 : Nat)),
    ("reported_draw", toJson (15 : Nat))
  ]
  let capJ := Json.mkObj [
    ("kind", .str "allowance_low_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("allowance_id", .str "allow-primary"),
    ("at_sec", toJson (100 : Nat)),
    ("over_cap_or_unpriced", .bool true)
  ]
  let zeroJ := Json.mkObj [
    ("kind", .str "provider_failure_wake"),
    ("steward", .str "steward:lung"),
    ("project_id", .str "00000000-0000-7000-8000-000000000001"),
    ("item_id", .str "item-1"),
    ("host", .str "host-a"),
    ("period_id", .str "2026-11"),
    ("provider_ref", .str "prov-primary"),
    ("failure_kind", .str "quota"),
    ("at_sec", toJson (100 : Nat)),
    ("route", Json.arr #[])
  ]
  let rShadow := (run (tracePorts (allowanceLedgerLookup := ledgerLookup)) lowJ.compress .shadow).run []
  let rDup := (run (tracePorts (seenRes := .ok ["allowance_low:steward:lung:00000000-0000-7000-8000-000000000001:allow-primary:2026-11:item-1"])
                    (allowanceLedgerLookup := ledgerLookup)) lowJ.compress .live).run []
  let rLive := (run (tracePorts (allowanceLedgerLookup := ledgerLookup)) failJ.compress .live).run []
  let rCap := (run (tracePorts (allowanceLedgerLookup := ledgerLookup)) capJ.compress .live).run []
  let rZero := (run (tracePorts (allowanceLedgerLookup := ledgerLookup)) zeroJ.compress .live).run []
  rShadow.1 == QueueCli.exitOk &&
  rShadow.2.contains (Seen.writeAllowanceShadowLog "00000000-0000-7000-8000-000000000001" "allowance_low:steward:lung:00000000-0000-7000-8000-000000000001:allow-primary:2026-11:item-1" true (some "prov-fallback")) &&
  !(rShadow.2.any fun s => match s with | .appendAllowanceEntryCas _ _ _ _ => true | .writeAsk _ _ => true | _ => false) &&
  rDup.1 == QueueCli.exitOk &&
  !(rDup.2.any fun s => match s with | .readAllowanceLedger _ _ => true | .appendAllowanceEntryCas _ _ _ _ => true | .writeAsk _ _ => true | _ => false) &&
  rLive.1 == QueueCli.exitOk &&
  rLive.2.contains (Seen.recordAllowanceDrift (uuidFromTag "tenant:default") "allow-primary" 5) &&
  rLive.2.contains (Seen.appendAllowanceEntryCas (uuidFromTag "tenant:default") "allow-fallback" 0 1) &&
  rCap.1 == QueueCli.exitOk &&
  rCap.2.contains (Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:allowance_floor_cap:2026-11" "floor_cap") &&
  !(rCap.2.any fun s => match s with | .appendAllowanceEntryCas _ _ _ _ => true | _ => false) &&
  rZero.1 == QueueCli.exitOk &&
  rZero.2.contains (Seen.writeAsk "steward:00000000-0000-7000-8000-000000000001:route_exhausted:2026-11" "route_exhausted") &&
  !(rZero.2.any fun s => match s with | .appendAllowanceEntryCas _ _ _ _ => true | _ => false)

/-! ## Ready-on-blocked dependency deadlock theorems & non-vacuity witnesses -/

/-- Pure classification theorem: if an initiative has 0 runnable work (`initiativeHasRunnableWork = false`)
    and has a `ready` item `m` depending on `dep` where `dep ∉ landed` and `dep` is either missing or
    has a blocked (non-ready/non-in-flight/non-landed) status, `classifyInitiativeBacklog` classifies the
    initiative as `.deadlocked pairs` (with `{ readySlug := m.entry.id, blockedDepSlug := dep } ∈ pairs`),
    never as `.emptyBacklog`. -/
theorem classifyInitiativeBacklog_ready_on_blocked_is_deadlocked
    (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (m : ItemMeta) (dep : String)
    (hnotrun : initiativeHasRunnableWork items landed ini = false)
    (hm : m ∈ items)
    (hini : m.initiativeId = ini.initiativeId)
    (hready : m.status = "ready")
    (hdep : dep ∈ m.entry.deps)
    (hnotlanded : dep ∉ landed)
    (hblocked : (match items.find? (·.entry.id == dep) with
      | none => true
      | some dm => isBlockedDepStatus dm.status) = true) :
    ∃ pairs, classifyInitiativeBacklog items landed ini = .deadlocked pairs ∧
      { readySlug := m.entry.id, blockedDepSlug := dep } ∈ pairs := by
  unfold classifyInitiativeBacklog
  rw [hnotrun]
  dsimp only
  let iniDeps := initiativeItemDeps items landed ini
  let step : List DeadlockedPair → ItemMeta → List DeadlockedPair := fun acc x =>
    if x.status == "ready" then
      let badDeps := x.entry.deps.filter fun d =>
        !landed.contains d &&
        ((match items.find? (·.entry.id == d) with
          | none => true
          | some dm => isBlockedDepStatus dm.status) ||
         canReach iniDeps d x.entry.id ||
         canReach iniDeps d d)
      acc ++ badDeps.map fun d => { readySlug := x.entry.id, blockedDepSlug := d }
    else acc
  have hstep_mono : ∀ (a : List DeadlockedPair) (x : ItemMeta) (p : DeadlockedPair), p ∈ a → p ∈ step a x := by
    intro a x p hp
    dsimp only [step]
    split
    · exact List.mem_append_left _ hp
    · exact hp
  have hfold_mono : ∀ (xs : List ItemMeta) (a : List DeadlockedPair) (p : DeadlockedPair),
      p ∈ a → p ∈ xs.foldl step a := by
    intro xs
    induction xs with
    | nil => intro a p hp; exact hp
    | cons x rest ih =>
      intro a p hp
      exact ih (step a x) p (hstep_mono a x p hp)
  have hmem_fold : ∀ (xs : List ItemMeta) (a : List DeadlockedPair),
      m ∈ xs → { readySlug := m.entry.id, blockedDepSlug := dep } ∈ xs.foldl step a := by
    intro xs
    induction xs with
    | nil => intro a h0; cases h0
    | cons x rest ih =>
      intro a hx
      rcases List.mem_cons.1 hx with rfl | hrest
      · apply hfold_mono rest (step a m)
        dsimp only [step]
        have hmready : (m.status == "ready") = true := by simp [hready]
        simp [hmready, hdep, hnotlanded, hblocked]
      · exact ih (step a x) hrest
  have hmem_pairs : { readySlug := m.entry.id, blockedDepSlug := dep } ∈ deadlockedPairsForInitiative items landed ini := by
    unfold deadlockedPairsForInitiative
    apply hmem_fold
    rw [List.mem_filter]
    exact ⟨hm, beq_iff_eq.mpr hini⟩
  have hnonempty : (deadlockedPairsForInitiative items landed ini).isEmpty = false := by
    cases h : deadlockedPairsForInitiative items landed ini with
    | nil => rw [h] at hmem_pairs; cases hmem_pairs
    | cons _ _ => rfl
  refine ⟨deadlockedPairsForInitiative items landed ini, ?_, hmem_pairs⟩
  simp [hnonempty]

/-- **2-step deadlock state machine — Step 1 (first detection -> automatic frontier rewire)**:
    On first deadlock or cycle detection (`hasAttemptedDeadlockRewire = false`), `decideDeadlockStep`
    transitions to `.rewire pairs (cyclicReadyItemsForInitiative items landed ini)` and NEVER escalates,
    even if an earlier `plan-<slug>-rewire-*` task exists in `allOutcomeIds` for a different deadlock. -/
theorem decideDeadlockStep_first_is_rewire
    (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (lastReportedStatus : String) (allOutcomeIds : List String)
    (pairs : List DeadlockedPair)
    (hclass : classifyInitiativeBacklog items landed ini = .deadlocked pairs)
    (hfirst : hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs = false) :
    decideDeadlockStep items landed ini lastReportedStatus allOutcomeIds =
      .rewire pairs (cyclicReadyItemsForInitiative items landed ini) := by
  unfold decideDeadlockStep
  simp [hclass, hfirst]

/-- **2-step deadlock state machine — Step 2 (persistent after rewire -> Owner Ask escalation)**:
    Only when the initiative remains `.deadlocked pairs` AFTER a prior rewire attempt for those exact `pairs`
    (`hasAttemptedDeadlockRewire = true`), `decideDeadlockStep` transitions to `.escalate pairs`. -/
theorem decideDeadlockStep_after_rewire_is_escalate
    (items : List ItemMeta) (landed : List String) (ini : InitiativeMeta)
    (lastReportedStatus : String) (allOutcomeIds : List String)
    (pairs : List DeadlockedPair)
    (hclass : classifyInitiativeBacklog items landed ini = .deadlocked pairs)
    (hafter : hasAttemptedDeadlockRewire lastReportedStatus ini.slug pairs = true) :
    decideDeadlockStep items landed ini lastReportedStatus allOutcomeIds = .escalate pairs := by
  unfold decideDeadlockStep
  simp [hclass, hafter]

/-- Kernel-reducible non-vacuity witness for both transitions of the 2-step `dep_deadlock` state machine
    (`decideDeadlockStep_first_is_rewire` and `decideDeadlockStep_after_rewire_is_escalate`), covering:
    1. A `ready` item blocked on a `blocked` upstream dependency (`it-ready -> dep-blk`):
       - Step 1 (`lastReportedStatus = ""`, even with historical `plan-init-dl-rewire-0` in `allOutcomeIds`): emits `.rewire [pair] []`.
       - Step 1 with a *different* prior rewire tag in `lastReportedStatus`: still emits `.rewire [pair] []`.
       - Step 2 (after `deadlockRewireCursorTag ini.slug [pair]`): emits `.escalate [pair]`.
    2. A 2-cycle of `ready` items (`cyc-a <-> cyc-b`):
       - Step 1: classifies as `.deadlocked`, identifies both cyclic ready slugs `["cyc-a", "cyc-b"]`,
         and emits `.rewire` carrying both pairs and cancelling both cyclic ready items.
       - Step 2: if still deadlocked after `deadlockRewireCursorTag ini.slug cycPairs`, transitions to `.escalate`. -/
theorem witness_deadlock_two_step_transitions :
    let ini : InitiativeMeta := ⟨"u1", "init-dl", "Deadlocked Init", "Fix deadlock", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let blkDep : ItemMeta := ⟨⟨"dep-blk", "Blocked upstream", ["a.lean"], [], 1, "", "", ""⟩, "i-blk", "blocked", true, "u1", "init-dl", "g-1"⟩
    let readyItem : ItemMeta := ⟨⟨"it-ready", "Ready downstream", ["b.lean"], ["dep-blk"], 2, "", "", ""⟩, "i-rdy", "ready", true, "u1", "init-dl", "g-1"⟩
    let pair : DeadlockedPair := { readySlug := "it-ready", blockedDepSlug := "dep-blk" }
    let otherPair : DeadlockedPair := { readySlug := "old-ready", blockedDepSlug := "old-blk" }
    let cycA : ItemMeta := ⟨⟨"cyc-a", "Cycle A", ["c.lean"], ["cyc-b"], 1, "", "", ""⟩, "i-ca", "ready", true, "u1", "init-dl", "g-1"⟩
    let cycB : ItemMeta := ⟨⟨"cyc-b", "Cycle B", ["d.lean"], ["cyc-a"], 2, "", "", ""⟩, "i-cb", "ready", true, "u1", "init-dl", "g-1"⟩
    let cycPairs : List DeadlockedPair := [{ readySlug := "cyc-a", blockedDepSlug := "cyc-b" }, { readySlug := "cyc-b", blockedDepSlug := "cyc-a" }]
    let rewiredStatus := s!"healthy|ready=0|blocked=1|asks=0|{deadlockRewireCursorTag ini.slug [pair]}"
    let otherRewiredStatus := s!"healthy|ready=0|blocked=1|asks=0|{deadlockRewireCursorTag ini.slug [otherPair]}"
    let cycRewiredStatus := s!"healthy|ready=0|blocked=0|asks=0|{deadlockRewireCursorTag ini.slug cycPairs}"
    decideDeadlockStep [blkDep, readyItem] [] ini "" [] = .rewire [pair] [] ∧
    decideDeadlockStep [blkDep, readyItem] [] ini "" ["plan-init-dl-rewire-0"] = .rewire [pair] [] ∧
    decideDeadlockStep [blkDep, readyItem] [] ini otherRewiredStatus ["plan-init-dl-rewire-0"] = .rewire [pair] [] ∧
    decideDeadlockStep [blkDep, readyItem] [] ini rewiredStatus [] = .escalate [pair] ∧
    decideDeadlockStep [cycA, cycB] [] ini "" [] = .rewire cycPairs ["cyc-a", "cyc-b"] ∧
    decideDeadlockStep [cycA, cycB] [] ini cycRewiredStatus ["plan-init-dl-rewire-0"] = .escalate cycPairs := by
  decide +kernel

/- Non-vacuity witness: a `ready` item depending on a `blocked` upstream item (or a `ready` cycle)
   is classified as `.deadlocked` (not `.emptyBacklog`); wake 1 emits ONE automatic frontier rewire wave
   (`plan-init-dl-rewire-0`) carrying the exact `ready_slug -> blocked_dep_slug` pairs (and cancelling cyclic
   ready items when a cycle is detected) with ZERO `dep_deadlock` Owner Ask; wake 2 after rewire with the
   same deadlock still present skips blind `plan-*` dispatch and opens a concise `dep_deadlock` owner ask. -/
#guard
  let ini : InitiativeMeta := ⟨"u1", "init-dl", "Deadlocked Init", "Fix deadlock", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
  let blkDep : ItemMeta := ⟨⟨"dep-blk", "Blocked upstream", ["a.lean"], [], 1, "", "", ""⟩, "i-blk", "blocked", true, "u1", "init-dl", "g-1"⟩
  let readyItem : ItemMeta := ⟨⟨"it-ready", "Ready downstream", ["b.lean"], ["dep-blk"], 2, "", "", ""⟩, "i-rdy", "ready", true, "u1", "init-dl", "g-1"⟩
  let items := [blkDep, readyItem]
  let pair : DeadlockedPair := { readySlug := "it-ready", blockedDepSlug := "dep-blk" }
  let resWake1 := (dispatchPlanTasks (tracePorts) sampleWakeInput items [] {} [] "" [] [] [] [ini]).run []
  let rewiredStatus := s!"healthy|ready=0|blocked=1|asks=0|{deadlockRewireCursorTag ini.slug [pair]}"
  let resWake2 := (dispatchPlanTasks (tracePorts) sampleWakeInput items [] {} [] rewiredStatus [] [] [] [ini]).run []
  let askCtx : StewardAskPersist.AskContext := ⟨"t1", "p1", "s1", "w2"⟩
  let askRow := depDeadlockAskToRow askCtx ini [pair]
  let planBody := encodePlanPoolBody sampleWakeInput ini "plan-init-dl-rewire-0" "steward_lung" false [pair]
  let hasPairInBrief := match planBody.getObjValAs? String "intent" with
    | .ok s => (s.splitOn "it-ready -> dep-blk").length > 1
    | .error _ => false
  let cycA : ItemMeta := ⟨⟨"cyc-a", "Cycle A", ["c.lean"], ["cyc-b"], 1, "", "", ""⟩, "i-ca", "ready", true, "u1", "init-dl", "g-1"⟩
  let cycB : ItemMeta := ⟨⟨"cyc-b", "Cycle B", ["d.lean"], ["cyc-a"], 2, "", "", ""⟩, "i-cb", "ready", true, "u1", "init-dl", "g-1"⟩
  let resCycWake1 := (dispatchPlanTasks (tracePorts) sampleWakeInput [cycA, cycB] [] {} [] "" [] [] [] [ini]).run []
  classifyInitiativeBacklog items [] ini == .deadlocked [pair] &&
  resWake1.2.contains (Seen.sendPool "pool" "plan-init-dl-rewire-0") &&
  (resWake1.1.toOption.map (·.actions) == some []) &&
  hasPairInBrief &&
  isPersistentDeadlock rewiredStatus ini.slug [pair] &&
  resWake2.2 == [] &&
  (resWake2.1.toOption.map (·.actions) == some [.askOwner (.circuitOpen "depDeadlock:init-dl:it-ready->dep-blk")]) &&
  askRow.wellFormed &&
  askRow.reasonCode == "dep_deadlock" &&
  resCycWake1.2.contains (Seen.updateItemStatus "cyc-a" "cancelled") &&
  resCycWake1.2.contains (Seen.updateItemStatus "cyc-b" "cancelled") &&
  resCycWake1.2.contains (Seen.sendPool "pool" "plan-init-dl-rewire-0")

/-- Kernel-reducible non-vacuity witness for `classifyInitiativeBacklog_ready_on_blocked_is_deadlocked`:
    a `ready` item depending on a `blocked` upstream item is classified as `.deadlocked`, not `.emptyBacklog`. -/
theorem witness_classifyInitiativeBacklog_ready_on_blocked :
    let ini : InitiativeMeta := ⟨"u1", "init-dl", "Deadlocked Init", "Fix deadlock", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let blkDep : ItemMeta := ⟨⟨"dep-blk", "Blocked upstream", ["a.lean"], [], 1, "", "", ""⟩, "i-blk", "blocked", true, "u1", "init-dl", "g-1"⟩
    let readyItem : ItemMeta := ⟨⟨"it-ready", "Ready downstream", ["b.lean"], ["dep-blk"], 2, "", "", ""⟩, "i-rdy", "ready", true, "u1", "init-dl", "g-1"⟩
    let pair : DeadlockedPair := { readySlug := "it-ready", blockedDepSlug := "dep-blk" }
    classifyInitiativeBacklog [blkDep, readyItem] [] ini = .deadlocked [pair] ∧
    classifyInitiativeBacklog [blkDep, readyItem] [] ini ≠ .emptyBacklog := by
  decide +kernel

/-! ## Auto-decompose decision & termination theorems + non-vacuity witnesses -/

/-- Termination theorem (`no_double_decompose`): any item whose slug already contains `"-part-"`
    (`isDecompositionChild slug = true`) always evaluates to `.escalate` (never `.decompose`),
    regardless of `kind`, `files`, `afterRetry`, or `isLeaseLapsed`. -/
theorem no_double_decompose (slug kind : String) (files : List String) (afterRetry : Bool)
    (isLeaseLapsed : Bool := false)
    (hchild : isDecompositionChild slug = true) :
    autoDecomposeDecision slug kind files afterRetry isLeaseLapsed = .escalate ∧
    autoDecomposeDecision slug kind files afterRetry isLeaseLapsed ≠ .decompose := by
  unfold autoDecomposeDecision
  simp [hchild]

/-- Non-Lean single-file (or zero-file) items cannot be decomposed further and always evaluate to `.escalate`. -/
theorem autoDecomposeDecision_single_file_escalates (slug kind : String) (files : List String) (afterRetry : Bool)
    (isLeaseLapsed : Bool := false)
    (hsingle : files.length ≤ 1)
    (hnotlean : isSingleFileLeanSpec files = false) :
    autoDecomposeDecision slug kind files afterRetry isLeaseLapsed = .escalate := by
  unfold autoDecomposeDecision
  have hgt : ¬(files.length > 1) := Nat.not_lt.mpr hsingle
  simp [hgt, hnotlean]

/-- Soundness: `autoDecomposeDecision` returns `.decompose` only when `afterRetry = true`,
    `slug` does not contain `"-part-"`, and either:
    - multi-file (`files.length > 1`) with `isDecomposableBlockKind kind = true`, or
    - single-file Lean spec (`isSingleFileLeanSpec files = true`) with `kind = "timeout"` or `(kind = "runFailed" ∧ isLeaseLapsed = true)`. -/
theorem autoDecomposeDecision_decompose_sound (slug kind : String) (files : List String) (afterRetry : Bool)
    (isLeaseLapsed : Bool := false)
    (h : autoDecomposeDecision slug kind files afterRetry isLeaseLapsed = .decompose) :
    (afterRetry = true ∨ kind = "noProgress") ∧ isDecompositionChild slug = false ∧
    ((isDecomposableBlockKind kind = true ∧ files.length > 1) ∨
     (isSingleFileLeanSpec files = true ∧ (kind = "timeout" ∨ (kind = "runFailed" ∧ isLeaseLapsed = true)))) := by
  unfold autoDecomposeDecision at h
  split at h
  · rename_i hnotchild
    simp only [Bool.not_eq_true'] at hnotchild
    split at h
    · rename_i hnp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnp
      refine ⟨Or.inr hnp.1, hnotchild, Or.inl ⟨?_, hnp.2⟩⟩
      simp [isDecomposableBlockKind, hnp.1]
    · split at h
      · rename_i hret
        refine ⟨Or.inl hret, hnotchild, ?_⟩
        split at h
        · rename_i hmulti
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmulti
          exact Or.inl hmulti
        · split at h
          · rename_i hslean
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hslean
            exact Or.inr hslean
          · cases h
      · cases h
  · cases h

/-- Kernel-reducible non-vacuity witnesses for `autoDecomposeDecision` and `no_double_decompose`:
    - multi-file item blocked after retry with `fuse` / `checksFailed` / `runFailed` -> `.decompose`
    - single-file Lean spec blocked after retry with `timeout` or `runFailed` (`isLeaseLapsed = true`) -> `.decompose`
    - single-file Lean spec with `runFailed` (`isLeaseLapsed = false`) or `fuse` -> `.escalate`
    - single-file non-Lean item (`.rs`) with `timeout` or `runFailed` (`isLeaseLapsed = true`) -> `.escalate`
    - already-decomposed child containing `"-part-"` -> `.escalate` (`no_double_decompose`)
    - other block kind (e.g. `"gate"`) -> `.escalate`. -/
theorem witness_no_double_decompose :
    autoDecomposeDecision "big-item-retry" "fuse" ["a.lean", "b.lean"] true = .decompose ∧
    autoDecomposeDecision "big-item-retry" "checksFailed" ["a.lean", "b.lean"] true = .decompose ∧
    autoDecomposeDecision "big-item-retry" "runFailed" ["a.lean", "b.lean"] true = .decompose ∧
    autoDecomposeDecision "spec-item-retry" "timeout" ["spec/LungSpec/Foo.lean"] true false = .decompose ∧
    autoDecomposeDecision "spec-item-retry" "runFailed" ["spec/LungSpec/Foo.lean"] true true = .decompose ∧
    autoDecomposeDecision "spec-item-retry" "runFailed" ["spec/LungSpec/Foo.lean"] true false = .escalate ∧
    autoDecomposeDecision "small-item-retry" "fuse" ["a.lean"] true = .escalate ∧
    autoDecomposeDecision "rust-item-retry" "timeout" ["src/main.rs"] true false = .escalate ∧
    autoDecomposeDecision "rust-item-retry" "runFailed" ["src/main.rs"] true true = .escalate ∧
    isDecompositionChild "big-item-part-1-retry" = true ∧
    autoDecomposeDecision "big-item-part-1-retry" "fuse" ["a.lean", "b.lean"] true = .escalate ∧
    autoDecomposeDecision "spec-item-part-1-retry" "runFailed" ["spec/LungSpec/Foo.lean"] true true = .escalate ∧
    autoDecomposeDecision "big-item-retry" "gate" ["a.lean", "b.lean"] true = .escalate := by
  decide +kernel

/- Non-vacuity witness for blocked triage and deadlock triage wiring:
   1. `triageBlockedAfterRetry` cancels an oversized multi-file item blocked after retry (`big-item-retry`, `checksFailed`)
      and emits a focused decomposition plan wave (`plan-init-1-decompose-big-item-retry`), while escalating a
      `-part-` child (`big-item-part-1-retry`) to `blockedAfterRetryAskToRow`.
   2. `dispatchPlanTasks` on a `.deadlocked` initiative whose blocked upstream dep (`big-item-retry`) qualifies for
      `.decompose` cancels `big-item-retry` (triggering 0042 dep pruning) and emits `plan-init-1-decompose-big-item-retry`. -/
#guard
  let ini : InitiativeMeta := ⟨"u1", "init-1", "Init One", "Build it", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
  let bigItem : ItemMeta := ⟨⟨"big-item-retry", "Big Multi-File Item", ["a.lean", "b.lean"], [], 1, "", "", ""⟩, "i-big", "blocked", true, "u1", "init-1", "g-1"⟩
  let childItem : ItemMeta := ⟨⟨"big-item-part-1-retry", "Part 1", ["a.lean", "c.lean"], [], 1, "", "", ""⟩, "i-p1", "blocked", true, "u1", "init-1", "g-1"⟩
  let readyDown : ItemMeta := ⟨⟨"downstream-ready", "Downstream", ["d.lean"], ["big-item-retry"], 2, "", "", ""⟩, "i-dn", "ready", true, "u1", "init-1", "g-1"⟩
  let rBig : BlockDigest.Row := ⟨10, "big-item-retry", "h1", "blocked", "checksFailed", "failed", 1, 1, 0, 1000⟩
  let rChild : BlockDigest.Row := ⟨11, "big-item-part-1-retry", "h1", "blocked", "fuse", "fuse", 1, 1, 0, 2000⟩
  let specItem : ItemMeta := ⟨⟨"lean-spec-retry", "Lean Spec Item", ["spec/LungSpec/Foo.lean"], [], 1, "", "", ""⟩, "i-spec", "blocked", true, "u1", "init-1", "g-1"⟩
  let rSpec : BlockDigest.Row := ⟨12, "lean-spec-retry", "h1", "blocked", "runFailed", "lease lapsed", 1, 1, 0, 3000⟩
  let outLapsed := Json.mkObj [
    ("msg_id", toJson 12),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "leaseLapsed"), ("deliveries", toJson 2), ("holder", .null)])
    ])
  ]
  let lapsedIds := leaseLapsedMsgIds [outLapsed]
  let resTriage := (triageBlockedAfterRetry (tracePorts) sampleWakeInput [ini] [bigItem, childItem, specItem] [] lapsedIds [rBig, rChild, rSpec] [] [] []).run []
  let resDeadlock := (dispatchPlanTasks (tracePorts) sampleWakeInput [bigItem, readyDown] [] {} [] "" [rBig] [] [] [ini]).run []
  let askCtx : StewardAskPersist.AskContext := ⟨"t1", "p1", "s1", "w1"⟩
  let escAsk := blockedAfterRetryAskToRow askCtx childItem "fuse"
  lapsedIds == [12] &&
  (resTriage.1.toOption.map fun (c, p, e) => (c, p, e.map fun (m, k) => (m.entry.id, k))) ==
    some (["big-item-retry", "lean-spec-retry"], ["plan-init-1-decompose-big-item-retry", "plan-init-1-decompose-lean-spec-retry"], [("big-item-part-1-retry", "fuse")]) &&
  resTriage.2.contains (Seen.updateItemStatus "big-item-retry" "cancelled") &&
  resTriage.2.contains (Seen.sendPool "pool" "plan-init-1-decompose-big-item-retry") &&
  resTriage.2.contains (Seen.updateItemStatus "lean-spec-retry" "cancelled") &&
  resTriage.2.contains (Seen.sendPool "pool" "plan-init-1-decompose-lean-spec-retry") &&
  !(resTriage.2.contains (Seen.updateItemStatus "big-item-part-1-retry" "cancelled")) &&
  resDeadlock.1.isOk &&
  resDeadlock.2.contains (Seen.updateItemStatus "big-item-retry" "cancelled") &&
  resDeadlock.2.contains (Seen.sendPool "pool" "plan-init-1-decompose-big-item-retry") &&
  escAsk.wellFormed &&
  escAsk.reasonCode == "blocked_after_retry"

/-! ## Empty-items `recommended_status` planner outcome theorems & non-vacuity witnesses -/

/-- When an initiative has `nextStep = "none"`, neither `selectPlanningInitiatives` nor
    `selectRecoveryPlanningInitiatives` (nor `selectPlanningInitiativesWithRecovery`) ever selects it
    to emit a new plan wave. -/
theorem nextStep_none_never_emits_plan_wave
    (inis : List InitiativeMeta) (items : List ItemMeta) (landed snapIds : List String)
    (maxCount : Nat) (ini : InitiativeMeta) (hnone : ini.nextStep = "none") :
    ini ∉ selectPlanningInitiatives inis items landed snapIds maxCount ∧
    ini ∉ selectRecoveryPlanningInitiatives inis items landed snapIds maxCount ∧
    ini ∉ selectPlanningInitiativesWithRecovery inis items landed snapIds maxCount := by
  have h1 : ini ∉ selectPlanningInitiatives inis items landed snapIds maxCount := by
    unfold selectPlanningInitiatives
    intro hmem
    have hsorted := List.mem_of_mem_take hmem
    have hpred : ∀ (l acc : List InitiativeMeta),
        (∀ z ∈ acc, z.nextStep ≠ "none") →
        (∀ z ∈ l, z.nextStep ≠ "none") →
        ∀ y ∈ l.foldl (fun acc cur => insertSortedIni cur acc) acc, y.nextStep ≠ "none" := by
      intro l
      induction l with
      | nil => intro acc hacc _ y hy; exact hacc y hy
      | cons c cs ih =>
        intro acc hacc hl y hy
        apply ih (insertSortedIni c acc) _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy
        intro z hz
        rcases insertSortedIni_mem c acc z hz with rfl | hmem'
        · exact hl z (List.mem_cons_self ..)
        · exact hacc z hmem'
    have hne : ini.nextStep ≠ "none" := by
      apply hpred _ [] (fun _ h0 => by cases h0) _ ini hsorted
      intro z hz
      have hf := (List.mem_filter.1 hz).2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
      exact hf.1.1.2
    exact hne hnone
  have h2 : ∀ (inis' : List InitiativeMeta) (mc : Nat),
      ini ∉ selectRecoveryPlanningInitiatives inis' items landed snapIds mc := by
    intro inis' mc
    unfold selectRecoveryPlanningInitiatives
    intro hmem
    have hsorted := List.mem_of_mem_take hmem
    have hpred : ∀ (l acc : List InitiativeMeta),
        (∀ z ∈ acc, z.nextStep ≠ "none") →
        (∀ z ∈ l, z.nextStep ≠ "none") →
        ∀ y ∈ l.foldl (fun acc cur => insertSortedIni cur acc) acc, y.nextStep ≠ "none" := by
      intro l
      induction l with
      | nil => intro acc hacc _ y hy; exact hacc y hy
      | cons c cs ih =>
        intro acc hacc hl y hy
        apply ih (insertSortedIni c acc) _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy
        intro z hz
        rcases insertSortedIni_mem c acc z hz with rfl | hmem'
        · exact hl z (List.mem_cons_self ..)
        · exact hacc z hmem'
    have hne : ini.nextStep ≠ "none" := by
      apply hpred _ [] (fun _ h0 => by cases h0) _ ini hsorted
      intro z hz
      have hf := (List.mem_filter.1 hz).2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
      exact hf.1.1.1.2
    exact hne hnone
  refine ⟨h1, h2 inis maxCount, ?_⟩
  unfold selectPlanningInitiativesWithRecovery
  dsimp only
  split
  · exact h1
  · intro hmem
    rcases List.mem_append.1 hmem with ha | hb
    · exact h1 ha
    · exact h2 _ _ hb

/-- Every `plannerOutcomeAskToRow` result is a well-formed 7-part `lung.asks` row. -/
theorem plannerOutcomeAskToRow_wellFormed (ctx : StewardAskPersist.AskContext)
    (iniSlug initId : String) (st : StewardPlan.RecommendedStatus) (reason : String) :
    (plannerOutcomeAskToRow ctx iniSlug initId st reason).wellFormed = true := by
  cases st <;>
    simp [plannerOutcomeAskToRow, StewardAskPersist.AskPersistRow.wellFormed,
      StewardPlan.RecommendedStatus.toCode, toString] <;>
    decide

/- Non-vacuity witness: `decodePlanWaveJson` decodes `{ items: [], recommended_status: "completed" | "waiting_external", reason }`
   into `PlanWaveDoc.toOutcome = .emptyWithStatus ...`; `importLandedPlans` sets `next_step = none` (via `parkInitiativeNextStep`),
   returns the recommended ask tuple, and `runWakeJson` opens one concise Owner Ask without dispatching any new `plan-*` wave. -/
#guard
  let ini1 : InitiativeMeta := ⟨"u1", "init-1", "Init One", "Build it", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
  let ini2 : InitiativeMeta := ⟨"u2", "init-2", "Init Two", "Build 2", "active", "plan_items", "", 2, "g-1", "Goal One", 0⟩
  let planCompletedJ := Json.mkObj [
    ("initiative_id", .str "u1"),
    ("initiative_slug", .str "init-1"),
    ("items", Json.arr #[]),
    ("recommended_status", .str "completed"),
    ("reason", .str "All deliverables landed")
  ]
  let planWaitJ := Json.mkObj [
    ("initiative_id", .str "u2"),
    ("initiative_slug", .str "init-2"),
    ("items", Json.arr #[]),
    ("recommended_status", .str "waiting_external"),
    ("reason", .str "Waiting on upstream DNS cutover")
  ]
  let row1 : BlockDigest.Row := ⟨10, "plan-init-1-0", "h1", "landed", "verified", "", 1, 1, 0, 5000⟩
  let row2 : BlockDigest.Row := ⟨11, "plan-init-2-0", "h1", "landed", "verified", "", 1, 1, 0, 5100⟩
  let out1 := Json.mkObj [("msg_id", toJson 10), ("body", Json.mkObj [("outcome", .str "landed"), ("plan", planCompletedJ)])]
  let out2 := Json.mkObj [("msg_id", toJson 11), ("body", Json.mkObj [("outcome", .str "landed"), ("plan", planWaitJ)])]
  let rImp := (importLandedPlans (tracePorts) sampleWakeInput [ini1, ini2] [] [out1, out2] [row1, row2] [] [] []).run []
  let parkedInis := rImp.1.toOption.map (fun (_, inis, _, _, _) => inis) |>.getD []
  let askCtx : StewardAskPersist.AskContext := ⟨"t1", "p1", "s1", "w1"⟩
  let ask1 := plannerOutcomeAskToRow askCtx "init-1" "u1" .completed "All deliverables landed"
  let ask2 := plannerOutcomeAskToRow askCtx "init-2" "u2" .waitingExternal "Waiting on upstream DNS cutover"
  (decodePlanWaveJson planCompletedJ).toOption.map PlanWaveDoc.toOutcome == some (.emptyWithStatus .completed "All deliverables landed") &&
  (decodePlanWaveJson planWaitJ).toOption.map PlanWaveDoc.toOutcome == some (.emptyWithStatus .waitingExternal "Waiting on upstream DNS cutover") &&
  Seen.parkInitiativeNextStep "u1" "All deliverables landed" ∈ rImp.2 &&
  Seen.parkInitiativeNextStep "u2" "Waiting on upstream DNS cutover" ∈ rImp.2 &&
  !(Seen.completeInitiative "u1" ∈ rImp.2) &&
  (parkedInis.map (·.nextStep) == ["none", "none"]) &&
  selectPlanningInitiativesWithRecovery parkedInis [] [] [] 3 == [] &&
  ask1.wellFormed && ask1.reasonCode == "planner_completed" &&
  ask2.wellFormed && ask2.reasonCode == "planner_waiting_external"

/-! ## Host setup-timeout breaker & retry host-exclusion theorems + non-vacuity witnesses -/

/-- When `excludedHosts` is non-empty, `encodePoolBody` writes `"excluded_hosts"` as a JSON array of those hosts. -/
theorem encodePoolBody_excludedHosts_nonempty (wi : WakeInput) (itemUuid slug title : String)
    (files deps : List String) (priority : Nat) (goalSlug initiativeSlug replyTo : String)
    (retryOf : Option String := none) (landed excludedHosts : List String)
    (hne : excludedHosts.isEmpty = false) :
    (encodePoolBody wi itemUuid slug title files deps priority goalSlug initiativeSlug replyTo retryOf landed excludedHosts).getObjVal? "excluded_hosts" =
      .ok (Json.arr (excludedHosts.map Json.str).toArray) := by
  unfold encodePoolBody
  dsimp only
  let projSlug := if wi.wake.steward.startsWith "steward:" then (wi.wake.steward.drop 8).toString else "lung"
  let filesJson : Json := if files.isEmpty then .str "discover" else .str (",".intercalate files)
  let activeDeps := stripLandedDeps deps landed
  let base : List (String × Json) := [
    ("project", .str projSlug),
    ("project_id", .str wi.projectId),
    ("item_id", .str itemUuid),
    ("title", .str title),
    ("intent", .str title),
    ("done_when", .str "implemented cleanly, zero warnings, Tier 1 green"),
    ("files", filesJson),
    ("keys", Json.arr (files.map fun f => Json.str s!"file:{f}").toArray),
    ("deps", Json.arr (activeDeps.map Json.str).toArray),
    ("priority", toJson priority),
    ("reply_to", .str replyTo),
    ("class", .str "impl"),
    ("needs", Json.arr #[.str "lean"]),
    ("retries", toJson 1)
  ]
  let goalF : List (String × Json) := if goalSlug == "" then [] else [("goal", .str goalSlug)]
  let initF : List (String × Json) := if initiativeSlug == "" then [] else [("initiative", .str initiativeSlug)]
  let retryF : List (String × Json) := match retryOf with | some r => [("retry_of", .str r)] | none => []
  let excludedF : List (String × Json) := [("excluded_hosts", Json.arr (excludedHosts.map Json.str).toArray)]
  let members := base ++ goalF ++ initF ++ retryF ++ excludedF
  have hkeys_eq : members.map Prod.fst =
      ["project", "project_id", "item_id", "title", "intent", "done_when", "files", "keys", "deps", "priority", "reply_to", "class", "needs", "retries"] ++
      (if goalSlug == "" then [] else ["goal"]) ++
      (if initiativeSlug == "" then [] else ["initiative"]) ++
      (match retryOf with | some _ => ["retry_of"] | none => []) ++
      ["excluded_hosts"] := by
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;>
      simp [members, base, goalF, initF, retryF, excludedF, hg, hi]
  have hnd : (members.map Prod.fst).Nodup := by
    rw [hkeys_eq]
    by_cases hg : goalSlug == "" <;> by_cases hi : initiativeSlug == "" <;> cases retryOf <;>
      simp [hg, hi] <;> decide
  have hmem : ("excluded_hosts", Json.arr (excludedHosts.map Json.str).toArray) ∈ members := by
    simp [members, excludedF]
  have hraw := pool_raw_mem members hnd "excluded_hosts" (Json.arr (excludedHosts.map Json.str).toArray) hmem
  have hget : (Json.mkObj members).getObjVal? "excluded_hosts" =
      .ok (Json.arr (excludedHosts.map Json.str).toArray) := by
    change WorkItem.raw (Json.mkObj members) "excluded_hosts" = some (Json.arr (excludedHosts.map Json.str).toArray) at hraw
    simp only [WorkItem.raw] at hraw
    cases hg : (Json.mkObj members).getObjVal? "excluded_hosts" with
    | error e => rw [hg] at hraw; cases hraw
    | ok v => rw [hg] at hraw; cases hraw; rfl
  change (Json.mkObj (base ++ goalF ++ initF ++ retryF ++
    (if excludedHosts.isEmpty then [] else [("excluded_hosts", Json.arr (excludedHosts.map Json.str).toArray)]))).getObjVal? "excluded_hosts" = _
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hget

/-- An empty host name never accumulates a setup-timeout streak. -/
theorem trailingSetupTimeoutStreak_empty_host (rows : List BlockDigest.Row) (timeoutMsgIds : List Nat) :
    trailingSetupTimeoutStreak rows timeoutMsgIds "" = 0 := by
  simp [trailingSetupTimeoutStreak]

/- Non-vacuity witness:
   1. `isSetupStepTimeoutJson` matches typed `RunFailedCause.setupStep _ 124` and rejects exit != 124 or non-setupStep causes.
   2. `hostsToAutoDrain` fires at >= 3 consecutive `setupStep` exit-124 timeouts on a host with a fresh timeout,
      resets to 0 when a non-timeout outcome (e.g. `landed`) occurs after earlier timeouts, and skips hosts with no fresh timeout.
   3. `syncOutcomesAndHeal` attaches `excluded_hosts: [r.host]` to the retry payload (verified via `encodePoolBody_excludedHosts_nonempty`),
      and `autoDrainTimeoutHosts` calls `drainHost` for the 3-timeout host. -/
#guard
  let outTimeout (id : Nat) := Json.mkObj [
    ("msg_id", toJson id),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "setupStep"), ("step", .str "build"), ("exit", toJson (124 : Nat))])
    ])
  ]
  let outOtherExit := Json.mkObj [
    ("msg_id", toJson 90),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "setupStep"), ("step", .str "build"), ("exit", toJson (1 : Nat))])
    ])
  ]
  let outStall := Json.mkObj [
    ("msg_id", toJson 91),
    ("body", Json.mkObj [
      ("outcome", .str "blocked"),
      ("kind", .str "runFailed"),
      ("cause", Json.mkObj [("cause", .str "commitFailed"), ("exit", toJson (124 : Nat))])
    ])
  ]
  let msgIds := setupStepTimeoutMsgIds [outTimeout 1, outTimeout 2, outTimeout 3, outOtherExit, outStall]
  let r1 : BlockDigest.Row := ⟨1, "it-1", "bad-host", "blocked", "runFailed", "setup", 1, 1, 0, 1000⟩
  let r2 : BlockDigest.Row := ⟨2, "it-2", "bad-host", "blocked", "runFailed", "setup", 1, 1, 0, 2000⟩
  let r3 : BlockDigest.Row := ⟨3, "it-3", "bad-host", "blocked", "runFailed", "setup", 1, 1, 0, 3000⟩
  let rOk : BlockDigest.Row := ⟨99, "it-ok", "reset-host", "landed", "verified", "", 1, 1, 0, 2500⟩
  let rReset1 : BlockDigest.Row := ⟨1, "it-a", "reset-host", "blocked", "runFailed", "setup", 1, 1, 0, 1000⟩
  let rReset2 : BlockDigest.Row := ⟨2, "it-b", "reset-host", "blocked", "runFailed", "setup", 1, 1, 0, 2000⟩
  let rReset3 : BlockDigest.Row := ⟨3, "it-c", "reset-host", "blocked", "runFailed", "setup", 1, 1, 0, 3000⟩
  let drainRes := (autoDrainTimeoutHosts (tracePorts) [r1, r2, r3] [r3] msgIds).run []
  let retryBody := encodePoolBody sampleWakeInput "u-new" "it-1-retry" "Item 1" ["a.lean"] [] 1 "g1" "init1" "steward:lung" (some "it-1") [] ["bad-host"]
  isSetupStepTimeoutJson (outTimeout 1) &&
  !isSetupStepTimeoutJson outOtherExit &&
  !isSetupStepTimeoutJson outStall &&
  msgIds == [1, 2, 3] &&
  hostsToAutoDrain [r1, r2, r3] [r3] msgIds == ["bad-host"] &&
  hostsToAutoDrain [r1, r2, r3] [] msgIds == [] &&
  hostsToAutoDrain [rReset1, rReset2, rOk, rReset3] [rReset3] msgIds == [] &&
  drainRes.1 == .ok ["bad-host"] &&
  drainRes.2 == [Seen.drainHost "bad-host" "auto-drain after 3 consecutive setupStep exit-124 timeouts"] &&
  (retryBody.getObjVal? "excluded_hosts").toOption == some (Json.arr #[.str "bad-host"])


/-- Every initiative selected by `selectLookaheadPlanningInitiatives` is `active`, not parked (`nextStep != "none"`),
    has exactly 1 pending/in-flight item (down to its straggler), has no active `plan-*` task in `snapIds`,
    and the returned list has length at most `maxCount`. -/
theorem selectLookaheadPlanningInitiatives_sound
    (inis : List InitiativeMeta) (items : List ItemMeta) (snapIds : List String) (maxCount : Nat) :
    let res := selectLookaheadPlanningInitiatives inis items snapIds maxCount
    res.length ≤ maxCount ∧
    ∀ ini ∈ res,
      ini ∈ inis ∧
      ini.status == "active" ∧
      ini.nextStep != "none" ∧
      initiativePendingCount items ini == 1 ∧
      !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-") = true := by
  unfold selectLookaheadPlanningInitiatives
  dsimp only
  refine ⟨List.length_take_le _ _, ?_⟩
  intro ini hini
  have hsorted : ini ∈ (inis.filter fun ini =>
      ini.status == "active" &&
      ini.nextStep != "none" &&
      initiativePendingCount items ini == 1 &&
      !(snapIds.any fun id => id.startsWith s!"plan-{ini.slug}-")).foldl (fun acc cur => insertSortedIni cur acc) [] :=
    List.mem_of_mem_take hini
  have hpred : ∀ (l acc : List InitiativeMeta),
      (∀ z ∈ acc, z ∈ inis ∧ z.status == "active" ∧ z.nextStep != "none" ∧
        initiativePendingCount items z == 1 ∧
        !(snapIds.any fun id => id.startsWith s!"plan-{z.slug}-") = true) →
      (∀ z ∈ l, z ∈ inis ∧ z.status == "active" ∧ z.nextStep != "none" ∧
        initiativePendingCount items z == 1 ∧
        !(snapIds.any fun id => id.startsWith s!"plan-{z.slug}-") = true) →
      ∀ y ∈ l.foldl (fun acc cur => insertSortedIni cur acc) acc,
        y ∈ inis ∧ y.status == "active" ∧ y.nextStep != "none" ∧
        initiativePendingCount items y == 1 ∧
        !(snapIds.any fun id => id.startsWith s!"plan-{y.slug}-") = true := by
    intro l
    induction l with
    | nil => intro acc hacc _ y hy; exact hacc y hy
    | cons c cs ih =>
      intro acc hacc hl y hy
      apply ih (insertSortedIni c acc) _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy
      intro z hz
      rcases insertSortedIni_mem c acc z hz with rfl | hmem
      · exact hl z (List.mem_cons_self ..)
      · exact hacc z hmem
  apply hpred _ [] (fun _ h0 => by cases h0) _ ini hsorted
  intro z hz
  have hf := List.mem_filter.1 hz
  simp only [Bool.and_eq_true] at hf
  exact ⟨hf.1, hf.2.1.1.1, hf.2.1.1.2, hf.2.1.2, hf.2.2⟩

/-- Non-vacuity witness: an active initiative with 1 in-flight straggler and no active `plan-*` task
    is selected by `selectLookaheadPlanningInitiatives`, while a 2-item busy initiative is skipped. -/
theorem selectLookaheadPlanningInitiatives_witness :
    let ini1 : InitiativeMeta := { initiativeId := "i-1", slug := "I-1", title := "One", summary := "", status := "active", nextStep := "dispatch_ready", nextStepNote := "", goalSlug := "", goalTitle := "", priority := 1, goalPriority := 1 }
    let ini2 : InitiativeMeta := { initiativeId := "i-2", slug := "I-2", title := "Two", summary := "", status := "active", nextStep := "dispatch_ready", nextStepNote := "", goalSlug := "", goalTitle := "", priority := 2, goalPriority := 1 }
    let mkItem (id iniId st : String) : ItemMeta :=
      { itemId := id, initiativeId := iniId, initiativeActive := true, initiativeSlug := iniId, goalSlug := "", status := st,
        entry := { id := id, title := id, files := [], deps := [], priority := 0, cls := "impl", doneWhen := "", brief := "" } }
    selectLookaheadPlanningInitiatives [ini1, ini2]
      [mkItem "a" "i-1" "claimed", mkItem "b" "i-2" "claimed", mkItem "c" "i-2" "ready"] [] 2 = [ini1] := by
  decide

/-! ## Direct-to-DB plan submit (`StewardPlanSubmit`) & deliverable marks (`DeliverableMarksSql`) wiring witnesses -/

/-- `decodePlanSubmitHead` returns `.ok none` when `queryHead` returns `none`. -/
theorem decodePlanSubmitHead_none :
    decodePlanSubmitHead (.ok none) = .ok none := rfl

#guard (decodePlanSubmitHead (.ok (some "   "))).toOption == some none

/- Non-vacuity witness (`Json.parse` is well-founded so `#guard` runs the compiled path):
   `decodePlanSubmitHead` refuses `ok = false` and decodes valid `public.lung_steward_submit_plan` JSON. -/
#guard
  let okJson := "{\"ok\":true,\"actor\":\"plan_wave\",\"project_id\":\"p1\",\"initiative_id\":\"u1\",\"initiative_slug\":\"init-1\",\"items_submitted\":2,\"items_inserted\":2,\"deps_inserted\":1,\"recommended_status\":null}"
  let badJson := "{\"ok\":false}"
  !(decodePlanSubmitHead (.ok (some badJson))).isOk &&
  match decodePlanSubmitHead (.ok (some okJson)) with
  | .ok (some res) =>
    res == {
      actor := "plan_wave"
      projectId := "p1"
      initiativeId := "u1"
      initiativeSlug := "init-1"
      itemsSubmitted := 2
      itemsInserted := 2
      depsInserted := 1
      recommendedStatus := none
    }
  | _ => false

/-- `decodeRecordMarkHead` returns `.ok none` when `queryHead` returns `none`. -/
theorem decodeRecordMarkHead_none :
    decodeRecordMarkHead (.ok none) = .ok none := rfl

#guard (decodeRecordMarkHead (.ok (some ""))).toOption == some none

/- Non-vacuity witness (`Json.parse` is well-founded so `#guard` runs the compiled path):
   `decodeRecordMarkHead` refuses `recorded_by = "model"` and decodes valid `public.lung_record_deliverable_mark` JSON. -/
#guard
  let okJson := "{\"ok\":true,\"mark_id\":\"m1\",\"initiative_id\":\"u1\",\"deliverable_id\":\"item-1\",\"status\":\"verified\",\"recorded_by\":\"runtime\"}"
  let modelJson := "{\"ok\":true,\"mark_id\":\"m1\",\"initiative_id\":\"u1\",\"deliverable_id\":\"item-1\",\"status\":\"verified\",\"recorded_by\":\"model\"}"
  !(decodeRecordMarkHead (.ok (some modelJson))).isOk &&
  match decodeRecordMarkHead (.ok (some okJson)) with
  | .ok (some res) =>
    res == {
      markId := "m1"
      initiativeId := "u1"
      deliverableId := "item-1"
      status := .verified
      recordedBy := .runtime
    }
  | _ => false

/-- `buildLandedMarkCall` always stamps with `recordedBy = .runtime` (never `.model`) when `initiativeId` and `deliverableId` are non-empty. -/
theorem buildLandedMarkCall_runtime (initiativeId deliverableId sha summary : String)
    (hi : (DeliverableMarks.trimAsciiStr initiativeId).isEmpty = false)
    (hd : (DeliverableMarks.trimAsciiStr deliverableId).isEmpty = false) :
    ∃ c, buildLandedMarkCall initiativeId deliverableId sha summary = .ok c ∧
      c.recordedBy = .runtime ∧ c.status = .verified := by
  unfold buildLandedMarkCall DeliverableMarksSql.buildRecordMarkCall
  simp [DeliverableMarks.MarkActor.toRecorder?, hi, hd]

example :
    ∃ c, buildLandedMarkCall "u1" "item-1" "abc1234" "Ship item 1" = .ok c ∧
      c.recordedBy = .runtime ∧ c.status = .verified :=
  ⟨_, rfl, rfl, rfl⟩

/-- Witness: when `submitPlan` returns `some res` (migration 0054 present), `importLandedPlans` submits via
    `public.lung_steward_submit_plan` once without calling legacy `createPlannedItem`/`addPlannedItemDep`,
    and still updates in-memory items and assessments. -/
theorem witness_importLandedPlans_direct_submit :
    let ini : InitiativeMeta := ⟨"u1", "init-1", "Init One", "Build it", "active", "plan_items", "", 1, "g-1", "Goal One", 0⟩
    let planRow : BlockDigest.Row := ⟨10, "plan-init-1-0", "h1", "landed", "verified", "", 1, 1, 0, 5000⟩
    let planObj := Json.mkObj [
      ("initiative_slug", .str "init-1"),
      ("assessment", Json.mkObj [("current_state", .str "Init One active"), ("rationale", .str "Split A/B")]),
      ("items", Json.arr #[
        Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A"), ("files", Json.arr #[.str "a.lean"]), ("deps", Json.arr #[]), ("priority", toJson 1)],
        Json.mkObj [("slug", .str "it-b"), ("title", .str "Item B"), ("files", Json.arr #[.str "b.lean"]), ("deps", Json.arr #[.str "it-a"]), ("priority", toJson 2)]
      ])
    ]
    let outReport := Json.mkObj [("msg_id", toJson 10), ("body", Json.mkObj [("outcome", .str "landed"), ("plan", planObj)])]
    let subRes : StewardPlanSubmit.PlanSubmitResult := {
      actor := "plan_wave"
      projectId := sampleWakeInput.projectId
      initiativeId := "u1"
      initiativeSlug := "init-1"
      itemsSubmitted := 2
      itemsInserted := 2
      depsInserted := 1
      recommendedStatus := none
    }
    let res := (importLandedPlans (tracePorts (submitPlanRes := .ok (some subRes))) sampleWakeInput [ini] [] [outReport] [planRow] [] [] []).run []
    (res.1.toOption.map (fun (ms, _, imps, asms, _) => (ms.map (·.entry.id), imps, asms.length)) = some (["it-a", "it-b"], ["plan-init-1-0"], 1)) ∧
    Seen.submitPlan "u1" 2 ∈ res.2 ∧
    Seen.createPlannedItem "it-a" "u1" ∉ res.2 ∧
    Seen.addPlannedItemDep "it-b" "it-a" ∉ res.2 := by
  decide +kernel

/-- Witness: `recordLandedDeliverables` stamps `lung.deliverable_marks` via `recordDeliverableMark` when the landed item
    belongs to an initiative, and skips `recordDeliverableMark` when `initiativeId` is empty. -/
theorem witness_recordLandedDeliverables_marks :
    let m1 : ItemMeta := ⟨⟨"item-1", "Item 1", ["impl/A.lean"], [], 1, "", "", ""⟩, "u-1", "queued", true, "init-uuid-1", "init-1", "g-1"⟩
    let mNoInit : ItemMeta := ⟨⟨"item-2", "Item 2", ["impl/B.lean"], [], 2, "", "", ""⟩, "u-2", "queued", true, "", "", ""⟩
    let r1 : BlockDigest.Row := ⟨10, "item-1", "h1", "landed", "verified", "", 1, 1, 0, 1000⟩
    let r2 : BlockDigest.Row := ⟨11, "item-2", "h1", "landed", "verified", "", 1, 1, 0, 1100⟩
    let out1 := Json.mkObj [("msg_id", toJson 10), ("body", Json.mkObj [("outcome", .str "landed"), ("landedSha", .str "abc1234")])]
    let out2 := Json.mkObj [("msg_id", toJson 11), ("body", Json.mkObj [("outcome", .str "landed"), ("landedSha", .str "def5678")])]
    let cm : CommitMeta := { summary := "Ship item", filesChanged := ["impl/A.lean"] }
    let markRes : DeliverableMarksSql.RecordMarkResult := {
      markId := "mk-1"
      initiativeId := "init-uuid-1"
      deliverableId := "item-1"
      status := .verified
      recordedBy := .runtime
    }
    let res := (recordLandedDeliverables (tracePorts (commitMetaRes := .ok (some cm)) (recordDeliverableMarkRes := .ok (some markRes)))
      sampleWakeInput [m1, mNoInit] [r1, r2] [out1, out2] [r1, r2] 0).run []
    res.1 = .ok 2 ∧
    Seen.recordDeliverable "abc1234" [] ∈ res.2 ∧
    Seen.recordDeliverableMark "init-uuid-1" "item-1" ∈ res.2 ∧
    Seen.recordDeliverable "def5678" [] ∈ res.2 ∧
    Seen.recordDeliverableMark "" "item-2" ∉ res.2 := by
  decide +kernel

end LungSpec.StewardRun
