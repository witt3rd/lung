import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.StewardWakes
import LungSpec.StewardShadow
import LungSpec.BlockedDigestWake
import LungSpec.BlockedDigestSteward
import LungSpec.StewardRun.Sql
import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.BlockedDigest: Duty 12 (`blocked_digest_wake` & `blocked-digest` CLI) execution and non-vacuity witnesses

Pure CLI argument parsing, JSON formatters, effectful handlers, theorems, and non-vacuity witnesses
extracted from `LungSpec.StewardRun` (I-27):
- Minimal port capability slice: `BlockedDigestPorts` (avoids import cycles with `LungSpec.StewardRun`)
- CLI types & parser: `BlockedDigestArgs`, `parseBlockedDigestArgs`, `BlockedDigestOutcome`
- CLI formatters & runner: `blockedDigestQuietJson`, `blockedDigestWokenJson`, `runBlockedDigestCmdM`
- Wake handler & helpers: `blockedDigestErrorMsg`, `performDigestEffects`, `runBlockedDigestWake`
- Trace harness, theorems, & non-vacuity witnesses: `BlockedDigestSeen`, `traceBlockedDigestPorts`,
  `runBlockedDigestCmdM_quiet`, `runBlockedDigestCmdM_woken`, `runBlockedDigestCmdM_err`,
  `runBlockedDigestWake_idempotent`, and `#guard` witness covering fresh wake handling (report,
  owner notification, cursor save, no pool send), replay deduplication, empty-recipient refusal,
  CLI parsing, and `runBlockedDigestCmdM` formatting.

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Note: awaits line-1 `module` opt-in once its upstream dependencies (`StewardWakes`, `StewardShadow`,
`BlockedDigestWake`, `BlockedDigestSteward`, `StewardRun.Sql`) become `module`s.
Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun.BlockedDigest

open LeanJson.Compat
open LungSpec.StewardWakes
open LungSpec.StewardShadow
open LungSpec.StewardRun (uuidFromTag)
open LungSpec.StewardRun.PlanWave (strOr natOr)

private def boolOr (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with | .ok (.bool b) => b | _ => d

private def isoNow (secs : Nat) : String :=
  let s := secs % 60
  let m := (secs / 60) % 60
  let h := (secs / 3600) % 24
  let pad (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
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

/-- Parse CLI arguments for `lung-steward blocked-digest`. -/
def parseBlockedDigestArgs (args : List String) : Except String BlockedDigestArgs :=
  parseBlockedDigestLoop "" "" "" "" "pool" false args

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

/-- Minimal port capabilities required by Duty 12 (`blocked_digest_wake`). -/
structure BlockedDigestPorts (m : Type → Type) where
  querySeenWakes : String → m (Except QueueCli.Err (List String))
  writeProposal  : ShadowProposal → m (Except String Unit)
  writeReport    : StewardReportRow → m (Except String Unit)
  sendInbox      : String → String → String → Nat → m (Except QueueCli.Err (Option Nat))
  saveCursor     : String → String → Nat → Nat → String → m (Except QueueCli.Err Unit)
  nowMs          : m Nat
  out            : String → m Unit
  errLine        : String → m Unit

/-- Context fields extracted from a `blocked_digest_wake` JSON payload for `performDigestEffects`. -/
structure DigestWakeContext where
  steward           : String
  projectId         : String
  tenantId          : String
  stewardIdentityId : String
  stewardInbox      : String
  ownerInbox        : String
  recipient         : String
  poolQueue         : String
  period            : Nat
  deliberateQuiet   : Bool
  idempotencyKey    : String
  deriving DecidableEq, Repr

private def encodeAlertDigestAction : Json :=
  Json.mkObj [("action", .str "alert"), ("kind", .str "blocked_digest")]

private def encodeTimerWakeJson (ctx : DigestWakeContext) (w : WakeMessage) : Json :=
  let base : List (String × Json) := [
    ("steward", .str ctx.steward),
    ("project_id", .str ctx.projectId),
    ("tenant_id", .str ctx.tenantId),
    ("steward_identity_id", .str ctx.stewardIdentityId),
    ("steward_inbox", .str ctx.stewardInbox),
    ("owner_inbox", .str ctx.ownerInbox),
    ("recipient", .str ctx.recipient),
    ("pool_queue", .str ctx.poolQueue),
    ("deliberate_quiet", toJson ctx.deliberateQuiet),
    ("stall_window", toJson (0 : Nat))
  ]
  let kindFields := match w with
    | .timerWake _ p sl => [("kind", .str "timer_wake"), ("period", toJson p), ("slot", toJson sl)]
    | .outcomeWake _ it g k a => [("kind", .str "outcome_wake"), ("item_id", .str it), ("gen", toJson g), ("outcome_kind", .str k), ("at_us", toJson a)]
    | .askAnswered _ aid an => [("kind", .str "ask_answered"), ("ask_id", .str aid), ("answer_id", .str an)]
    | .wakeHint _ q l => [("kind", .str "wake_hint"), ("queue", .str q), ("lane", .str l)]
  Json.mkObj (kindFields ++ base)

/-- Map `BlockedDigestSteward.DecodeError` to a human-readable refusal message. -/
def blockedDigestErrorMsg : BlockedDigestSteward.DecodeError → String
  | .notBlockedDigestWake => "not a blocked_digest_wake"
  | .invalidHeader => "blocked_digest_wake: invalid header"
  | .emptyRecipient => "blocked_digest_wake: recipient must be non-empty"

/-- Execute `BlockedDigestSteward.DigestEffect`s sequentially via `BlockedDigestPorts m` (never submits to `pool`,
    never emits another `blocked_digest_wake`, and never chains `replyTo`). -/
def performDigestEffects {m : Type → Type} [Monad m] (p : BlockedDigestPorts m)
    (ctx : DigestWakeContext) (nowIso : String) (mode : StewardWakes.Mode) :
    List BlockedDigestSteward.DigestEffect → Bool → Bool → m (Except (String × Nat) (Bool × Bool))
  | [], notified, successorPosted => pure (.ok (notified, successorPosted))
  | .recordDigestNotice hdr _ :: rest, notified, successorPosted => do
    match mode with
    | .shadow =>
      let prop : ShadowProposal := {
        proposalId := uuidFromTag s!"proposal:{ctx.projectId}:{hdr.id}:digest"
        projectId := ctx.projectId
        stewardIdentityId := ctx.stewardIdentityId
        wakeId := hdr.id
        wakeKind := .outcomeWake
        actionKind := .alert
        proposedAction := encodeAlertDigestAction
        planFacts := Json.mkObj [("blocked_count", toJson hdr.blockedCount), ("exhausted_count", toJson hdr.exhaustedCount)]
        queueFacts := Json.mkObj [("landed", toJson hdr.landed), ("other", toJson hdr.other), ("skipped", toJson hdr.skipped)]
        proposedAt := nowIso
      }
      match ← p.writeProposal prop with
      | .ok () => performDigestEffects p ctx nowIso mode rest notified successorPosted
      | .error msg => pure (.error (s!"lung-steward: writeProposal: {msg}", QueueCli.exitRefused))
    | .live =>
      let body := Json.mkObj [
        ("kind", .str "blocked_digest_notice"),
        ("wake_id", .str hdr.id),
        ("project_id", .str ctx.projectId),
        ("recipient", .str hdr.recipient),
        ("blocked_count", toJson hdr.blockedCount),
        ("exhausted_count", toJson hdr.exhaustedCount),
        ("landed", toJson hdr.landed),
        ("other", toJson hdr.other),
        ("skipped", toJson hdr.skipped),
        ("summary", .str hdr.reportText)
      ]
      let rep : StewardReportRow := {
        reportId := uuidFromTag s!"report:{ctx.projectId}:{hdr.id}"
        projectId := ctx.projectId
        stewardIdentityId := ctx.stewardIdentityId
        recipient := hdr.recipient
        reportBody := body
        summaryText := if hdr.reportText.isEmpty then "blocked digest: empty" else hdr.reportText
        narrativeMd := ""
        cursorOutcomeAtUs := hdr.toCursor.1
        cursorOutcomeMsgId := hdr.toCursor.2
        reportedAt := nowIso
      }
      match ← p.writeReport rep with
      | .ok () => performDigestEffects p ctx nowIso mode rest notified successorPosted
      | .error msg => pure (.error (s!"lung-steward: writeReport: {msg}", QueueCli.exitRefused))
  | .notifyRecipient recipient reportText _ :: rest, _, successorPosted => do
    let msgJson := Json.mkObj [
      ("kind", .str "blocked_digest_notice"),
      ("to", .str recipient),
      ("project_id", .str ctx.projectId),
      ("summary", .str reportText)
    ]
    match ← p.sendInbox ctx.ownerInbox s!"blocked-digest-notice:{ctx.projectId}:{ctx.idempotencyKey}" msgJson.compress 0 with
    | .ok _ => performDigestEffects p ctx nowIso mode rest true successorPosted
    | .error e => pure (.error (e.message, e.exit))
  | .postDelayedTimer nextW delay :: rest, notified, _ => do
    let wJson := encodeTimerWakeJson ctx nextW
    match ← p.sendInbox ctx.stewardInbox nextW.idempotencyKey wJson.compress delay with
    | .ok _ => performDigestEffects p ctx nowIso mode rest notified true
    | .error e => pure (.error (e.message, e.exit))

/-- Handle an incoming `blocked_digest_wake` JSON message using `BlockedDigestSteward.handleBlockedDigestWake`
    (deduplicated against `seenWakes` by `WakeHeader.id`, non-chaining, and non-looping). -/
def runBlockedDigestWake {m : Type → Type} [Monad m] (p : BlockedDigestPorts m) (j : Json)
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
  let wake := WakeMessage.timerWake hdr.recipient period 0
  let dctx : DigestWakeContext := {
    steward := hdr.recipient
    projectId := projectId
    tenantId := tenantId
    stewardIdentityId := stewardIdentityId
    stewardInbox := stewardInbox
    ownerInbox := ownerInbox
    recipient := hdr.recipient
    poolQueue := poolQueue
    period := period
    deliberateQuiet := deliberateQuiet
    idempotencyKey := wake.idempotencyKey
  }
  let (notified, successorPosted) ← match ← performDigestEffects p dctx nowIso mode effs false false with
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

/-! ## Theorems & non-vacuity witnesses -/

/-- Trace events recorded by `traceBlockedDigestPorts` for Duty 12 theorems and non-vacuity witnesses. -/
inductive BlockedDigestSeen where
  | querySeenWakes
  | writeProposal (kind : ActionKind)
  | writeReport (recipient : String)
  | sendInbox (queue id : String) (delay : Nat)
  | saveCursor
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

/-- Pure `StateM` port implementation for Duty 12 theorems and non-vacuity witnesses. -/
def traceBlockedDigestPorts
    (seenRes : Except QueueCli.Err (List String) := .ok []) :
    BlockedDigestPorts (StateM (List BlockedDigestSeen)) where
  querySeenWakes _ := do modify (· ++ [.querySeenWakes]); pure seenRes
  writeProposal prop := do modify (· ++ [.writeProposal prop.actionKind]); pure (.ok ())
  writeReport r := do modify (· ++ [.writeReport r.recipient]); pure (.ok ())
  sendInbox q id _ delay := do modify (· ++ [.sendInbox q id delay]); pure (.ok (some 1))
  saveCursor _ _ _ _ _ := do modify (· ++ [.saveCursor]); pure (.ok ())
  nowMs := pure 1700000000000
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- `runBlockedDigestCmdM` writes `blockedDigestQuietJson` and exits `0` on `.quiet`. -/
theorem runBlockedDigestCmdM_quiet
    (atUs msgId : Nat) (s : List String) :
    (runBlockedDigestCmdM (m := StateM (List String)) (pure (.quiet atUs msgId))
      (fun line => modify (· ++ [line])) (fun line => modify (· ++ [line]))).run s =
      (0, s ++ [blockedDigestQuietJson atUs msgId]) := by
  simp [runBlockedDigestCmdM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `runBlockedDigestCmdM` writes `blockedDigestWokenJson` and exits `0` on `.woken`. -/
theorem runBlockedDigestCmdM_woken
    (wake : BlockedDigestWake.WakePayload) (atUs msgId : Nat) (sentId : Option Nat) (s : List String) :
    (runBlockedDigestCmdM (m := StateM (List String)) (pure (.woken wake atUs msgId sentId))
      (fun line => modify (· ++ [line])) (fun line => modify (· ++ [line]))).run s =
      (0, s ++ [blockedDigestWokenJson wake atUs msgId sentId]) := by
  simp [runBlockedDigestCmdM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `runBlockedDigestCmdM` logs `msg` to `errLine` and returns `code.toUInt32` on `.err`. -/
theorem runBlockedDigestCmdM_err
    (msg : String) (code : Nat) (s : List String) :
    (runBlockedDigestCmdM (m := StateM (List String)) (pure (.err msg code))
      (fun line => modify (· ++ [line])) (fun line => modify (· ++ [line]))).run s =
      (code.toUInt32, s ++ [msg]) := by
  simp [runBlockedDigestCmdM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- `runBlockedDigestWake` dispatches a valid `blocked_digest_wake` JSON idempotently:
    when `hdr.id ∈ seen`, it records no report, sends no inbox notification, and does not advance the cursor. -/
theorem runBlockedDigestWake_idempotent (j : Json) (hdr : BlockedDigestWake.WakeHeader)
    (hdec : BlockedDigestSteward.decodeBlockedDigestWake j = .ok hdr) :
    (runBlockedDigestWake (traceBlockedDigestPorts (seenRes := .ok [hdr.id])) j hdr).run [] =
      (QueueCli.exitOk,
        [ BlockedDigestSeen.querySeenWakes
        , BlockedDigestSeen.out (Json.mkObj [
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
  simp [runBlockedDigestWake, traceBlockedDigestPorts]
  rw [hhandle]
  simp only [performDigestEffects, StateT.run, Functor.map, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, List.isEmpty_nil, List.length_singleton]
  rfl

/- Non-vacuity witness: `runBlockedDigestWake` handles a fresh `blocked_digest_wake` (writes report,
   notifies owner, saves cursor), deduplicates on replay, refuses an empty-recipient wake,
   `parseBlockedDigestArgs` parses valid flags and refuses missing flags, and `runBlockedDigestCmdM`
   formats `.quiet`, `.woken`, and `.err`. -/
#guard
  let w := BlockedDigestSteward.sampleWake
  let j := BlockedDigestWake.encodeWake w
  let hdr := match BlockedDigestSteward.decodeBlockedDigestWake j with
    | .ok h => h
    | .error _ => ⟨"", "", (0, 0), (0, 0), 0, 0, 0, 0, 0, ""⟩
  let resFresh := (runBlockedDigestWake traceBlockedDigestPorts j hdr).run []
  let resDup := (runBlockedDigestWake (traceBlockedDigestPorts (seenRes := .ok [w.idempotencyKey])) j hdr).run []
  let badJ := BlockedDigestWake.encodeWake { recipient := "", notice := BlockedDigestSteward.sampleNotice }
  let resBad := (runBlockedDigestWake traceBlockedDigestPorts badJ hdr).run []
  let rParseOk := parseBlockedDigestArgs ["--project-id", "p1", "--steward-id", "s1", "--recipient", "steward:p1", "--target-inbox", "inbox_s1", "--requeue"]
  let rParseErr := parseBlockedDigestArgs ["--project-id", "p1"]
  let rBdQuiet := (runBlockedDigestCmdM (m := StateM (List String)) (pure (.quiet 10 2)) (fun l => modify (· ++ [s!"out:{l}"])) (fun l => modify (· ++ [s!"err:{l}"]))).run []
  let rBdWoken := (runBlockedDigestCmdM (m := StateM (List String)) (pure (.woken w 20 3 (some 9))) (fun l => modify (· ++ [s!"out:{l}"])) (fun l => modify (· ++ [s!"err:{l}"]))).run []
  let rBdErr := (runBlockedDigestCmdM (m := StateM (List String)) (pure (.err "boom" 2)) (fun l => modify (· ++ [s!"out:{l}"])) (fun l => modify (· ++ [s!"err:{l}"]))).run []
  resFresh.1 == QueueCli.exitOk &&
  resFresh.2.contains (BlockedDigestSeen.writeReport "steward:proj") &&
  resFresh.2.contains (BlockedDigestSeen.sendInbox "inbox_owner" s!"blocked-digest-notice:{uuidFromTag "project:steward:proj"}:timer:steward:proj:0:0" 0) &&
  resFresh.2.contains BlockedDigestSeen.saveCursor &&
  resDup.1 == QueueCli.exitOk &&
  !resDup.2.contains (BlockedDigestSeen.writeReport "steward:proj") &&
  resBad.1 == QueueCli.exitRefused &&
  rParseOk == .ok { projectId := "p1", stewardIdentityId := "s1", recipient := "steward:p1", targetInbox := "inbox_s1", poolQueue := "pool", requeue := true } &&
  !rParseErr.isOk &&
  rBdQuiet.1 == 0 &&
  rBdWoken.1 == 0 &&
  rBdErr.1 == 2

end LungSpec.StewardRun.BlockedDigest
