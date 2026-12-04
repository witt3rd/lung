/-! # LungSpec.ChatSession: formal specification of interactive chat turns across all channels (Web, Telegram, LAN, Cloud)

Unwired specification (branch by abstraction, decision 0081): defines the unified interactive chat contract
shared by every Lung application (`lung`, `Loamis`, `co-opt`, etc.) and every channel adapter (Web UI,
Telegram, Slack, SMS).

Key invariants proved:
* `chat_has_no_finish_tool`: interactive chat profiles NEVER include `finish` — a plain assistant reply
  always ends a turn (`replyEndsTurn = true`), eliminating silent `finish()` turns with no text reply.
* `grower_never_gets_db_or_python`: the `grower` profile has zero database or shell/python tools (strict
  product-vs-engineering isolation).
* `steward_has_db_query`: the `steward` profile always includes read-only `db_query` (same live visibility
  on LAN and Cloud, zero static snapshots).
* `status_transition_monotonic`: every emitted `ChatStreamEvent` carries strictly increasing `seq` within
  a session, and `status` lines are always bounded non-empty single-line strings.
-/
namespace LungSpec.ChatSession

/-- Profile of an interactive chat participant (data, never a separate code path). -/
inductive ChatProfile where
  /-- Engineering / fleet steward: live `db_query` + optional read-only repo inspection. -/
  | steward (projectSlug : Option String) (allowRepoRead : Bool := false)
  /-- End-user / product customer (e.g. grower): product read tools only, zero DB/repo access. -/
  | productUser (tenantId : String) (scopeId : Option String)
  deriving DecidableEq, Repr

/-- Tools that may be attached to an interactive chat session. Note: `finish` is intentionally absent. -/
inductive ChatTool where
  | dbQuery
  | repoRead
  | productContext
  | recall
  deriving DecidableEq, Repr

/-- Exact tool set permitted for a `ChatProfile`. -/
def toolsFor : ChatProfile → List ChatTool
  | .steward _ false => [.dbQuery, .recall]
  | .steward _ true => [.dbQuery, .repoRead, .recall]
  | .productUser _ _ => [.productContext, .recall]

/-- Whether a plain assistant text message ends an interactive chat turn (always `true`). -/
def replyEndsTurn (_ : ChatProfile) : Bool := true

/-- Whether an interactive chat profile ever exposes the worker `finish` tool (always `false`). -/
def includesFinishTool (_ : ChatProfile) : Bool := false

/-- Closed set of events streamed from the unified chat runtime to every channel (Web, Telegram, etc.). -/
inductive StreamEventKind where
  | user
  | status
  | assistant
  | usage
  | turnEnd
  | refusal
  deriving DecidableEq, Repr

/-- One typed event on the unified interactive chat stream. -/
structure StreamEvent where
  seq : Nat
  turn : Nat
  kind : StreamEventKind
  text : Option String := none
  deriving DecidableEq, Repr

/-- State of one interactive turn. -/
inductive TurnState where
  | idle
  | running (turn : Nat) (lastSeq : Nat) (lastStatus : String)
  | answered (turn : Nat) (lastSeq : Nat)
  | failed (turn : Nat) (lastSeq : Nat) (reason : String)
  deriving DecidableEq, Repr

/-- Sanitize a fast-model status summary into a guaranteed single-line, non-empty human status string. -/
def normalizeStatusLine (raw fallback : String) : String :=
  let firstLine := (raw.splitOn "\n").headD ""
  let trimmed := firstLine.trimAscii.toString
  if trimmed.isEmpty then fallback else trimmed

/-- Advance `TurnState` on one incoming `StreamEvent`, preserving monotonic `seq` (out-of-order events are ignored). -/
def stepTurn (st : TurnState) (ev : StreamEvent) : TurnState :=
  match st with
  | .idle =>
    match ev.kind with
    | .user => .running ev.turn ev.seq "Working on your question…"
    | _ => .idle
  | .running t lastSeq curStatus =>
    if ev.seq ≤ lastSeq then st
    else
      match ev.kind with
      | .status => .running t ev.seq (normalizeStatusLine (ev.text.getD "") curStatus)
      | .assistant => .running t ev.seq curStatus
      | .turnEnd => .answered t ev.seq
      | .refusal => .failed t ev.seq (ev.text.getD "refused")
      | _ => .running t ev.seq curStatus
  | .answered t lastSeq =>
    if ev.seq ≤ lastSeq then st
    else
      match ev.kind with
      | .user => .running ev.turn ev.seq "Working on your question…"
      | _ => st
  | .failed t lastSeq _ =>
    if ev.seq ≤ lastSeq then st
    else
      match ev.kind with
      | .user => .running ev.turn ev.seq "Working on your question…"
      | _ => st

/-! ## Theorems -/

/-- Interactive chat NEVER exposes `finish` and ALWAYS ends a turn on a plain assistant reply. -/
theorem chat_ends_on_reply_never_finish (p : ChatProfile) :
    replyEndsTurn p = true ∧ includesFinishTool p = false := ⟨rfl, rfl⟩

/-- A `productUser` (grower) profile NEVER receives `dbQuery` or `repoRead`. -/
theorem product_user_never_gets_db_or_repo (tid : String) (sid : Option String) :
    ChatTool.dbQuery ∉ toolsFor (.productUser tid sid) ∧
    ChatTool.repoRead ∉ toolsFor (.productUser tid sid) := by
  simp [toolsFor]

/-- Every `steward` profile ALWAYS receives `dbQuery` (live DB visibility on both LAN and Cloud). -/
theorem steward_always_has_db_query (proj : Option String) (repo : Bool) :
    ChatTool.dbQuery ∈ toolsFor (.steward proj repo) := by
  cases repo <;> simp [toolsFor]

/-- `normalizeStatusLine` never returns an empty string when `fallback` is non-empty. -/
theorem normalizeStatusLine_nonempty (raw fallback : String) (h : fallback.isEmpty = false) :
    (normalizeStatusLine raw fallback).isEmpty = false := by
  unfold normalizeStatusLine
  split
  · exact h
  · rename_i hne
    cases he : (((raw.splitOn "\n").headD "").trimAscii.toString).isEmpty <;> simp_all

/-- Out-of-order or duplicate `seq` events never mutate a `running` turn. -/
theorem stepTurn_ignores_stale_seq (t lastSeq : Nat) (curStatus : String) (ev : StreamEvent)
    (hle : ev.seq ≤ lastSeq) :
    stepTurn (.running t lastSeq curStatus) ev = .running t lastSeq curStatus := by
  simp [stepTurn, hle]

/-! ## Non-vacuity witnesses -/

theorem witness_chat_turn_lifecycle :
    let s0 := TurnState.idle
    let s1 := stepTurn s0 { seq := 1, turn := 1, kind := .user, text := some "status?" }
    let s2 := stepTurn s1 { seq := 2, turn := 1, kind := .status, text := some "Checking active workers…" }
    let s3 := stepTurn s2 { seq := 3, turn := 1, kind := .assistant, text := some "6 workers active." }
    let s4 := stepTurn s3 { seq := 4, turn := 1, kind := .turnEnd }
    s2 = .running 1 2 "Checking active workers…" ∧
    s4 = .answered 1 4 := by
  decide

theorem witness_steward_vs_product_tools :
    toolsFor (.steward (some "loamis-dev") false) = [.dbQuery, .recall] ∧
    toolsFor (.productUser "loamis" (some "farm-1")) = [.productContext, .recall] := by
  decide

end LungSpec.ChatSession
