import LungSpec.AcpV1
import LungSpec.SessionRound
import Std.Sync.Mutex

/-! Story 3.2.1, cooperative cancel handoff v1 §§1–3. The mutex orders
admission, cancellation, streamed output and normal terminal commitment for
ONE prompt. It does not roll back an admitted effect. Only the turn writer
can settle the journal; requesting interruption does not acknowledge a halt. -/
namespace LungSpec.AcpCancel

inductive Phase where
  | running | stopped | sealed
  deriving BEq, DecidableEq

def request (active target : String) (phase : Phase) : Phase :=
  if phase = .running ∧ active = target then .stopped else phase

def commitTurn : Phase → Phase
  | .running => .sealed
  | p => p

theorem stops_iff (a b : String) : request a b .running = .stopped ↔ a = b := by
  simp [request]

theorem no_reopen (a b : String) : request a b .stopped = .stopped ∧ commitTurn .stopped = .stopped := by
  simp [request, commitTurn]

theorem completed (a b : String) : request a b (commitTurn .running) = .sealed := by
  simp [request, commitTurn]

#guard request "s" "s" .running == .stopped
#guard request "s" "other" .running == .running

/-- End the run, not just the round. A new prompt on this journal must not
resume the interrupted request or repeat any uncertain external effect. -/
def outcome : VbmWork.Outcome := .blocked .runFailed "ACP turn cancelled; prior external effects may be unknown" []
def terminal : List Entry := [.ev .cancel none, Outcome.record outcome]

theorem no_continue (path : String) (prior : List Entry) :
    SessionRound.contRefusal path true (prior ++ terminal) ≠ none := by
  have h : Session.runEnded terminal = true := by native_decide
  have done : Session.runEnded (prior ++ terminal) = true := by
    apply Session.phase_runEnded_iff _ |>.mp
    rw [Session.phase, Session.scan_append, Session.scan_runEnded_iff]
    exact Or.inr h
  rw [Session.runEnded_eq_isSome] at done
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp done
  rw [Ne, SessionRound.contRefusal_go, SessionRound.contVerdict_ended true _ o ho]
  simp

#guard (SessionRound.contRefusal "j" true terminal).isSome
#guard (AcpV1.sessionPromptResultOfOutcome outcome true).stopReason == .cancelled

structure State where
  phase : Phase := .running
  interrupt : IO Unit := pure ()

abbrev Token := Std.Mutex State

def new : IO Token := Std.Mutex.new {}

def stopped (t : Token) : IO Bool := t.atomically do return (← get).phase == .stopped

def stop (t : Token) (active target : String) : IO Unit := t.atomically do
  let s ← get
  let next := request active target s.phase
  if next != s.phase then
    set ({phase := next} : State)
    s.interrupt

def finish (t : Token) : IO Bool := t.atomically do
  let next := commitTurn (← get).phase
  set ({phase := next} : State)
  return next == .sealed

def check (t : Token) : IO Unit := do
  if ← stopped t then throw (IO.userError "lung:interrupted:-1:cancelled")

/-- Registration and removal are serialized with firing. Never fire an fd
once its owner can close it. One active transport per turn. -/
def withInterrupt {α : Type} (t : Token) (fire : IO Unit) (action : IO α) : IO α := do
  t.atomically do
    if (← get).phase != .running then throw (IO.userError "lung:interrupted:-1:cancelled")
    set ({interrupt := fire} : State)
  try action finally t.atomically (modify fun s => {s with interrupt := pure ()})

/-- Use the ACP codec; anything other than a valid cancel remains ordinary
ordered input. No interpretation of prompt text. -/
def cancel? (line : String) : Option (Option AcpV1.JsonRpcId × String) := do
  let j ← (LeanJson.Compat.Json.parse line).toOption
  if (j.getObjVal? "id").isOk then
    let req ← (AcpV1.decodeRequest j).toOption
    let .sessionCancel p ← (AcpV1.decodeAcpMethod req).toOption | none
    return (some req.id, p.sessionId)
  let n ← (AcpV1.decodeNotification j).toOption
  guard (n.method == "session/cancel")
  let p ← (AcpV1.decodeSessionCancelParams n.params).toOption
  return (none, p.sessionId)

#guard (cancel? r#"{"jsonrpc":"2.0","method":"session/cancel","params":{"sessionId":"s"}}"#).isSome
#guard (cancel? r#"{"jsonrpc":"2.0","id":{},"method":"session/cancel","params":{"sessionId":"s"}}"#).isNone

end LungSpec.AcpCancel
