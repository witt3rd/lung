module
public import Std.Http.Protocol.H1

/-! Outbound byte boundary for Lung. The transport owns TCP/TLS, the caller owns
cancellation. Only clean EOF reaches the H1 decoder as end-of-input. In particular,
a cancelled close-delimited response must not become a successful shorter answer.
This contract is not wired to the production substrate yet. -/
namespace LungSpec.HttpTransport
open Std.Http.Protocol.H1
@[expose] public section

inductive Failure where
  | interrupted | timeout | transport (detail : String) | framing
  deriving DecidableEq, Repr

inductive Input where
  | bytes (data : ByteArray) (nonempty : data.size > 0)
  | eof

/-- One exchange, no pooling. Acquire verifies the peer and cleans up on failure.
A successful write transfers the entire buffer. Reads use the caller's absolute
monotonic deadline; the transport must not reset it on SSE keepalives. Release
is nonthrowing and must not close the caller's cancellation descriptor. -/
structure Port (m : Type → Type) (Handle : Type) where
  acquire : String → UInt16 → Bool → UInt32 → Nat → m (Except Failure Handle)
  write : Handle → ByteArray → Nat → m (Except Failure Unit)
  read : Handle → Nat → m (Except Failure Input)
  release : Handle → m Unit

/-- Scope the connection; release on normal return, typed failure or exception. -/
def withConnection {m : Type → Type} [Monad m] [MonadFinally m] {Handle α : Type}
    (port : Port m Handle) (host : String) (tcpPort : UInt16) (tls : Bool)
    (cancel : UInt32) (deadline : Nat) (use : Handle → m (Except Failure α)) : m (Except Failure α) := do
  match ← port.acquire host tcpPort tls cancel deadline with
  | .error err => return .error err
  | .ok h => try use h finally port.release h

abbrev Client := Machine .sending

def receive (client : Client) : Except Failure Input → Except Failure Client
  | .error e => .error e
  | .ok .eof => .ok client.noMoreInput
  | .ok (.bytes data _) => .ok (client.feed data)

theorem receive_error (client : Client) (e : Failure) :
    receive client (.error e) = .error e := rfl

/-- Inspect errors both before and after pulling. Return the original chunk,
including the final bit. No chunk is not evidence of successful completion. -/
def pull (client : Client) : Except Failure (Client × Option PulledChunk) :=
  let (next, chunk) := client.pullBody
  if client.failed || next.failed || chunk.any (·.incomplete) then .error .framing
  else .ok (next, chunk)

theorem pull_ok_iff (client next : Client) (chunk : Option PulledChunk) :
    pull client = .ok (next, chunk) ↔ client.pullBody = (next, chunk) ∧
      client.failed = false ∧ next.failed = false ∧ chunk.any (·.incomplete) = false := by
  unfold pull
  cases client.pullBody with
  | mk m o =>
    simp only
    split <;> simp_all <;> grind

end
end LungSpec.HttpTransport
