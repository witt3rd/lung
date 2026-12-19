module
public import Std.Http.Protocol.H1

/-! Outbound byte boundary for Lung. The transport owns TCP/TLS, the caller owns
cancellation. Only clean EOF reaches the H1 decoder as end-of-input. In particular,
a cancelled close-delimited response must not become a successful shorter answer.
IO failures throw; only a successful empty read indicates EOF. -/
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
structure Port (H : Type) where
  acquire : String → String → Bool → UInt32 → UInt32 → IO H
  write : H → ByteArray → IO Unit
  read : H → UInt64 → IO ByteArray
  release : H → IO Unit

abbrev Client := Machine .sending

def receive (client : Client) : Except Failure Input → Except Failure Client
  | .error e => .error e
  | .ok .eof => .ok client.noMoreInput
  | .ok (.bytes data _) => .ok (client.feed data)

theorem receive_error (client : Client) (e : Failure) :
    receive client (.error e) = .error e := rfl

/-- Inspect errors both before and after pulling. Return the original chunk,
including the final bit. Std.Http.Protocol.H1.PulledChunk.incomplete means the
wire chunk continues in another read. Only EOF or final makes that truncation. -/
def pull (client : Client) (eof : Bool) : Except Failure (Client × Option PulledChunk) :=
  let (next, chunk) := client.pullBody
  if client.failed || next.failed || chunk.any (fun p => p.incomplete && (eof || p.final)) then .error .framing
  else .ok (next, chunk)

theorem pull_ok_iff (client next : Client) (chunk : Option PulledChunk) (eof : Bool) :
    pull client eof = .ok (next, chunk) ↔ client.pullBody = (next, chunk) ∧
      client.failed = false ∧ next.failed = false ∧
      chunk.any (fun p => p.incomplete && (eof || p.final)) = false := by
  unfold pull
  cases client.pullBody with
  | mk m o =>
    simp only
    split <;> simp_all <;> grind

end
end LungSpec.HttpTransport
