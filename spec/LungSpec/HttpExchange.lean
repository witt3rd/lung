module
public import LungSpec.HttpFlow
public import LungSpec.HttpControl
public import LungSpec.HttpDecode
public import LungSpec.HttpEndpoint
namespace LungSpec.HttpExchange
@[expose] public section

abbrev Snapshot := Nat × Bool × Option Nat × Option Nat
def initial : Snapshot := (0, false, none, none)

abbrev Transport := HttpTransport.Port

/-- The existing raw response memory protection, before dechunking. -/
def budget : Nat := 64 * 1024 * 1024

def renew (previous now : Nat) (progress : Bool) := if progress then now else previous

theorem keepalive (previous now : Nat) : renew previous now false = previous := rfl
theorem activity (previous now : Nat) : renew previous now true = now := rfl

/-- The generated loop uses the remaining byte budget as fuel: every non-EOF
    iteration consumes at least one byte. One extra read admits EOF at the bound. -/
@[specialize] def drive {H : Type} (io : Transport H) (h : H) (start timeout : Nat)
    (publish : Snapshot → IO Unit) (flow : HttpFlow.Flow) : IO HttpFlow.Flow := do
  let mut state := flow
  let mut received := 0
  let mut last := start
  let mut event := none
  for _ in [:budget + 1] do
    let chunk ← io.read h (last + timeout).toUInt64
    -- Remaining space is bounded by budget; a native ByteArray fits the host word.
    match HttpControl.classify (budget - received).toUInt64 chunk.size.toUInt64 with
    | .finish => return state
    | .reject => break
    | .feed => received := received + chunk.size
    let some (next, progress) := HttpFlow.advance state chunk
      | throw (IO.userError "lung:output:-1:malformed HTTP response")
    state := next
    last := renew last (← IO.monoMsNow) progress
    if progress then
      event := some last
    publish (received, true, state.head.map (·.status.toCode.toNat), event)
  throw (IO.userError "lung:output:-1:response too large")

@[specialize] def run {H : Type} (io : Transport H) (publish : Snapshot → IO Unit)
    (m url b headers c d : String) (timeout cancel : UInt32)
    (refusal : Nat → ByteArray → Option String := fun _ _ => none) : IO (Std.Http.Headers × String) := do
  publish initial
  if timeout == 0 then throw (IO.userError "lung:http400:-1:timeout_ms must be positive")
  let some ep := HttpEndpoint.parse url
    | throw (IO.userError "lung:transport:-1:unsupported or malformed url")
  let some (bytes, client) := HttpEncode.prepare m b headers c d ep.authority ep.target
    | throw (IO.userError "lung:transport:-1:invalid HTTP request")
  let start ← IO.monoMsNow
  let h ← io.acquire ep.host (toString ep.port) ep.tls timeout cancel
  let reply ← try
    publish (0, true, none, none)
    io.write h bytes
    drive io h start timeout.toNat publish {client}
  finally io.release h
  let some (head, body) := HttpFlow.finish reply
    | throw (IO.userError "lung:output:-1:malformed or incomplete HTTP response")
  match HttpDecode.result head body with
  | .ok text => pure (head.headers, text)
  | .error msg =>
    -- A protocol can recognize a structured denial using the complete body,
    -- never the truncated diagnostic. Ordinary HTTP callers still throw.
    match refusal head.status.toCode.toNat body with
    | some denial => pure (head.headers, denial)
    | none => throw (IO.userError msg)
end
end LungSpec.HttpExchange
