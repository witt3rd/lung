import LungSpec.HttpPlan
import LungSpec.HttpExchange
import Std.Sync.Mutex
/-! Trusted substrate binding: one HTTP/1.1 POST, TLS-verified (`substrate/http.c`,
docs/trust-boundary.md). UNVERIFIED: part of the trust boundary. All snapshot/request/cancel
wrappers live in `LungSpec.HttpPlan`; this module declares only the `@[extern]` substrate bindings
and thin `abbrev` exports. -/
namespace Lung

structure HttpProgress where
  private state : Std.Mutex LungSpec.HttpExchange.Snapshot
  deriving Nonempty

/-- Snapshot of an in-flight HTTP call's live progress counters:
    `bytesReceived` (raw HTTP bytes read so far), `connected` (whether TCP/TLS is established),
    `status` (HTTP status code once headers are parsed), and `lastEventMs` (`CLOCK_MONOTONIC` ms of the last progress event). -/
abbrev HttpProgress.Snapshot := LungSpec.HttpPlan.Snapshot

def HttpProgress.new : IO HttpProgress := return ⟨← Std.Mutex.new LungSpec.HttpExchange.initial⟩

private opaque SocketPointed : NonemptyType
private abbrev Socket := SocketPointed.type
@[extern "lung_http_open"] private opaque connectC (host port : @& String) (tls : Bool)
    (timeoutMs cancelFd : UInt32) : IO Socket
@[extern "lung_http_write"] private opaque writeC (socket : @& Socket) (bytes : @& ByteArray) : IO Unit
@[extern "lung_http_read"] private opaque readC (socket : @& Socket) (deadline : UInt64) : IO ByteArray
@[extern "lung_http_close"] private opaque closeC (socket : @& Socket) : IO Unit

private def exchange (m url b h c d : String) (t f : UInt32) (p : Option HttpProgress)
    (refusal : Nat → ByteArray → Option String := fun _ _ => none) :
    IO (Std.Http.Headers × String) := do
  let publish := fun snapshot => do
    if let some progress := p then progress.state.atomically (set snapshot)
  try
    LungSpec.HttpExchange.run ⟨connectC, writeC, readC, closeC⟩ publish m url b h c d t f refusal
  finally
    if let some progress := p then
      progress.state.atomically (modify fun (n, _, code, time) => (n, false, code, time))

/-- A cancel handle (an eventfd). `Cancel.fire` makes a call using it fail promptly as `interrupted`. -/
@[extern "lung_cancel_new"] opaque Cancel.new : IO UInt32
@[extern "lung_cancel_fire"] opaque Cancel.fire (fd : UInt32) : IO Unit
@[extern "lung_cancel_close"] opaque Cancel.close (fd : UInt32) : IO Unit

/-- No cancel handle. -/
abbrev Cancel.none : UInt32 := LungSpec.HttpPlan.cancelNone

private abbrev hooks : LungSpec.HttpPlan.HttpHooks IO HttpProgress :=
  LungSpec.HttpPlan.mkHttpHooks (fun p => p.state.atomically get)
    (fun m u b h c d t f => Prod.snd <$> exchange m u b h c d t f none)
    (fun m u b h c d t f p => Prod.snd <$> exchange m u b h c d t f (some p))

/-- Read a consistent atomic snapshot of `progress`. -/
abbrev HttpProgress.read (progress : HttpProgress) : IO HttpProgress.Snapshot :=
  LungSpec.HttpPlan.readProgressM hooks progress

/-- POST `body` (JSON) to `url` (`http://` or `https://`; no redirects). `bearer` empty = no
Authorization header. Deadline `timeoutMs` of silence: every byte received restarts it (in an event stream, only a `data:` event does: comment keepalives are not progress), so a route that never answers ends the call and a long streamed answer does not. Errors on transport failure, TLS
verification failure, or any non-2xx status. -/
abbrev httpPost (url bearer body : String)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO String :=
  LungSpec.HttpPlan.postM hooks url bearer body timeoutMs cancel

/-- Like `httpPost`, with a protocol decoder for structured refusal bodies. -/
def httpPostWithRefusal (url bearer body : String) (timeoutMs : UInt32)
    (refusal : Nat → ByteArray → Option String) : IO String :=
  Prod.snd <$> exchange "POST" url bearer "" "application/json" body timeoutMs Cancel.none none refusal

/-- A general request: method `GET`, `POST` or `PUT`, extra header lines (`Name: value`, separated by `
`, no
control bytes), a content type, and a body. Same deadline, cancel and error classification as `httpPost`. -/
abbrev httpRequest (method url bearer headers ctype body : String)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO String :=
  LungSpec.HttpPlan.requestM hooks method url bearer headers ctype body timeoutMs cancel

/-- Return the parsed headers from the same exchange as the decoded body. -/
def httpRequestWithHeaders (method url bearer headers ctype body : String)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO (Std.Http.Headers × String) :=
  exchange method url bearer headers ctype body timeoutMs cancel none

/-- Like `httpPost`, updating `progress` atomically during the call. -/
abbrev httpPostWatched (url bearer body : String) (progress : HttpProgress)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO String :=
  LungSpec.HttpPlan.postWatchedM hooks url bearer body progress timeoutMs cancel

/-- Like `httpRequest`, updating `progress` atomically during the call. -/
abbrev httpRequestWatched (method url bearer headers ctype body : String) (progress : HttpProgress)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO String :=
  LungSpec.HttpPlan.requestWatchedM hooks method url bearer headers ctype body progress timeoutMs cancel

/-- Map the substrate's `lung:<tag>:<retry_after_ms>:<message>` error to a classified provider failure (the closed `ProviderClass`) and its message: the spec's
`WireError.classify`, which decides; anything unrecognised is `transport`. -/
abbrev classifyError : String → LungSpec.ProviderFailure × String :=
  LungSpec.HttpPlan.classifyError

end Lung
