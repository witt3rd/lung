import LungSpec.WireError
/-! Trusted substrate binding: one HTTP/1.1 POST, TLS-verified (`substrate/http.c`,
docs/trust-boundary.md). UNVERIFIED: part of the trust boundary. -/
namespace Lung

private opaque HttpProgressPointed : NonemptyType

/-- Live atomic progress handle for an in-flight `httpPostWatched` / `httpRequestWatched` call (`substrate/http.c`). -/
def HttpProgress : Type := HttpProgressPointed.type
instance : Nonempty HttpProgress := HttpProgressPointed.property

/-- Snapshot of an in-flight HTTP call's live progress counters:
    `bytesReceived` (raw HTTP bytes read so far), `connected` (whether TCP/TLS is established),
    `status` (HTTP status code once headers are parsed), and `lastEventMs` (`CLOCK_MONOTONIC` ms of the last progress event). -/
structure HttpProgress.Snapshot where
  bytesReceived : Nat
  connected : Bool
  status : Option Nat
  lastEventMs : Option Nat
  deriving DecidableEq, Repr

@[extern "lung_http_progress_new"]
opaque HttpProgress.new : IO HttpProgress

@[extern "lung_http_progress_read"]
private opaque httpProgressReadC (progress : @& HttpProgress) : IO (Nat × Bool × Option Nat × Option Nat)

/-- Read a consistent atomic snapshot of `progress`. -/
def HttpProgress.read (progress : HttpProgress) : IO HttpProgress.Snapshot := do
  let (bytesReceived, connected, status, lastEventMs) ← httpProgressReadC progress
  pure { bytesReceived, connected, status, lastEventMs }

@[extern "lung_http_request"]
private opaque httpRequestC (method : @& String) (url : @& String) (bearer : @& String)
    (headers : @& String) (ctype : @& String) (body : @& String)
    (timeoutMs : UInt32) (cancelFd : UInt32) : IO String

@[extern "lung_http_request_watched"]
private opaque httpRequestWatchedC (method : @& String) (url : @& String) (bearer : @& String)
    (headers : @& String) (ctype : @& String) (body : @& String)
    (timeoutMs : UInt32) (cancelFd : UInt32) (progress : @& HttpProgress) : IO String

/-- A cancel handle (an eventfd). `Cancel.fire` makes a call using it fail promptly as `interrupted`. -/
@[extern "lung_cancel_new"] opaque Cancel.new : IO UInt32
@[extern "lung_cancel_fire"] opaque Cancel.fire (fd : UInt32) : IO Unit
@[extern "lung_cancel_close"] opaque Cancel.close (fd : UInt32) : IO Unit

/-- No cancel handle. -/
def Cancel.none : UInt32 := 0xFFFFFFFF

/-- POST `body` (JSON) to `url` (`http://` or `https://`; no redirects). `bearer` empty = no
Authorization header. Deadline `timeoutMs` of silence: every byte received restarts it (in an event stream, only a `data:` event does: comment keepalives are not progress), so a route that never answers ends the call and a long streamed answer does not. Errors on transport failure, TLS
verification failure, or any non-2xx status. -/
def httpPost (url bearer body : String) (timeoutMs : UInt32 := 120000) (cancel : UInt32 := Cancel.none) :
    IO String :=
  httpRequestC "POST" url bearer "" "application/json" body timeoutMs cancel

/-- A general request: method `GET`, `POST` or `PUT`, extra header lines (`Name: value`, separated by `\n`, no
control bytes), a content type, and a body. Same deadline, cancel and error classification as `httpPost`. -/
def httpRequest (method url bearer headers ctype body : String) (timeoutMs : UInt32 := 120000)
    (cancel : UInt32 := Cancel.none) : IO String :=
  httpRequestC method url bearer headers ctype body timeoutMs cancel

/-- Like `httpPost`, updating `progress` atomically during the call. -/
def httpPostWatched (url bearer body : String) (progress : HttpProgress)
    (timeoutMs : UInt32 := 120000) (cancel : UInt32 := Cancel.none) : IO String :=
  httpRequestWatchedC "POST" url bearer "" "application/json" body timeoutMs cancel progress

/-- Like `httpRequest`, updating `progress` atomically during the call. -/
def httpRequestWatched (method url bearer headers ctype body : String) (progress : HttpProgress)
    (timeoutMs : UInt32 := 120000) (cancel : UInt32 := Cancel.none) : IO String :=
  httpRequestWatchedC method url bearer headers ctype body timeoutMs cancel progress

/-- Map the substrate's `lung:<tag>:<retry_after_ms>:<message>` error to a classified provider failure (the closed `ProviderClass`) and its message: the spec's
`WireError.classify`, which decides; anything unrecognised is `transport`. -/
def classifyError (e : String) : LungSpec.ProviderFailure × String := LungSpec.WireError.classify e

end Lung
