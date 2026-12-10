import LungSpec.HttpPlan
/-! Trusted substrate binding: one HTTP/1.1 POST, TLS-verified (`substrate/http.c`,
docs/trust-boundary.md). UNVERIFIED: part of the trust boundary. All snapshot/request/cancel
wrappers live in `LungSpec.HttpPlan`; this module declares only the `@[extern]` substrate bindings
and thin `abbrev` exports. -/
namespace Lung

private opaque HttpProgressPointed : NonemptyType

/-- Live atomic progress handle for an in-flight `httpPostWatched` / `httpRequestWatched` call (`substrate/http.c`). -/
def HttpProgress : Type := HttpProgressPointed.type
instance : Nonempty HttpProgress := HttpProgressPointed.property

/-- Snapshot of an in-flight HTTP call's live progress counters:
    `bytesReceived` (raw HTTP bytes read so far), `connected` (whether TCP/TLS is established),
    `status` (HTTP status code once headers are parsed), and `lastEventMs` (`CLOCK_MONOTONIC` ms of the last progress event). -/
abbrev HttpProgress.Snapshot := LungSpec.HttpPlan.Snapshot

@[extern "lung_http_progress_new"]
opaque HttpProgress.new : IO HttpProgress

@[extern "lung_http_progress_read"]
private opaque httpProgressReadC (progress : @& HttpProgress) : IO (Nat × Bool × Option Nat × Option Nat)

@[extern "lung_http_request"]
private opaque httpRequestC (method : @& String) (url : @& String) (bearer : @& String)
    (headers : @& String) (ctype : @& String) (body : @& String)
    (timeoutMs : UInt32) (cancelFd : UInt32) : IO String

@[extern "lung_http_request_with_headers"]
private opaque httpRequestWithHeadersC (method : @& String) (url : @& String) (bearer : @& String)
    (headers : @& String) (ctype : @& String) (body : @& String)
    (timeoutMs : UInt32) (cancelFd : UInt32) : IO (String × String)

@[extern "lung_http_request_watched"]
private opaque httpRequestWatchedC (method : @& String) (url : @& String) (bearer : @& String)
    (headers : @& String) (ctype : @& String) (body : @& String)
    (timeoutMs : UInt32) (cancelFd : UInt32) (progress : @& HttpProgress) : IO String

/-- A cancel handle (an eventfd). `Cancel.fire` makes a call using it fail promptly as `interrupted`. -/
@[extern "lung_cancel_new"] opaque Cancel.new : IO UInt32
@[extern "lung_cancel_fire"] opaque Cancel.fire (fd : UInt32) : IO Unit
@[extern "lung_cancel_close"] opaque Cancel.close (fd : UInt32) : IO Unit

/-- No cancel handle. -/
abbrev Cancel.none : UInt32 := LungSpec.HttpPlan.cancelNone

private abbrev hooks : LungSpec.HttpPlan.HttpHooks IO HttpProgress :=
  LungSpec.HttpPlan.mkHttpHooks httpProgressReadC httpRequestC httpRequestWatchedC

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

/-- A general request: method `GET`, `POST` or `PUT`, extra header lines (`Name: value`, separated by `
`, no
control bytes), a content type, and a body. Same deadline, cancel and error classification as `httpPost`. -/
abbrev httpRequest (method url bearer headers ctype body : String)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO String :=
  LungSpec.HttpPlan.requestM hooks method url bearer headers ctype body timeoutMs cancel

/-- Like `httpRequest`, returning `(rawResponseHeaders, decodedBody)` so protocols like MCP Streamable HTTP
    can read response headers such as `Mcp-Session-Id` directly from `substrate/http.c`. -/
def httpRequestWithHeaders (method url bearer headers ctype body : String)
    (timeoutMs : UInt32 := LungSpec.HttpPlan.defaultTimeoutMs)
    (cancel : UInt32 := LungSpec.HttpPlan.cancelNone) : IO (String × String) :=
  httpRequestWithHeadersC method url bearer headers ctype body timeoutMs cancel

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
