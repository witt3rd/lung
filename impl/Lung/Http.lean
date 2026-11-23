import LungSpec.WireError
/-! Trusted substrate binding: one HTTP/1.1 POST, TLS-verified (`substrate/http.c`,
docs/trust-boundary.md). UNVERIFIED: part of the trust boundary. -/
namespace Lung

@[extern "lung_http_request"]
private opaque httpRequestC (method : @& String) (url : @& String) (bearer : @& String)
    (headers : @& String) (ctype : @& String) (body : @& String)
    (timeoutMs : UInt32) (cancelFd : UInt32) : IO String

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

/-- Map the substrate's `lung:<tag>:<retry_after_ms>:<message>` error to a classified provider failure (the closed `ProviderClass`) and its message: the spec's
`WireError.classify`, which decides; anything unrecognised is `transport`. -/
def classifyError (e : String) : LungSpec.ProviderFailure × String := LungSpec.WireError.classify e

end Lung
