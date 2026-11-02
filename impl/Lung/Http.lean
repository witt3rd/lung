import LungSpec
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
Authorization header. Hard overall deadline `timeoutMs`. Errors on transport failure, TLS
verification failure, or any non-2xx status. -/
def httpPost (url bearer body : String) (timeoutMs : UInt32 := 120000) (cancel : UInt32 := Cancel.none) :
    IO String :=
  httpRequestC "POST" url bearer "" "application/json" body timeoutMs cancel

/-- A general request: method `GET` or `POST`, extra header lines (`Name: value`, separated by `\n`, no
control bytes), a content type, and a body. Same deadline, cancel and error classification as `httpPost`. -/
def httpRequest (method url bearer headers ctype body : String) (timeoutMs : UInt32 := 120000)
    (cancel : UInt32 := Cancel.none) : IO String :=
  httpRequestC method url bearer headers ctype body timeoutMs cancel

open LungSpec in
/-- Map the substrate's `lung:<tag>:<retry_after_ms>:<message>` error to a classified provider
failure (the closed `ProviderClass`) and its message. Anything unrecognised is `transport`. -/
def classifyError (e : String) : ProviderFailure × String :=
  match e.splitOn ":" with
  | "lung" :: tag :: ra :: rest =>
    let msg := ":".intercalate rest
    let retry : Option Nat := ra.toInt?.bind fun i => if i >= 0 then some i.toNat else none
    let lower := msg.toLower
    let cls : ProviderClass :=
      match tag with
      | "timeout" => .timeout
      | "output" => .output
      | "transport" => .transport
      | "interrupted" => .interrupted
      | _ =>
        match (tag.drop 4).toNat? with
        | some 401 | some 403 => .auth
        | some 402 => .quota
        | some 408 => .timeout
        | some 429 => .rateLimit
        | some 525 | some 526 => .invalid
        | some n =>
          if n ≥ 500 then .overloaded
          else if (lower.contains "context" && (lower.contains "length" || lower.contains "window"
              || lower.contains "too long" || lower.contains "maximum"))
              || lower.contains "prompt token count" || lower.contains "prompt is too long"
              || lower.contains "input is too long" || lower.contains "too many tokens"
              || (lower.contains "exceeds" && lower.contains "limit" && lower.contains "token") then .overflow
          else .invalid
        | none => .transport
    (⟨cls, retry⟩, msg)
  | _ => (⟨.transport, none⟩, e)

end Lung
