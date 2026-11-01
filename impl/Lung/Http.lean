import LungSpec
/-! Trusted substrate binding: one HTTP/1.1 POST, TLS-verified (`substrate/http.c`,
docs/trust-boundary.md). UNVERIFIED: part of the trust boundary. -/
namespace Lung

@[extern "lung_http_post"]
private opaque httpPostC (url : @& String) (bearer : @& String) (body : @& String)
    (timeoutMs : UInt32) : IO String

/-- POST `body` (JSON) to `url` (`http://` or `https://`; no redirects). `bearer` empty = no
Authorization header. Hard overall deadline `timeoutMs`. Errors on transport failure, TLS
verification failure, or any non-2xx status. -/
def httpPost (url bearer body : String) (timeoutMs : UInt32 := 120000) : IO String :=
  httpPostC url bearer body timeoutMs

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
              || lower.contains "too long" || lower.contains "maximum")) then .overflow
          else .invalid
        | none => .transport
    (⟨cls, retry⟩, msg)
  | _ => (⟨.transport, none⟩, e)

end Lung
