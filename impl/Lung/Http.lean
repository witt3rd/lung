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

end Lung
