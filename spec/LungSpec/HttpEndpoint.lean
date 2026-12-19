module
public import Std.Http.Data.URI
public import Std.Http.Data.Headers
meta import Std.Http.Data.URI
meta import Std.Http.Data.Headers
namespace LungSpec.HttpEndpoint
open Std.Http
@[expose] public section

structure Endpoint where
  host : String
  port : UInt16
  tls : Bool
  authority : String
  target : String
  deriving Repr

def parse (url : String) : Option Endpoint := do
  let uri ← URI.parse? url
  let a ← uri.authority
  guard (a.userInfo.isNone && uri.fragment.isNone)
  let scheme := toString uri.scheme
  guard (scheme == "https" || scheme == "http")
  let tls := scheme == "https"
  let port ← match a.port with
    | .omitted => some (if tls then 443 else 80 : UInt16)
    | .value p => some p
    | .empty => none
  let host := match a.host with
    | .ipv6 ip => toString ip
    | h => toString h
  guard (!host.isEmpty && !host.contains '\x00')
  let path := uri.path.render true (hasScheme := true)
  let target := (if path.isEmpty then "/" else path) ++ URI.Query.formatOption uri.query
  guard (url == toString uri)
  return ⟨host, port, tls, toString a, target⟩

/-- Preserve the previous last nonempty session ID policy. -/
def sessionId (headers : Headers) : Option String := do
  let values ← headers.getAll? (.ofString! "Mcp-Session-Id")
  return (← values.toList.reverse.find? (fun v => !v.value.isEmpty)).value

#guard (parse "https://example.org").map (·.port) == some 443
#guard (parse "http://127.0.0.1:8080/a%20b?q=1").map (·.target) == some "/a%20b?q=1"
#guard (parse "https://user@example.org/").isNone
#guard sessionId (Headers.empty.insert! "MCP-SESSION-ID" "abc") == some "abc"
end
end LungSpec.HttpEndpoint
