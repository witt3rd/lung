module
public import Std.Http.Protocol.H1
namespace LungSpec.HttpEncode
open Std.Http Std.Http.Protocol.H1
@[expose] public section

/-- Validate before the standard header constructor trims whitespace. -/
def clean (s : String) : Bool := s.all fun c => c.toNat ≥ 32 && c.toNat != 127

def extra (headers : Headers) (line : String) : Option Headers := do
  guard (clean line)
  let name := (line.takeWhile (· != ':')).toString
  let key := name.toLower
  guard (line != name && !["host", "content-length", "transfer-encoding", "connection"].contains key)
  headers.insert? name (line.drop (name.length + 1)).toString

/-- Responses are read on one connection per exchange; framing belongs to Std.Http. -/
def prepare (method bearer headers ctype body host path : String) : Option (ByteArray × Machine .sending) := do
  guard (clean bearer && clean ctype && clean host && clean path)
  guard (method == "POST" || method == "PUT" || method == "GET")
  let verb ← Method.ofString? method
  let uri ← RequestTarget.parse? path
  guard (toString uri == path)
  let mut hs ← Headers.empty.insert? "Host" host
  hs ← hs.insert? "User-Agent" "lung"
  hs ← hs.insert? "Accept" "application/json"
  hs ← hs.insert? "Connection" "close"
  if method != "GET" then hs ← hs.insert? "Content-Type" ctype
  if !bearer.isEmpty then hs ← hs.insert? "Authorization" ("Bearer " ++ bearer)
  if !headers.isEmpty then
    let ls := headers.splitOn "\n"
    hs ← (if headers.endsWith "\n" then ls.dropLast else ls).foldlM extra hs
  let payload := if method == "GET" then ByteArray.empty else body.toUTF8
  let head : Request.Head := { method := verb, version := .v11, uri, headers := hs }
  let m : Machine .sending := { config := { enableKeepAlive := false, maxChunkSize := 64 * 1024 * 1024 } }
  let m := (m.setKnownSize (.fixed payload.size)).send head
  let m := if payload.isEmpty then m else m.sendData #[{data := payload}]
  let (m, out) := m.userClosedBody.step
  guard (!m.failed)
  return (out.output.toByteArray, m)

def request (method bearer headers ctype body host path : String) : Option ByteArray :=
  (prepare method bearer headers ctype body host path).map Prod.fst

theorem reject_control (hs : Headers) (s : String) (bad : clean s = false) : extra hs s = none := by
  simp [extra, bad, guard]
#guard !clean "x:\r"
end
end LungSpec.HttpEncode
