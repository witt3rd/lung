import LungSpec
import LeanJson.Parse
import LeanJson.Compat
/-! # The device-flow replies as `CopilotNet.login` read them before the pinned parser (`LungSpec.DeviceFlow`)

The theorems say what `grant` and `step` answer for a `LeanJson.Value`. They do not say the pair (`LeanJson.parseFast`, then the function) answers what the `Lean.Json` code answered. This suite
writes the old code out (`oldGrant`, `oldStep`: the oracle) and compares over replies of every shape. Success and the named failures (an untrusted URL, a refused flow) must agree exactly; where the
old code failed with a `Lean.Json` message (a missing property, text that is not JSON) the new one must fail with its own wording (`badReply`, `notJson`). Test code: not part of what `lung-agent` executes. -/
namespace Lung.DeviceFlowCheck
open LeanJson.Compat LungSpec DeviceFlow

/-- The grant `login` read from the first reply, as it was: the fields, then the default numbers, then the URL check. -/
def oldGrant (dev : String) : Except String (String × String × String × Nat × Nat) := do
  let j ← Json.parse dev
  let deviceCode ← (j.getObjVal? "device_code").bind (·.getStr?)
  let userCode ← (j.getObjVal? "user_code").bind (·.getStr?)
  let uri ← (j.getObjVal? "verification_uri").bind (·.getStr?)
  let interval := ((j.getObjVal? "interval").toOption.bind fun v => v.getNat?.toOption).getD 5
  let expiresIn := ((j.getObjVal? "expires_in").toOption.bind fun v => v.getNat?.toOption).getD 900
  unless uri.startsWith "https://" do throw "untrusted verification_uri"
  pure (deviceCode, userCode, uri, interval, expiresIn)

/-- One poll reply, as it was: a token, the interval to wait next, or the end. -/
def oldStep (r : String) (interval : Nat) : Except String (String ⊕ Nat) := do
  let rj ← Json.parse r
  if let .ok tok := (rj.getObjVal? "access_token").bind (·.getStr?) then return .inl tok
  match (rj.getObjVal? "error").bind (·.getStr?) with
  | .ok "authorization_pending" => pure (.inr interval)
  | .ok "slow_down" => pure (.inr (interval + 5))
  | .ok e => throw s!"device flow failed: {e}"
  | .error _ => throw "device flow: bad response"

/-- The pair the new handler runs: the pinned parser, then the spec's reading. -/
def newGrant (dev : String) : Except String DeviceFlow.Grant :=
  match LeanJson.parseFast dev.toUTF8 with
  | .ok v => grant v
  | .error _ => .error notJson
def newStep (r : String) (interval : Nat) : Except String (String ⊕ Nat) :=
  match LeanJson.parseFast r.toUTF8 with
  | .ok v => step v interval
  | .error _ => .error notJson

def grants : List String :=
  [ "{\"device_code\":\"dc\",\"user_code\":\"ABCD-1234\",\"verification_uri\":\"https://github.com/login/device\",\"expires_in\":900,\"interval\":5}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"https://github.com/login/device\"}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"https://github.com/login/device\",\"interval\":0,\"expires_in\":1}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"https://github.com/login/device\",\"interval\":\"7\",\"expires_in\":-3}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"https://github.com/login/device\",\"interval\":2.5,\"expires_in\":null}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"http://github.com/login/device\"}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"\"}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"HTTPS://github.com\"}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":\"javascript:alert(1)\"}"
  , "{\"user_code\":\"U\",\"verification_uri\":\"https://x\"}", "{\"device_code\":\"dc\",\"verification_uri\":\"https://x\"}", "{\"device_code\":\"dc\",\"user_code\":\"U\"}"
  , "{\"device_code\":1,\"user_code\":\"U\",\"verification_uri\":\"https://x\"}", "{\"device_code\":\"dc\",\"user_code\":null,\"verification_uri\":\"https://x\"}"
  , "{\"device_code\":\"dc\",\"user_code\":\"U\",\"verification_uri\":[\"https://x\"]}"
  , "{\"error\":\"unauthorized_client\"}", "{}", "[]", "null", "\"x\"", "12", "", "not json", "{\"device_code\":", "{\"device_code\":\"a\",\"device_code\":\"b\",\"user_code\":\"U\",\"verification_uri\":\"https://x\"}" ]

def polls : List String :=
  [ "{\"access_token\":\"gho_x\",\"token_type\":\"bearer\",\"scope\":\"read:user\"}", "{\"error\":\"authorization_pending\"}", "{\"error\":\"slow_down\",\"interval\":10}"
  , "{\"error\":\"expired_token\"}", "{\"error\":\"access_denied\",\"error_description\":\"no\"}", "{\"error\":\"\"}", "{\"error\":7}", "{\"error\":null}"
  , "{\"access_token\":\"t\",\"error\":\"slow_down\"}", "{\"access_token\":7,\"error\":\"slow_down\"}", "{\"access_token\":null,\"error\":\"authorization_pending\"}"
  , "{}", "[]", "null", "\"error\"", "", "<html>502</html>", "{\"error\":\"authorization_pending\"" ]

def sameKind {α β : Type} (o : Except String α) (n : Except String β) (eq : α → β → Bool) : Bool :=
  match o, n with
  | .ok a, .ok b => eq a b
  | .error m, .error m' =>
    -- a message the old code wrote itself must be the same; a Lean.Json message (a missing property, text that is not JSON) is replaced by the spec's wording
    if m == "untrusted verification_uri" || m == "device flow: bad response" || m.startsWith "device flow failed: " then m == m' else m' == badReply || m' == notJson
  | _, _ => false

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for s in grants do
    n := n + 1
    let ok := sameKind (oldGrant s) (newGrant s) fun (d, u, r, i, e) g => g.deviceCode == d && g.userCode == u && g.uri == r && g.interval == i && g.expiresIn == e
    if !ok then IO.eprintln s!"[device-flow check] FAILED: grant {s.take 80}"; bad := bad + 1
  for s in polls do
    for i in [0, 5, 12] do
      n := n + 1
      let ok := sameKind (oldStep s i) (newStep s i) fun a b => a == b
      if !ok then IO.eprintln s!"[device-flow check] FAILED: poll {s.take 60} at {i}"; bad := bad + 1
  -- not vacuous: grants and every kind of poll answer
  let okG := (grants.filter fun s => (newGrant s).toOption.isSome).length
  let tokens := (polls.filter fun s => match newStep s 5 with | .ok (.inl _) => true | _ => false).length
  let waits := (polls.filter fun s => match newStep s 5 with | .ok (.inr _) => true | _ => false).length
  if okG < 4 || tokens < 1 || waits < 2 || (grants.length - okG) < 10 then IO.eprintln s!"[device-flow check] FAILED: the corpus is lopsided ({okG} grants, {tokens} tokens, {waits} waits)"; bad := bad + 1
  if bad == 0 then IO.println s!"device flow: the pinned parser and the spec's reading answer {n} replies exactly as Lean.Json and the string-keyed handler did (Lean.Json's own messages aside): ok"; return 0
  else return 1

end Lung.DeviceFlowCheck
