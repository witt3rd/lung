import LungSpec
/-! # The chat request as the handler built it before the spec did (`LungSpec.ChatRequest`)

The theorems say what is in the body and when. They do not say the bytes are those of `Llm.chatBody`. This suite writes the old code out as it stood (`oldBody`: the oracle) and compares the spec over every
combination of the options and the kinds of block, and the retry decision over errors of every class. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ChatRequestCheck
open Lean LungSpec LungSpec.ChatRequest

/-- `chatBody` as it was. -/
def oldBody (model : String) (maxTokens : Option Nat) (msgs : Array (String × String))
    (tools : Option Json) (toolsOff : Bool) (stream : Bool) : String :=
  let base := [("model", Json.str model),
    ("messages", Json.arr (msgs.map fun (role, text) =>
      if role == "@json" then ((Json.parse text).toOption.getD Json.null)
      else Json.mkObj [("role", role), ("content", text)])),
    ]
  let base := match maxTokens with | some n => base ++ [("max_tokens", Json.num n)] | none => base
  let base := if stream then base ++ [("stream", Json.bool true), ("stream_options", Json.mkObj [("include_usage", Json.bool true)])] else base
  let extra := match tools with
    | some t => [("tools", t)] ++ (if toolsOff then [("tool_choice", Json.str "none")] else [])
    | none => []
  (Json.mkObj (base ++ extra)).compress

def oldRetry (e : String) : Bool :=
  let (f, msg) := WireError.classify e
  f.cls == .auth || (f.cls == .invalid && msg.contains "uthorization")

def contexts : List (Array (String × String)) :=
  [#[], #[("system", "sys")], #[("system", "sys"), ("user", "hi"), ("@json", "{\"role\":\"tool\",\"content\":\"r\"}")], #[("@json", "not json")], #[("assistant", "é \"quoted\"\n"), ("@json", "[1,2]")],
   #[("user", "a"), ("user", "a")], #[("@json", ""), ("tool", "")]]

def toolSets : List (Option Json) := [none, some (Json.arr #[Json.mkObj [("type", "function")]]), some Json.null]

def errors : List String :=
  ["lung:http401:-1:No auth", "lung:http400:-1:bad request: Authorization header is badly formatted", "lung:http402:-1:calls per hour", "lung:http400:-1:Invalid", "lung:http500:-1:x", "connection refused",
   "lung:timeout:-1:x", "lung:http403:-1:Forbidden", "lung:http400:-1:authorization", "lung:http525:-1:Authorization"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[chat request check] FAILED: {what}"
    pure (if c then 0 else 1)
  for ctx in contexts do
    for mt in [none, some 0, some 4000] do
      for t in toolSets do
        for off in [true, false] do
          for s in [true, false] do
            n := n + 1
            bad := bad + (← chk s!"body of {ctx.size} blocks, max {mt}, tools {t.isSome}, off {off}, stream {s}" (body "m" mt ctx t off s == oldBody "m" mt ctx t off s))
  bad := bad + (← chk "the defaults are streaming, no tools" (body "m" none contexts[1]! == oldBody "m" none contexts[1]! none false true))
  for e in errors do
    n := n + 1
    bad := bad + (← chk s!"retry after {repr e}" ((retryBearer e).isSome == oldRetry e))
  bad := bad + (← chk "the url" (chatUrl CopilotLogin.defaultBase == CopilotLogin.defaultBase ++ "/chat/completions"))
  bad := bad + (← chk "the breaker's refusal is not retried" (!(retryBearer (WireError.breakerRefusal "calls per hour")).isSome && (retryBearer (WireError.exchangeRefusal "log in")).isSome))
  if bad == 0 then IO.println s!"chat request check: the spec builds {n} request bodies and retry decisions exactly as the handler did: ok"; return 0
  else return 1

end Lung.ChatRequestCheck
