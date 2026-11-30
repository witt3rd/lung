import LungSpec
import Lung.Ports
import Lung.ReplyCheck
/-! # The chat request as the handler built it before the library did (`LungSpec.WireRequest`, the pinned `Request.encodeBytes`)

The theorems say what is in the body and when. They do not say the JSON is the one `LungSpec.ChatRequest.body` built. This suite writes the old code out as it stood (`oldBody`: the oracle, a `Lean.Json` object
`compress`ed) and compares the new body with it over every combination of the options and the kinds of block, as JSON VALUES (`Lean.Json` equality does not see the order of an object's members: the old object was
sorted by key, the library writes its fixed order: other bytes, the same request), and the retry decision over errors of every class. The old code took each message as a `(role, text)` pair (`Lung.ReplyCheck.msgPair`, the oracle's copy of `Native.msgPair`: a whole provider message as JSON text under the role `@json`); the messages are shapes lung
makes (an assistant turn with and without text and calls, a tool result) and the tools are the declarations lung ships. The deliberate differences (a tool entry that is no declaration, an assistant turn with no calls,
no tools) are asserted apart. Test code: not part of what `lung-agent` executes. -/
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

/-- The new body: the library's bytes through the pinned parser. -/
def newBody (model : String) (maxTokens : Option Nat) (msgs : Array LungSpec.Stored.Msg) (tools : Option LeanJson.Compat.Json) (toolsOff stream : Bool) : String :=
  LungSpec.WireRequest.body model maxTokens msgs (LungSpec.WireRequest.toolList Lung.Native.parseData tools) toolsOff stream

/-- Two bodies are the same request: the same JSON value. -/
def sameJson (a b : String) : Bool :=
  match Json.parse a, Json.parse b with
  | .ok x, .ok y => x == y
  | _, _ => false

def call (id name args : String) : Lung.Native.Call := ⟨id, name, args⟩

/-- Blocks of the shapes lung makes: every role, an assistant turn with and without text, with one and two calls (arguments with quotes, escapes and non-ASCII), a tool result. -/
def contexts : List (Array LungSpec.Stored.Msg) :=
  [#[], #[.text "system" "sys"], #[.text "system" "sys", .text "user" "hi"],
   #[.text "system" "sys", .text "user" "hi", .asst "" #[call "c1" "python" "{\"code\":\"print(1)\"}"], .tool "c1" "1\n"],
   #[.text "system" "sys", .text "user" "é \"quoted\"\n\\ tab\t \u0001 😀", .asst "thinking…" #[call "c1" "python" "{\"code\":\"x = 'é'\"}", call "c2" "recall" "{}"],
     .tool "c1" "", .tool "c2" "a \"b\" c", .text "assistant" "plain text", .text "user" "a", .text "user" "a"],
   #[.text "assistant" "é \"quoted\"\n", .text "system" ""]]

/-- Every tool declaration lung ships (the python tool, the finish tool, recall; the fleet's and the chief's verbs were retired with their handlers: decision 0049), and the sets of them. -/
def shipped : Array LeanJson.Compat.Json :=
  (Lung.Native.tools.getArr?.toOption.getD #[]) ++ #[LungSpec.Outcome.schema, LungSpec.ToolPorts.recallSchema]

def shippedLean : Array Json := shipped.map LungSpec.JsonBridge.toLean

def toolSets : List (Option LeanJson.Compat.Json) := [none, some (LeanJson.Compat.Json.arr shipped), some (LeanJson.Compat.Json.arr #[shipped[0]!]), some Lung.Native.tools]

def toolSetsLean : List (Option Json) := [none, some (Json.arr shippedLean), some (Json.arr #[shippedLean[0]!]), some (LungSpec.JsonBridge.toLean Lung.Native.tools)]

def oldRetry (e : String) : Bool :=
  let (f, msg) := WireError.classify e
  f.cls == .auth || (f.cls == .invalid && msg.contains "uthorization")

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
      for (tc, tl) in toolSets.zip toolSetsLean do
        for off in [true, false] do
          for s in [true, false] do
            n := n + 1
            bad := bad + (← chk s!"body of {ctx.size} blocks, max {mt}, tools {tc.isSome}, off {off}, stream {s}" (sameJson (newBody "m" mt ctx tc off s) (oldBody "m" mt (ctx.map Lung.ReplyCheck.msgPair) tl off s)))
  -- every tool lung ships is a declaration the library writes: none is left out
  n := n + 1
  bad := bad + (← chk "every shipped tool is declared" ((LungSpec.WireRequest.toolList Lung.Native.parseData (some (LeanJson.Compat.Json.arr shipped))).length == shipped.size))
  -- the order is the library's, fixed: the model, then the messages
  n := n + 1
  bad := bad + (← chk "the members come in the library's order" ((newBody "m" none contexts[1]! none false true).startsWith "{\"model\":\"m\",\"messages\":[{\"role\":\"system\",\"content\":\"sys\"}],\"stream\":true,\"stream_options\":{\"include_usage\":true}}"))
  -- the deliberate differences
  let nt := newBody "m" none contexts[1]! (some (LeanJson.Compat.Json.arr #[LeanJson.Compat.Json.mkObj [("type", "function")], shipped[0]!])) true false
  n := n + 1
  bad := bad + (← chk "a tool entry that is no declaration is left out, the rest declared, tool_choice none" ((nt.splitOn "\"name\":\"python\"").length == 2 && (nt.splitOn "\"tool_choice\":\"none\"").length == 2 && (nt.splitOn "\"type\":\"function\"").length == 2))
  let ne := newBody "m" none contexts[1]! (some (LeanJson.Compat.Json.arr #[])) true false
  n := n + 1
  bad := bad + (← chk "no tools: no tools member and no tool_choice" ((ne.splitOn "tools").length == 1 && (ne.splitOn "tool_choice").length == 1))
  let nc := newBody "m" none #[.asst "" #[]] none false false
  n := n + 1
  bad := bad + (← chk "an assistant turn with no calls and no text is a bare assistant message" (nc == "{\"model\":\"m\",\"messages\":[{\"role\":\"assistant\"}]}"))
  bad := bad + (← chk "the defaults are streaming, no tools" (sameJson (LungSpec.WireRequest.body "m" none contexts[1]!) (oldBody "m" none (contexts[1]!.map Lung.ReplyCheck.msgPair) none false true)))
  for e in errors do
    n := n + 1
    bad := bad + (← chk s!"retry after {repr e}" ((retryBearer e).isSome == oldRetry e))
  bad := bad + (← chk "the url" (chatUrl CopilotLogin.defaultBase == CopilotLogin.defaultBase ++ "/chat/completions"))
  bad := bad + (← chk "the breaker's refusal is not retried" (!(retryBearer (WireError.breakerRefusal "calls per hour")).isSome && (retryBearer (WireError.exchangeRefusal "log in")).isSome))
  if bad == 0 then IO.println s!"chat request check: the library writes {n} request bodies and the spec decides retries as the handler did (the same JSON, the deliberate differences asserted): ok"; return 0
  else return 1

end Lung.ChatRequestCheck
