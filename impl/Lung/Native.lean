import Lean.Data.Json
import LungSpec.Actor
import LungSpec.Policy
/-! Native tool calling (the provider's own `tools` / `tool_calls`), on top of lung's append-only text context.

The agent's context stays a list of text blocks (spec `Block`). A model reply that makes tool calls is stored as
one assistant block whose text is a small JSON envelope (`encodeAssistant`); each call's result is stored as a
user-role block holding a `lung:tool` envelope (`encodeToolResult`). `render` turns the blocks back into the
provider's messages, deterministically (so the cached prefix is stable), and keeps the pairing the providers
insist on: every `tool_call` is answered by exactly one `tool` message that follows it directly, and a result whose
call was elided away becomes plain text instead of an orphaned `tool` message. A call with no result gets a
synthetic one, so a request is always well-formed. -/
open Lean LungSpec

namespace Lung.Native

structure Call where
  id   : String
  name : String
  args : String        -- the arguments exactly as the model sent them (a JSON string)
  deriving Inhabited

def Call.toJson (c : Call) : Json :=
  Json.mkObj [("id", c.id), ("name", c.name), ("args", c.args)]

def Call.ofJson (j : Json) : Option Call := do
  pure ⟨← (← (j.getObjVal? "id").toOption).getStr?.toOption, ← (← (j.getObjVal? "name").toOption).getStr?.toOption,
        ← (← (j.getObjVal? "args").toOption).getStr?.toOption⟩

/-- The stored text of an assistant turn that made calls. -/
def encodeAssistant (content : String) (calls : Array Call) : String :=
  (Json.mkObj [("lung", "asst"), ("content", content), ("calls", Json.arr (calls.map Call.toJson))]).compress

/-- The stored text of one tool result. -/
def encodeToolResult (id content : String) : String :=
  (Json.mkObj [("lung", "tool"), ("id", id), ("content", content)]).compress

def decodeAssistant (text : String) : Option (String × Array Call) := do
  guard (text.startsWith "{\"lung\":\"asst\"" || text.startsWith "{\"calls\"" || text.startsWith "{\"content\"")
  let j ← (Json.parse text).toOption
  guard ((← (j.getObjVal? "lung").toOption.bind (·.getStr?.toOption)) == "asst")
  let content := ((j.getObjVal? "content").toOption.bind (·.getStr?.toOption)).getD ""
  let calls ← ((j.getObjVal? "calls").toOption.bind (·.getArr?.toOption))
  pure (content, calls.filterMap Call.ofJson)

def decodeToolResult (text : String) : Option (String × String) := do
  guard (text.startsWith "{")
  let j ← (Json.parse text).toOption
  guard ((← (j.getObjVal? "lung").toOption.bind (·.getStr?.toOption)) == "tool")
  pure (← (j.getObjVal? "id").toOption.bind (·.getStr?.toOption), ← (j.getObjVal? "content").toOption.bind (·.getStr?.toOption))

/-- The provider message for an assistant turn with calls. -/
def asstMessage (content : String) (calls : Array Call) : Json :=
  Json.mkObj [("role", "assistant"), ("content", if content.isEmpty then Json.null else Json.str content),
    ("tool_calls", Json.arr (calls.map fun c => Json.mkObj [("id", c.id), ("type", "function"),
      ("function", Json.mkObj [("name", c.name), ("arguments", c.args)])]))]

def toolMessage (id content : String) : Json :=
  Json.mkObj [("role", "tool"), ("tool_call_id", id), ("content", content)]

/-- The text of a block, for rendering. -/
private def blockText (st : Array String) : Block → (String × Bool × String)   -- (role, isElided, text)
  | .user _ (.ref h _) => ("user", false, st[h]!)
  | .user _ (.failure k) => ("user", false, s!"[{repr k}]")
  | .assistant (.ref h _) => ("assistant", false, st[h]!)
  | .assistant (.failure k) => ("assistant", false, s!"[{repr k}]")
  | .elided true h => ("user", true, s!"[earlier input elided to save context; handle {h}: call the recall tool with handle {h} to read it]")
  | .elided false h => ("assistant", true, s!"[earlier reply elided to save context; handle {h}: call the recall tool with handle {h} to read it]")

/-- Render blocks to provider messages as `(role, text)` pairs; a role of `@json` carries a whole message
object as its text. Deterministic; keeps every `tool_call` paired with its `tool` message right after it. -/
partial def render (st : Array String) (bs : List Block) : Array (String × String) :=
  go bs #[]
where
  go : List Block → Array (String × String) → Array (String × String)
    | [], acc => acc
    | b :: rest, acc =>
      let (role, _, text) := blockText st b
      if role == "assistant" then
        match decodeAssistant text with
        | some (content, calls) =>
          -- take this turn's results from the blocks that follow (up to the next assistant turn), in call order
          let (results, others) := collect calls rest
          let msgs := #[("@json", (asstMessage content calls).compress)] ++
            (calls.map fun c => ("@json", (toolMessage c.id (results.getD c.id "[no result]")).compress))
          go others (acc ++ msgs)
        | none => go rest (acc.push ("assistant", text))
      else
        match decodeToolResult text with
        | some (_, content) => go rest (acc.push ("user", "[tool result] " ++ content))   -- an orphan: its call is gone
        | none => go rest (acc.push ("user", text))
  /-- Pull the results for `calls` out of the following blocks; the rest keep their order. -/
  collect (calls : Array Call) (rest : List Block) : (Std.HashMap String String) × List Block :=
    let rec loop : List Block → Std.HashMap String String → List Block → (Std.HashMap String String) × List Block
      | [], m, keep => (m, keep.reverse)
      | b :: more, m, keep =>
        let (role, _, text) := blockText st b
        if role == "assistant" then (m, keep.reverse ++ (b :: more))
        else match decodeToolResult text with
          | some (id, content) => if calls.any (·.id == id) then loop more (m.insert id content) keep else loop more m (b :: keep)
          | none => loop more m (b :: keep)
    loop rest {} []

/-- The one native tool: run Python in the jail. -/
def tools : Json :=
  Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [
    ("name", "python"),
    ("description", "Run Python code in the sandbox and return its stdout, the value of the last expression and any error. Variables persist between calls. Helpers are predefined: read(path, offset=1, limit=2000), write(path, content), edit(path, old, new, replace_all=False), grep(pattern, path='.', glob=None, ignore_case=False, literal=False, context=0, limit=100), find(glob, path='.'), ls(path='.'), sh(cmd, timeout=120)."),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj [("code", Json.mkObj [("type", "string"), ("description", "The Python code to run")])]),
      ("required", Json.arr #["code"])])])]]

structure Reply where
  content : String
  calls   : Array Call
  cost    : Nat

/-- Parse a chat-completions reply that may carry tool calls. An answer with neither text nor calls is a failed call. -/
def parseReply (resp : String) : Except String Reply := do
  let j ← Json.parse resp
  let m ← (← (← j.getObjVal? "choices").getArrVal? 0).getObjVal? "message"
  let content := ((m.getObjVal? "content").toOption.bind (·.getStr?.toOption)).getD ""
  let calls : Array Call := match (m.getObjVal? "tool_calls").toOption.bind (·.getArr?.toOption) with
    | none => #[]
    | some a => a.filterMap fun c => do
      let id ← (c.getObjVal? "id").toOption.bind (·.getStr?.toOption)
      let f ← (c.getObjVal? "function").toOption
      let name ← (f.getObjVal? "name").toOption.bind (·.getStr?.toOption)
      -- a tool with no parameters is called with `""` by some providers (found live): that means `{}`
      let args0 := ((f.getObjVal? "arguments").toOption.bind (·.getStr?.toOption)).getD "{}"
      let args := if args0.trimAscii.isEmpty then "{}" else args0
      pure ⟨id, name, args⟩
  if calls.isEmpty && content.trimAscii.isEmpty then throw "empty reply"
  let u := (j.getObjVal? "usage").toOption
  let nat (k : String) : Option Nat := u.bind fun u => (u.getObjVal? k).toOption.bind fun t => t.getNat?.toOption
  let cached := (u.bind fun u => (u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  let cost := match nat "prompt_tokens", nat "completion_tokens" with
    | some p, some c => LungSpec.Policy.weightedCost p cached c
    | _, _ => (nat "total_tokens").getD 0
  pure ⟨content, calls, cost⟩

/-! ### Streaming

lung asks providers to stream (`stream: true`): a non-streaming reply can be capped by the provider (Copilot lists
`max_non_streaming_output_tokens: 16000` for the Claude models) no matter what we send, a streamed one is not. The
substrate returns the whole event stream; `normalize` folds it into the single JSON response a non-streaming call would
have returned, so every parser downstream is unchanged. -/

/-- Fold a server-sent-event stream into one chat-completions response (a response that is already JSON passes through). -/
def normalize (resp : String) : String := Id.run do
  if resp.trimAscii.startsWith "{" then return resp
  let mut content := ""
  let mut calls : Array (Nat × String × String × String) := #[]    -- (index, id, name, arguments)
  let mut finish : Option String := none
  let mut usage : Option Json := none
  let mut err : Option String := none
  let mut served : Option String := none
  for line in resp.splitOn "\n" do
    let l := line.trimAscii.toString
    unless l.startsWith "data:" do continue
    let payload := (l.drop 5).trimAscii.toString
    if payload == "[DONE]" || payload.isEmpty then continue
    let some j := (Json.parse payload).toOption | continue
    if let some e := (j.getObjVal? "error").toOption then err := some e.compress
    if served.isNone then served := (j.getObjVal? "model").toOption.bind (·.getStr?.toOption)
    if let some u := (j.getObjVal? "usage").toOption then
      if u != Json.null then usage := some u
    let some ch := ((j.getObjVal? "choices").toOption.bind (·.getArr?.toOption)).bind (·[0]?) | continue
    if let some fr := (ch.getObjVal? "finish_reason").toOption.bind (·.getStr?.toOption) then finish := some fr
    let some d := (ch.getObjVal? "delta").toOption | continue
    if let some c := (d.getObjVal? "content").toOption.bind (·.getStr?.toOption) then content := content ++ c
    if let some tcs := (d.getObjVal? "tool_calls").toOption.bind (·.getArr?.toOption) then
      for tc in tcs do
        let idx := ((tc.getObjVal? "index").toOption.bind (·.getNat?.toOption)).getD 0
        let id := ((tc.getObjVal? "id").toOption.bind (·.getStr?.toOption)).getD ""
        let f := (tc.getObjVal? "function").toOption
        let name := (f.bind (·.getObjVal? "name" |>.toOption)).bind (·.getStr?.toOption) |>.getD ""
        let args := (f.bind (·.getObjVal? "arguments" |>.toOption)).bind (·.getStr?.toOption) |>.getD ""
        match calls.findIdx? (·.1 == idx) with
        | some i => let (a, b, c, e) := calls[i]!; calls := calls.set! i (a, if b.isEmpty then id else b, c ++ name, e ++ args)
        | none => calls := calls.push (idx, id, name, args)
  if let some e := err then return (Json.mkObj [("stream_error", e)]).compress
  let toolCalls := Json.arr (calls.map fun (_, id, name, args) =>
    Json.mkObj [("id", id), ("type", "function"), ("function", Json.mkObj [("name", name), ("arguments", if args.trimAscii.isEmpty then "{}" else args)])])
  let msg := Json.mkObj ([("role", Json.str "assistant"), ("content", if content.isEmpty then Json.null else Json.str content)] ++
    (if calls.isEmpty then [] else [("tool_calls", toolCalls)]))
  (Json.mkObj ([("choices", Json.arr #[Json.mkObj [("message", msg), ("finish_reason", match finish with | some f => Json.str f | none => Json.null)]])] ++
    (match usage with | some u => [("usage", u)] | none => []) ++
    (match served with | some m => [("model", Json.str m)] | none => []))).compress

/-- The model the provider says it served. -/
def servedModel (resp : String) : Option String := do
  let j ← (Json.parse resp).toOption
  (j.getObjVal? "model").toOption.bind (·.getStr?.toOption)

/-- The provider's finish reason (`length` means the reply was cut off). -/
def finishReason (resp : String) : Option String := do
  let j ← (Json.parse resp).toOption
  let ch ← (← (j.getObjVal? "choices").toOption.bind (·.getArr?.toOption))[0]?
  (ch.getObjVal? "finish_reason").toOption.bind (·.getStr?.toOption)

/-- Offline self-test of the stream folding: split content, a tool call whose arguments arrive in pieces, usage last. -/
def selfTest : IO UInt32 := do
  let sse := String.intercalate "\n\n" [
    "data: {\"choices\":[{\"delta\":{\"content\":\"Hel\"}}]}",
    "data: {\"choices\":[{\"delta\":{\"content\":\"lo\"}}]}",
    ": keep-alive comment",
    "data: {\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"id\":\"call_1\",\"function\":{\"name\":\"python\",\"arguments\":\"{\\\"co\"}}]}}]}",
    "data: {\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"function\":{\"arguments\":\"de\\\":\\\"1+1\\\"}\"}}]}}]}",
    "data: {\"choices\":[{\"delta\":{},\"finish_reason\":\"tool_calls\"}]}",
    "data: {\"choices\":[],\"usage\":{\"prompt_tokens\":10,\"completion_tokens\":4,\"total_tokens\":14}}",
    "data: [DONE]", ""]
  let ok1 ← do
    match parseReply (normalize sse) with
    | .ok r => pure (r.content == "Hello" && r.calls.size == 1 && r.calls[0]!.id == "call_1" && r.calls[0]!.name == "python" &&
                     r.calls[0]!.args == "{\"code\":\"1+1\"}" && r.cost == LungSpec.Policy.weightedCost 10 0 4)
    | .error _ => pure false
  let ok2 := finishReason (normalize sse) == some "tool_calls"
  let cut := "data: {\"choices\":[{\"delta\":{\"content\":\"abc\"},\"finish_reason\":\"length\"}]}\n\ndata: [DONE]\n"
  let ok3 := finishReason (normalize cut) == some "length"
  let plain := "{\"choices\":[{\"message\":{\"content\":\"hi\"}}]}"
  let ok4 := normalize plain == plain
  let ok5 := (normalize "data: {\"error\":{\"message\":\"boom\"}}\n").startsWith "{\"stream_error\""
  -- a parameterless tool call arrives with empty arguments: it means {}
  let emptyArgs := "{\"choices\":[{\"message\":{\"content\":null,\"tool_calls\":[{\"id\":\"c\",\"function\":{\"name\":\"list_asks\",\"arguments\":\"\"}}]}}]}"
  let ok6 := match parseReply emptyArgs with | .ok r => r.calls.size == 1 && r.calls[0]!.args == "{}" | .error _ => false
  let sseEmpty := "data: {\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"id\":\"c\",\"function\":{\"name\":\"list_asks\",\"arguments\":\"\"}}]}}]}\n\ndata: [DONE]\n"
  let ok7 := match parseReply (normalize sseEmpty) with | .ok r => r.calls.size == 1 && r.calls[0]!.args == "{}" | .error _ => false
  let bad := [ok1, ok2, ok3, ok4, ok5, ok6, ok7].filter (!·) |>.length
  IO.println s!"stream folding: {if bad == 0 then "all checks ok" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.Native
