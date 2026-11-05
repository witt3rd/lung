import Lean.Data.Json
import LeanJson.Parse
import VbmLlm.OpenAI.Render
import LungSpec.WireReply
import LungSpec.Actor
import LungSpec.Policy
import LungSpec.Stored
/-! Native tool calling (the provider's own `tools` / `tool_calls`), on top of lung's append-only text context.

The agent's context stays a list of text blocks (spec `Block`). A model reply that makes tool calls is stored as
one assistant block whose text is a small JSON envelope (`encodeAssistant`); each call's result is stored as a
user-role block holding a `lung:tool` envelope (`encodeToolResult`). Both envelopes, and which messages the blocks
become (`render`: every `tool_call` answered by exactly one `tool` message directly after it, an orphaned result as
plain text, a placeholder for a call nobody answered, the rendered prefix stable when the context is extended by a reply)
are the spec (`LungSpec.Stored`, with their theorems). What is left here is the provider's own JSON: the shape of an
`assistant` message with `tool_calls` and of a `tool` message, the reply and the stream. -/
open Lean LungSpec

namespace Lung.Native

export LungSpec.Stored (Call encodeAssistant encodeToolResult decodeAssistant decodeToolResult)

/-- The provider message for an assistant turn with calls. -/
def asstMessage (content : String) (calls : Array Call) : Json :=
  Json.mkObj [("role", "assistant"), ("content", if content.isEmpty then Json.null else Json.str content),
    ("tool_calls", Json.arr (calls.map fun c => Json.mkObj [("id", c.id), ("type", "function"),
      ("function", Json.mkObj [("name", c.name), ("arguments", c.args)])]))]

def toolMessage (id content : String) : Json :=
  Json.mkObj [("role", "tool"), ("tool_call_id", id), ("content", content)]

/-- A message of the next request in the provider's own shape: plain text under its role, or (as `@json`) a whole message object. -/
def msgPair : LungSpec.Stored.Msg → String × String
  | .text role s => (role, s)
  | .asst content calls => ("@json", (asstMessage content calls).compress)
  | .tool id content => ("@json", (toolMessage id content).compress)

/-- Render blocks to provider messages as `(role, text)` pairs; a role of `@json` carries a whole message object as its text. Which messages, in
what order, is `LungSpec.Stored.render`; this only gives each the provider's JSON. -/
def render (st : Array String) (bs : List Block) : Array (String × String) :=
  (LungSpec.Stored.render (fun h => st[h]!) bs).toArray.map msgPair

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
  json    : Json     -- the reply as parsed, once: `servedModel`, `finishReason` and `Llm.parseCache` read it instead of parsing the text again

/-- Read a parsed chat-completions reply that may carry tool calls. An answer with neither text nor calls is a failed call. -/
def parseReply (j : Json) : Except String Reply := do
  let m ← (← (← j.getObjVal? "choices").getArrVal? 0).getObjVal? "message"
  let str (o : Json) (k : String) : Option String := (o.getObjVal? k).toOption.bind (·.getStr?.toOption)
  let content := (str m "content").getD ""
  let calls : Array Call := match (m.getObjVal? "tool_calls").toOption.bind (·.getArr?.toOption) with
    | none => #[]
    | some a => a.filterMap fun c => do
      let id ← str c "id"
      let f ← (c.getObjVal? "function").toOption
      let name ← str f "name"
      -- a tool with no parameters is called with `""` by some providers (found live): that means `{}`
      let args0 := (str f "arguments").getD "{}"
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
  pure ⟨content, calls, cost, j⟩

/-! ### Streaming

lung asks providers to stream (`stream: true`): a non-streaming reply can be capped by the provider (Copilot lists `max_non_streaming_output_tokens: 16000` for the Claude models) no matter what we
send, a streamed one is not. The substrate returns the whole event stream; `LungSpec.WireReply` splits it into events, the pinned library (`vbm-llm`, decision 0015) folds them into one typed reply and
the spec reads what lung takes from it. This file moves the bytes: the data of each event goes through the pinned parser. -/

/-- The pinned parser on the data of one event (`LeanJson.parseFast`, proved equal to the RFC 8259 reference in `vbm-json`). -/
def parseData (s : String) : Option LeanJson.Value := (LeanJson.parseFast s.toUTF8).toOption

/-- A streamed reply: split into events, folded, read (`LungSpec.WireReply.ofStream`). -/
def streamReply (raw : String) : Except String LungSpec.WireReply.Reply := LungSpec.WireReply.ofStream parseData raw

/-- A plain JSON answer, parsed (the old reader; the streams do not come here). -/
def normalize (resp : String) : Except String Json := Json.parse resp

/-- The model the provider says it served. -/
def servedModel (j : Json) : Option String :=
  (j.getObjVal? "model").toOption.bind (·.getStr?.toOption)

/-- The provider's finish reason (`length` means the reply was cut off). -/
def finishReason (j : Json) : Option String := do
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
  let ok1 := match streamReply sse with
    | .ok r => r.content == "Hello" && r.calls.size == 1 && r.calls[0]!.id == "call_1" && r.calls[0]!.name == "python" &&
                     r.calls[0]!.args == "{\"code\":\"1+1\"}" && r.cost == LungSpec.Policy.weightedCost 10 0 4
    | .error _ => false
  let fr (t : String) := (streamReply t).toOption.bind (·.finish)
  let ok2 := fr sse == some "tool_calls"
  let cut := "data: {\"choices\":[{\"delta\":{\"content\":\"abc\"},\"finish_reason\":\"length\"}]}\n\ndata: [DONE]\n\n"
  let ok3 := fr cut == some "length"
  -- a stream that stopped before its finish reason is not a reply; one that stopped after it, before the sentinel, is
  let ok4 := (streamReply "data: {\"choices\":[{\"delta\":{\"content\":\"ab\"}}]}\n\n").toOption.isNone &&
             (streamReply "data: {\"choices\":[{\"delta\":{\"content\":\"ab\"},\"finish_reason\":\"stop\"}]}\n\n").toOption.isSome
  let ok5 := match streamReply "data: {\"error\":{\"message\":\"boom\"}}\n\n" with | .error e => (e.splitOn "boom").length > 1 | .ok _ => false
  -- a parameterless tool call arrives with empty arguments: it means {}
  let sseEmpty := "data: {\"choices\":[{\"delta\":{\"tool_calls\":[{\"index\":0,\"id\":\"c\",\"function\":{\"name\":\"list_asks\",\"arguments\":\"\"}}]}}]}\n\ndata: [DONE]\n\n"
  let ok6 := match streamReply sseEmpty with | .ok r => r.calls.size == 1 && r.calls[0]!.args == "{}" | .error _ => false
  let bad := [ok1, ok2, ok3, ok4, ok5, ok6].filter (!·) |>.length
  IO.println s!"stream folding: {if bad == 0 then "all checks ok" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.Native
