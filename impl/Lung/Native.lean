import LeanJson.Compat
import LeanJson.Parse
import VbmLlm.OpenAI.Render
import LungSpec.WireReply
import LungSpec.RunLimits
import LungSpec.Actor
import LungSpec.Policy
import LungSpec.Stored
/-! Native tool calling (the provider's own `tools` / `tool_calls`), on top of lung's append-only text context.

The agent's context stays a list of text blocks (spec `Block`). A model reply that makes tool calls is stored as
one assistant block whose text is a small JSON envelope (`encodeAssistant`); each call's result is stored as a
user-role block holding a `lung:tool` envelope (`encodeToolResult`). Both envelopes, and which messages the blocks
become (`render`: every `tool_call` answered by exactly one `tool` message directly after it, an orphaned result as
plain text, a placeholder for a call nobody answered, the rendered prefix stable when the context is extended by a reply)
are the spec (`LungSpec.Stored`, with their theorems). What is left here is the one native tool declaration and the bytes of the reply and the stream (read by the pinned library); the request's
messages are written by the library too (`LungSpec.WireRequest`). -/
open LeanJson.Compat LungSpec

namespace Lung.Native

export LungSpec.Stored (Call encodeAssistant encodeToolResult decodeAssistant decodeToolResult)

/-- The messages of the next request, from the blocks: which messages, in what order, is `LungSpec.Stored.render`; the provider's own JSON around each is the library's
(`LungSpec.WireRequest.message`, the pinned `Request.encodeBytes`). -/
def render (st : Array String) (bs : List Block) : Array LungSpec.Stored.Msg :=
  (LungSpec.Stored.render (fun h => st[h]!) bs).toArray

/-- The one native tool: run Python in the jail. -/
def tools : Json :=
  Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [
    ("name", "python"),
    ("description", "Run Python code in the sandbox and return its stdout, the value of the last expression and any error. Variables persist between calls. Helpers are predefined: read(path, offset=1, limit=None) the whole file as numbered lines; read_many(items) many files and (path, start, end) line ranges in one call, in the order given, a path it cannot read one error line and the rest returned; recall(handle, offset=1, limit=None); write(path, content); edit(path, old, new, replace_all=False); grep(pattern, path='.', glob=None, ignore_case=False, literal=False, context=0); find(glob, path='.'); ls(path='.'); sh(cmd, timeout=None). Read everything one decision needs in one call: never one file per step."),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj [("code", Json.mkObj [("type", "string"), ("description", "The Python code to run")])]),
      ("required", Json.arr #["code"])])])]]

/-! ### Streaming

lung asks providers to stream (`stream: true`): a non-streaming reply can be capped by the provider (Copilot lists `max_non_streaming_output_tokens: 16000` for the Claude models) no matter what we
send, a streamed one is not. The substrate returns the whole event stream; `LungSpec.WireReply` splits it into events, the pinned library (`vbm-llm`, decision 0015) folds them into one typed reply and
the spec reads what lung takes from it. This file moves the bytes: the data of each event goes through the pinned parser. -/

/-- The pinned parser on the data of one event (`LeanJson.parseFast`, proved equal to the RFC 8259 reference in `vbm-json`). -/
def parseData (s : String) : Option LeanJson.Value := (LeanJson.parseFast s.toUTF8).toOption

/-- A streamed reply: split into events, folded, read (`LungSpec.WireReply.ofStream`). -/
def streamReply (raw : String) : Except String LungSpec.WireReply.Reply := LungSpec.WireReply.ofStream parseData raw

/-- A plain JSON answer: parsed, decoded by the library, read (`LungSpec.WireReply.ofPlain`). -/
def plainReply (raw : String) : Except String LungSpec.WireReply.Reply := LungSpec.WireReply.ofPlain parseData raw

/-- What lung takes from the provider's answer: a plain JSON answer or a stream of events (`LungSpec.WireReply.decode`). -/
def decodeReply : String → Except String LungSpec.WireReply.Reply := LungSpec.WireReply.decode plainReply streamReply

/-- What a usage report the library models left out, recovered from its total: the prompt count it reported, its total less that for the completion count (the pair the reply already gives wins). -/
def refold (u : Option VbmLlm.OpenAI.Usage) (c : Option Nat) : Option Nat × Option Nat :=
  match u with
  | none => (none, c)
  | some x => (x.promptTokens, match x.promptTokens, c with | some p, none => x.totalTokens.map (· - p) | _, c => c)

/-- The cost of a reply under the run's weights (`LungSpec.RunLimits.limitsCost`; `WireReply.cost_split`). -/
def weigh (l : LungSpec.RunLimits.Limits) (u : Option VbmLlm.OpenAI.Usage) : Nat := LungSpec.RunLimits.limitsCost l refold u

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
                     r.calls[0]!.args == "{\"code\":\"1+1\"}" && weigh {} r.usage == LungSpec.Policy.weightedCost LungSpec.Policy.cachedPerMilleDefault LungSpec.Policy.outputPerMilleDefault 10 0 4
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
