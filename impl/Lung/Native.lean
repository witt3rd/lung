import LeanJson.Compat
import LeanJson.Parse
import VbmLlm.OpenAI.Render
import LungSpec.WireReply
import LungSpec.RunLimits
import LungSpec.Actor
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

end Lung.Native
