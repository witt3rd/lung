import LeanJson.Compat
import LeanJson.Parse
import VbmLlm.OpenAI.Render
import LungSpec.WireReply
import LungSpec.RunLimits
import LungSpec.Actor
import LungSpec.Stored
import LungSpec.NativeTools
/-! Native tool calling (the provider's own `tools` / `tool_calls`), on top of lung's append-only text context.

The agent's context stays a list of text blocks (spec `Block`). A model reply that makes tool calls is stored as
one assistant block whose text is a small JSON envelope (`encodeAssistant`); each call's result is stored as a
user-role block holding a `lung:tool` envelope (`encodeToolResult`). Both envelopes, and which messages the blocks
become (`render`: every `tool_call` answered by exactly one `tool` message directly after it, an orphaned result as
plain text, a placeholder for a call nobody answered, the rendered prefix stable when the context is extended by a reply)
and the native tool declaration, usage refolding, and weighing (`tools`, `refold`, `weigh`) are the spec (`LungSpec.Stored`,
`LungSpec.NativeTools`, with their theorems). What is left here is the bytes of the reply and the stream (read by the pinned library);
the request's messages are written by the library too (`LungSpec.WireRequest`). -/
open LeanJson.Compat LungSpec

namespace Lung.Native

export LungSpec.Stored (Call encodeAssistant encodeToolResult decodeAssistant decodeToolResult)
export LungSpec.NativeTools (tools refold weigh)

/-- The messages of the next request, from the blocks: which messages, in what order, is `LungSpec.Stored.render`; the provider's own JSON around each is the library's
(`LungSpec.WireRequest.message`, the pinned `Request.encodeBytes`). -/
def render (st : Array String) (bs : List Block) : Array LungSpec.Stored.Msg :=
  (LungSpec.Stored.render (fun h => st[h]!) bs).toArray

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



end Lung.Native
