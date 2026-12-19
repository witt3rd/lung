module
public import VbmLlm.Sse
meta import VbmLlm.Sse

namespace LungSpec.McpClient
@[expose] public section

/-- Keep the last nonempty dispatched payload. JSON-RPC decoding and ID checking
remain separate. No complete event means no payload, even if a line looks like JSON. -/
def lastPayload (events : List VbmLlm.Event) : String :=
  events.foldl (fun prev e => if e.data.trimAscii.isEmpty then prev else e.data) ""

theorem lastPayload_append (es : List VbmLlm.Event) (e : VbmLlm.Event) :
    lastPayload (es ++ [e]) = if e.data.trimAscii.isEmpty then lastPayload es else e.data := by
  simp [lastPayload]

/-- HTTP MCP returns plain JSON or a stream. Never split data lines independently. -/
def unwrapSseBody (raw : String) : String :=
  let t := raw.trimAscii.toString
  if t.startsWith "{" || t.startsWith "[" then t else lastPayload (VbmLlm.splitEvents raw)

#guard unwrapSseBody "  {}\n" == "{}"
#guard unwrapSseBody "data: {}\n" == ""
#guard unwrapSseBody ":ping\rdata: old\r\rdata: {\r\ndata: }\r\n\r\ndata: cut\n" == "{\n}"

end
end LungSpec.McpClient
