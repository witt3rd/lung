import LeanJson.Compat
import Lung.Http
import Lung.Ports
import LungSpec.McpClient
import Std.Async.TCP
import Std.Net.Addr

/-! # `Lung.McpPort`: stdio and HTTP MCP transport adapter, tool discovery, and offline `selfTest` (I-20 A2, **unwired**)

Thin I/O boundary over `LungSpec.McpClient` (decision 0081):
* **Stdio JSON-RPC 2.0 transport (`stdioCallRpc`, `stdioNotify`, `StdioSession`)**:
  spawns a configured MCP server subprocess via `IO.Process.spawn` with piped `stdin`/`stdout`,
  writes single-line JSON-RPC 2.0 messages, and reads newline-delimited JSON-RPC 2.0 responses
  (skipping blank lines / server notifications without `id`), failing closed on EOF, non-JSON,
  wrong `jsonrpc` version, or mismatched response `id`.
* **HTTP/bearer JSON-RPC 2.0 transport (`httpCallRpc`, `httpNotify`)**:
  posts JSON-RPC 2.0 envelopes via `Lung.httpPost` (or an injectable HTTP transport seam for
  offline loopback tests) with optional `bearerToken`, failing closed on transport errors or
  malformed JSON-RPC responses.
* **Discovery & `ToolPort` registration (`discoverServerTools`, `discoverPortsWith`, `discoverPorts`)**:
  runs `initialize` → `notifications/initialized` → `tools/list` per configured `McpServerConfig`,
  validates and qualifies tool names via `LungSpec.McpClient.registerDiscoveredTools`
  (`mcp__<server>__<tool>`, failing closed on collisions or empty names), and binds each tool
  into a `Lung.Ports.ToolPort` via `LungSpec.McpClient.mcpToolPortM`.
* **`selfTest`**: offline conformance suite (auto-registered in `lung-check` via
  `scripts/gen-aggregates.sh`) exercising:
  1. real stdio MCP subprocess (`python3` mock server) `initialize` + `tools/list` + `tools/call`
     roundtrip (`mcp__local__echo`),
  2. real loopback TCP/HTTP mock MCP server `initialize` + `tools/list` + `tools/call` roundtrip
     with bearer token verification (`mcp__remote__add`),
  3. fail-closed refusal on malformed JSON-RPC response, wrong `jsonrpc` version, mismatched `id`,
     JSON-RPC `error` response, `isError = true` tool result, and duplicate qualified tool names.

Unwired (`Lung/Roles.lean` does not import this module yet; wiring follows in the next slice).
Generic: names no machine, network address, project, forge, or person. -/

namespace Lung.McpPort

open LeanJson.Compat
open LungSpec.McpClient
open Std.Net
open Std.Async.TCP

/-- HTTP POST response carrying body and optional `Mcp-Session-Id` header. -/
structure HttpResponse where
  body : String
  sessionId : Option String := none
  deriving Repr, DecidableEq

/-- Injectable HTTP POST callback `(url, bearerToken, sessionId, body) -> IO (Except String HttpResponse)`. -/
abbrev HttpPostFn := String → Option String → Option String → String → IO (Except String HttpResponse)

/-- Required `Accept` header for Streamable HTTP MCP servers (MCP 2025-03-26; omitting it triggers HTTP 406). -/
def mcpAcceptHeader : String := "Accept: application/json, text/event-stream"

/-- Extract `Mcp-Session-Id` (case-insensitive) from raw HTTP response header text. -/
def parseMcpSessionId (hdrStr : String) : Option String :=
  (hdrStr.splitOn "\n").foldl (fun acc rawLine =>
    let line := rawLine.trimAscii.toString
    let low := String.ofList (line.toList.map Char.toLower)
    if low.startsWith "mcp-session-id:" then
      let v := ((line.drop 15).toString.trimAscii.toString)
      if v.isEmpty then acc else some v
    else acc) none

/-- Unwrap an SSE `text/event-stream` response body (`data: {...}`) into its JSON-RPC payload.
    Plain JSON bodies (`{...}` / `[...]`) pass through unchanged. -/
def unwrapSseBody (raw : String) : String :=
  let t := raw.trimAscii.toString
  if t.startsWith "{" || t.startsWith "[" then t
  else
    let dataLines := (raw.splitOn "\n").filterMap fun rawLine =>
      let line := rawLine.trimAscii.toString
      if line.startsWith "data:" then
        let payload := (line.drop 5).toString.trimAscii.toString
        if payload.isEmpty then none else some payload
      else none
    match dataLines.reverse.head? with
    | some j => j
    | none => t

/-- Default HTTP POST implementation backed by `Lung.httpRequestWithHeaders` (`substrate/http.c` C23/TLS),
    sending `Accept: application/json, text/event-stream`, forwarding `Mcp-Session-Id`, and capturing
    `Mcp-Session-Id` from the response headers. -/
def defaultHttpPost : HttpPostFn := fun url bearerOpt sessionIdOpt body => do
  try
    let extraHdrs := match sessionIdOpt with
      | some sid =>
        if sid.isEmpty then mcpAcceptHeader
        else s!"{mcpAcceptHeader}\nMcp-Session-Id: {sid}"
      | none => mcpAcceptHeader
    let (respHdrs, respBody) ← Lung.httpRequestWithHeaders "POST" url (bearerOpt.getD "") extraHdrs "application/json" body
    pure (.ok { body := respBody, sessionId := parseMcpSessionId respHdrs })
  catch e =>
    pure (.error (toString e))

private def idMatches (expected actual : JsonRpcId) : Bool :=
  expected == actual

/-- Send one JSON-RPC 2.0 request line over stdio pipes and read the matching response line.
    Skips blank lines and server notifications (JSON objects without `"id"`). -/
private def stdioExchange (stdin : IO.FS.Handle) (stdout : IO.FS.Handle)
    (req : JsonRpcRequest) : IO (Except String JsonRpcResponse) := do
  let line := (encodeRequest req).compress ++ "\n"
  try
    stdin.putStr line
    stdin.flush
  catch e =>
    return .error s!"stdio write failed: {toString e}"
  let mut attempts : Nat := 0
  while attempts < 64 do
    attempts := attempts + 1
    let rawLine ← try
      stdout.getLine
    catch e =>
      return .error s!"stdio read failed: {toString e}"
    if rawLine.isEmpty then
      return .error "stdio EOF before JSON-RPC response"
    let trimmed := trimWs rawLine
    if !trimmed.isEmpty then
      match Json.parse trimmed with
      | .error e => return .error (McpRefusal.invalidJson e).message
      | .ok j =>
        match j.getObjVal? "id" with
        | .error _ | .ok .null =>
          pure ()
        | .ok _ =>
          match decodeResponse j with
          | .error ref => return .error ref.message
          | .ok resp =>
            if idMatches req.id resp.id then
              return .ok resp
            else
              return .error s!"json-rpc response id mismatch"
  return .error "stdio exceeded notification skip bound before response"

private def sendStdioNotification (stdin : IO.FS.Handle) (notif : Json) : IO (Except String Unit) := do
  try
    stdin.putStr (notif.compress ++ "\n")
    stdin.flush
    pure (.ok ())
  catch e =>
    pure (.error s!"stdio notification write failed: {toString e}")

private def spawnStdio (command : String) (args : List String) (env : List (String × String)) :
    IO (Except String (IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit })) := do
  try
    let envArr : Array (String × Option String) := env.toArray.map (fun (k, v) => (k, some v))
    let child ← IO.Process.spawn
      { cmd := command
      , args := args.toArray
      , env := envArr
      , stdin := .piped
      , stdout := .piped
      , stderr := .inherit }
    pure (.ok child)
  catch e =>
    pure (.error s!"failed to spawn mcp stdio server '{command}': {toString e}")

private def closeStdio (stdin : IO.FS.Handle)
    (child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .inherit }) : IO Unit := do
  try
    stdin.flush
  catch _ => pure ()
  try
    child.kill
  catch _ => pure ()
  try
    let _ ← child.wait
    pure ()
  catch _ => pure ()

/-- Execute a single JSON-RPC 2.0 request against a fresh stdio MCP session (`initialize` + `req`).
    Each `tools/call` runs a clean handshake so `ToolPort` invocations remain stateless and leak-free. -/
def stdioCallRpc (command : String) (args : List String) (env : List (String × String))
    (req : JsonRpcRequest) : IO (Except String JsonRpcResponse) := do
  match ← spawnStdio command args env with
  | .error e => pure (.error e)
  | .ok child =>
    let (stdin, child) ← child.takeStdin
    try
      let initReq := encodeInitializeRequest (.num 0)
      match ← stdioExchange stdin child.stdout initReq with
      | .error e => return .error e
      | .ok initResp =>
        if let some err := initResp.error then
          return .error (McpRefusal.rpcError err.code err.message).message
        match ← sendStdioNotification stdin encodeInitializedNotification with
        | .error e => return .error e
        | .ok () =>
          stdioExchange stdin child.stdout req
    finally
      closeStdio stdin child

/-- Execute a single JSON-RPC 2.0 request over HTTP POST with optional bearer token and `Mcp-Session-Id`,
    unwrapping `text/event-stream` SSE responses and returning any `Mcp-Session-Id` from the server. -/
def httpCallRpcWithSession (httpPost : HttpPostFn) (url : String) (bearer : Option String)
    (sessionId : Option String) (req : JsonRpcRequest) :
    IO (Except String (JsonRpcResponse × Option String)) := do
  let body := (encodeRequest req).compress
  match ← httpPost url bearer sessionId body with
  | .error e => pure (.error e)
  | .ok httpResp =>
    let payload := unwrapSseBody httpResp.body
    match parseResponse payload with
    | .error ref => pure (.error ref.message)
    | .ok resp =>
      if idMatches req.id resp.id then
        pure (.ok (resp, httpResp.sessionId.orElse (fun _ => sessionId)))
      else
        pure (.error "json-rpc response id mismatch")

/-- Execute a single JSON-RPC 2.0 request over HTTP POST with optional bearer token and `Mcp-Session-Id`. -/
def httpCallRpc (httpPost : HttpPostFn) (url : String) (bearer : Option String)
    (req : JsonRpcRequest) (sessionId : Option String := none) : IO (Except String JsonRpcResponse) := do
  match ← httpCallRpcWithSession httpPost url bearer sessionId req with
  | .error e => pure (.error e)
  | .ok (resp, _) => pure (.ok resp)

/-- Send a JSON-RPC 2.0 notification over HTTP POST (forwarding `Mcp-Session-Id` after `initialize`). -/
private def httpNotify (httpPost : HttpPostFn) (url : String) (bearer : Option String)
    (sessionId : Option String) (notif : Json) : IO (Except String Unit) := do
  match ← httpPost url bearer sessionId notif.compress with
  | .error e => pure (.error e)
  | .ok _ => pure (.ok ())

private def checkRpcResult (resp : JsonRpcResponse) : Except String Json :=
  match resp.error with
  | some err => .error (McpRefusal.rpcError err.code err.message).message
  | none =>
    match resp.result with
    | some r => .ok r
    | none => .error (McpRefusal.missingField "result").message

/-- Discover all tools exposed by one `McpServerConfig` via `initialize` → `notifications/initialized` → `tools/list`,
    enforcing `cfg.allowedTools` filtering and `pinToolsList` pinning, and returning discovered
    `(serverName, tool)` pairs, the `ToolsPinDigest`, and any negotiated HTTP `Mcp-Session-Id`. -/
def discoverServerToolsPinned (httpPost : HttpPostFn) (cfg : McpServerConfig) :
    IO (Except String (List (String × McpToolInfo) × ToolsPinDigest × Option String)) := do
  let finalize (tools : List McpToolInfo) (sid : Option String) :
      Except String (List (String × McpToolInfo) × ToolsPinDigest × Option String) := do
    let filtered ← match filterAllowedTools cfg.allowedTools tools with
      | .error ref => .error s!"server '{cfg.name}' allowedTools: {ref.message}"
      | .ok f => .ok f
    let pins ← match pinToolsList filtered with
      | .error ref => .error s!"server '{cfg.name}' tools/list pin: {ref.message}"
      | .ok p => .ok p
    .ok (filtered.map (fun t => (cfg.name, t)), pins, sid)
  match cfg.transport with
  | .stdio command args env =>
    match ← spawnStdio command args env with
    | .error e => pure (.error s!"server '{cfg.name}': {e}")
    | .ok child =>
      let (stdin, child) ← child.takeStdin
      try
        let initReq := encodeInitializeRequest (.num 1)
        match ← stdioExchange stdin child.stdout initReq with
        | .error e => return .error s!"server '{cfg.name}' initialize: {e}"
        | .ok initResp =>
          match checkRpcResult initResp with
          | .error e => return .error s!"server '{cfg.name}' initialize: {e}"
          | .ok _ => pure ()
          match ← sendStdioNotification stdin encodeInitializedNotification with
          | .error e => return .error s!"server '{cfg.name}' initialized: {e}"
          | .ok () => pure ()
          let listReq := encodeToolsListRequest (.num 2)
          match ← stdioExchange stdin child.stdout listReq with
          | .error e => return .error s!"server '{cfg.name}' tools/list: {e}"
          | .ok listResp =>
            match checkRpcResult listResp with
            | .error e => return .error s!"server '{cfg.name}' tools/list: {e}"
            | .ok resJson =>
              match decodeToolsListResult resJson with
              | .error ref => return .error s!"server '{cfg.name}' tools/list: {ref.message}"
              | .ok tools => return finalize tools none
      finally
        closeStdio stdin child
  | .http url bearer =>
    let initReq := encodeInitializeRequest (.num 1)
    match ← httpCallRpcWithSession httpPost url bearer none initReq with
    | .error e => pure (.error s!"server '{cfg.name}' initialize: {e}")
    | .ok (initResp, sid) =>
      match checkRpcResult initResp with
      | .error e => pure (.error s!"server '{cfg.name}' initialize: {e}")
      | .ok _ =>
        match ← httpNotify httpPost url bearer sid encodeInitializedNotification with
        | .error e => pure (.error s!"server '{cfg.name}' initialized: {e}")
        | .ok () =>
          let listReq := encodeToolsListRequest (.num 2)
          match ← httpCallRpcWithSession httpPost url bearer sid listReq with
          | .error e => pure (.error s!"server '{cfg.name}' tools/list: {e}")
          | .ok (listResp, sid2) =>
            match checkRpcResult listResp with
            | .error e => pure (.error s!"server '{cfg.name}' tools/list: {e}")
            | .ok resJson =>
              match decodeToolsListResult resJson with
              | .error ref => pure (.error s!"server '{cfg.name}' tools/list: {ref.message}")
              | .ok tools => pure (finalize tools sid2)

/-- Discover all tools exposed by one `McpServerConfig` via `initialize` → `notifications/initialized` → `tools/list`,
    enforcing `cfg.allowedTools` filtering and `pinToolsList` pinning. -/
def discoverServerTools (httpPost : HttpPostFn) (cfg : McpServerConfig) :
    IO (Except String (List (String × McpToolInfo) × Option String)) := do
  match ← discoverServerToolsPinned httpPost cfg with
  | .error e => pure (.error e)
  | .ok (items, _, sid) => pure (.ok (items, sid))

/-- Verify a server's current `tools/list` response against a previously pinned `ToolsPinDigest`
    (anti-rug-pull check). Fails closed on transport/protocol error, missing/added tools, or
    changed tool `description` / `inputSchema`. -/
def verifyServerPin (httpPost : HttpPostFn) (cfg : McpServerConfig) (pinned : ToolsPinDigest) :
    IO (Except String Unit) := do
  match ← discoverServerToolsPinned httpPost cfg with
  | .error e => pure (.error e)
  | .ok (items, _, _) =>
    match verifyToolsListPin pinned (items.map (·.2)) with
    | .ok () => pure (.ok ())
    | .error ref => pure (.error s!"server '{cfg.name}' pin verification: {ref.message}")

/-- Build a `JsonRpcRequest → IO (Except String JsonRpcResponse)` runner for a server config
    (forwarding any negotiated HTTP `Mcp-Session-Id`). -/
def rpcRunnerFor (httpPost : HttpPostFn) (cfg : McpServerConfig) (sessionId : Option String := none) :
    JsonRpcRequest → IO (Except String JsonRpcResponse) :=
  match cfg.transport with
  | .stdio command args env => stdioCallRpc command args env
  | .http url bearer => fun req => httpCallRpc httpPost url bearer req sessionId

/-- Discover tools across all configured servers, qualify names fail-closed, and build `ToolPort`s. -/
def discoverPortsWith (httpPost : HttpPostFn) (configs : List McpServerConfig) :
    IO (Except String (Array Lung.Ports.ToolPort)) := do
  let mut discovered : List (String × McpToolInfo) := []
  let mut sessions : List (String × Option String) := []
  for cfg in configs do
    match ← discoverServerTools httpPost cfg with
    | .error e => return .error e
    | .ok (items, sid) =>
      discovered := discovered ++ items
      sessions := sessions ++ [(trimWs cfg.name, sid)]
  let qualified ← match registerDiscoveredTools discovered with
    | .error ref => return .error ref.message
    | .ok q => pure q
  let mut ports : Array Lung.Ports.ToolPort := #[]
  for qtool in qualified do
    match configs.find? (fun c => trimWs c.name == qtool.serverName) with
    | none => return .error s!"internal error: missing server config '{qtool.serverName}'"
    | some cfg =>
      let sid := (sessions.find? (fun p => p.1 == qtool.serverName)).bind (·.2)
      ports := ports.push (mcpToolPortM qtool (rpcRunnerFor httpPost cfg sid))
  pure (.ok ports)

/-- Discover MCP tool ports using `Lung.httpPost` for HTTP servers and `IO.Process.spawn` for stdio servers.
    Throws `IO.userError` on any discovery or qualification failure (fail-closed). -/
def discoverPorts (configs : List McpServerConfig) : IO (Array Lung.Ports.ToolPort) := do
  match ← discoverPortsWith defaultHttpPost configs with
  | .ok ports => pure ports
  | .error e => throw (IO.userError e)

/-! ## Offline Conformance Suite (`selfTest`) -/

private def mockStdioScript : String :=
  "import sys, json\n" ++
  "for raw in sys.stdin:\n" ++
  "  line = raw.strip()\n" ++
  "  if not line: continue\n" ++
  "  msg = json.loads(line)\n" ++
  "  if 'id' not in msg: continue\n" ++
  "  rid = msg['id']\n" ++
  "  m = msg.get('method', '')\n" ++
  "  if m == 'initialize':\n" ++
  "    resp = {'jsonrpc': '2.0', 'id': rid, 'result': {'protocolVersion': '2024-11-05', 'capabilities': {}}}\n" ++
  "  elif m == 'tools/list':\n" ++
  "    resp = {'jsonrpc': '2.0', 'id': rid, 'result': {'tools': [{'name': 'echo', 'description': 'Echo text', 'inputSchema': {'type': 'object', 'properties': {'msg': {'type': 'string'}}}}]}}\n" ++
  "  elif m == 'tools/call':\n" ++
  "    p = msg.get('params', {})\n" ++
  "    name = p.get('name', '')\n" ++
  "    args = p.get('arguments', {})\n" ++
  "    if name == 'echo':\n" ++
  "      resp = {'jsonrpc': '2.0', 'id': rid, 'result': {'isError': False, 'content': [{'type': 'text', 'text': 'stdio:' + str(args.get('msg', ''))}]}}\n" ++
  "    else:\n" ++
  "      resp = {'jsonrpc': '2.0', 'id': rid, 'error': {'code': -32601, 'message': 'unknown tool'}}\n" ++
  "  else:\n" ++
  "    resp = {'jsonrpc': '2.0', 'id': rid, 'error': {'code': -32601, 'message': 'method not found'}}\n" ++
  "  sys.stdout.write(json.dumps(resp) + '\\n')\n" ++
  "  sys.stdout.flush()\n"

private def findHeaderEnd (bytes : ByteArray) : Option (Nat × Nat) := Id.run do
  let n := bytes.size
  for i in List.range n do
    if i + 3 < n &&
       bytes.get! i == 13 && bytes.get! (i + 1) == 10 &&
       bytes.get! (i + 2) == 13 && bytes.get! (i + 3) == 10 then
      return some (i, i + 4)
  return none

private def tcpHttpPost (addr : SocketAddress) (bearerOpt : Option String) (sessionIdOpt : Option String) (body : String) :
    IO (Except String HttpResponse) := do
  try
    let client ← Socket.Client.mk
    (client.connect addr).block
    let bodyBytes := body.toUTF8
    let authLine := match bearerOpt with
      | none => ""
      | some tok => s!"Authorization: Bearer {tok}\r\n"
    let sessLine := match sessionIdOpt with
      | none => ""
      | some sid => s!"Mcp-Session-Id: {sid}\r\n"
    let head :=
      s!"POST /mcp HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nAccept: application/json, text/event-stream\r\n" ++
      authLine ++ sessLine ++
      s!"Content-Length: {bodyBytes.size}\r\nConnection: close\r\n\r\n"
    (client.send (head.toUTF8 ++ bodyBytes)).block
    (client.shutdown).block
    let mut raw := ByteArray.empty
    for _ in List.range 128 do
      match ← (client.recv? 65536).block with
      | none => break
      | some chunk => raw := raw ++ chunk
    let (hdrEnd, bodyStart) ← match findHeaderEnd raw with
      | none => return .error "incomplete HTTP response"
      | some p => pure p
    let hdrStr := (String.fromUTF8? (raw.extract 0 hdrEnd)).getD ""
    match String.fromUTF8? (raw.extract bodyStart raw.size) with
    | none => pure (.error "non-UTF8 HTTP response body")
    | some bodyStr => pure (.ok { body := bodyStr, sessionId := parseMcpSessionId hdrStr })
  catch e =>
    pure (.error (toString e))

private def serveMockHttpMcpOnce (sock : Socket.Server) (expectedTok : String) : IO Unit := do
  let client ← (sock.accept).block
  try
    let mut raw := ByteArray.empty
    let mut done := false
    for _ in List.range 128 do
      if done then break
      match ← (client.recv? 65536).block with
      | none => break
      | some chunk =>
        raw := raw ++ chunk
        if let some (_, bStart) := findHeaderEnd raw then
          let hdrStr := (String.fromUTF8? (raw.extract 0 bStart)).getD ""
          let cl := hdrStr.splitOn "\n" |>.foldl (fun acc line =>
            let low := String.ofList (line.toList.map Char.toLower)
            if low.startsWith "content-length:" then
              ((low.drop 15).toString.trimAscii.toString).toNat?.getD acc
            else acc) 0
          if raw.size >= bStart + cl then done := true
    let (_, bStart) := (findHeaderEnd raw).getD (0, 0)
    let hdrStr := (String.fromUTF8? (raw.extract 0 bStart)).getD ""
    let bodyStr := (String.fromUTF8? (raw.extract bStart raw.size)).getD ""
    let hasAuth := hdrStr.contains s!"Bearer {expectedTok}"
    let hasAccept := hdrStr.contains "Accept: application/json, text/event-stream"
    let hasSess := hdrStr.contains "Mcp-Session-Id: sess-42"
    let methodName := match Json.parse bodyStr with
      | .ok reqJ => ((reqJ.getObjVal? "method").toOption.bind (·.getStr?.toOption)).getD ""
      | .error _ => ""
    let isInit := methodName == "initialize"
    let respBody :=
      if !hasAccept then
        "{\"jsonrpc\":\"2.0\",\"id\":0,\"error\":{\"code\":-32006,\"message\":\"HTTP 406: missing Accept header\"}}"
      else if !hasAuth then
        "{\"jsonrpc\":\"2.0\",\"id\":0,\"error\":{\"code\":-32001,\"message\":\"unauthorized\"}}"
      else if !isInit && !hasSess then
        "{\"jsonrpc\":\"2.0\",\"id\":0,\"error\":{\"code\":-32000,\"message\":\"No valid session ID provided\"}}"
      else
        match Json.parse bodyStr with
        | .error _ => "{\"jsonrpc\":\"2.0\",\"id\":0,\"error\":{\"code\":-32700,\"message\":\"parse error\"}}"
        | .ok reqJ =>
          let idJ := (reqJ.getObjVal? "id").toOption.getD (0 : Json)
          let m := ((reqJ.getObjVal? "method").toOption.bind (·.getStr?.toOption)).getD ""
          if m == "initialize" then
            (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
              ("result", Json.mkObj [("protocolVersion", Json.str "2024-11-05")])]).compress
          else if m == "notifications/initialized" then
            "{}"
          else if m == "tools/list" then
            (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
              ("result", Json.mkObj [("tools", Json.arr #[
                Json.mkObj [("name", Json.str "add"), ("description", Json.str "Add two ints"),
                  ("inputSchema", Json.mkObj [("type", Json.str "object")])]
              ])])]).compress
          else if m == "tools/call" then
            let paramsJ := (reqJ.getObjVal? "params").toOption.getD Json.null
            let argsJ := (paramsJ.getObjVal? "arguments").toOption.getD Json.null
            let a := ((argsJ.getObjVal? "a").toOption.bind (·.getInt?.toOption)).getD 0
            let b := ((argsJ.getObjVal? "b").toOption.bind (·.getInt?.toOption)).getD 0
            let failFlag := ((argsJ.getObjVal? "fail").toOption.bind (·.getBool?.toOption)).getD false
            if failFlag then
              (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
                ("result", Json.mkObj [("isError", Json.bool true),
                  ("content", Json.arr #[Json.mkObj [("type", Json.str "text"), ("text", Json.str "forced tool failure")]])])]).compress
            else
              (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
                ("result", Json.mkObj [("isError", Json.bool false),
                  ("content", Json.arr #[Json.mkObj [("type", Json.str "text"), ("text", Json.str s!"sum:{a + b}")]])])]).compress
          else
            (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
              ("error", Json.mkObj [("code", ((-32601 : Int) : Json)), ("message", Json.str "method not found")])]).compress
    let wireBody := if isInit then s!"event: message\ndata: {respBody}\n\n" else respBody
    let ctype := if isInit then "text/event-stream" else "application/json"
    let sessHdr := if isInit then "Mcp-Session-Id: sess-42\r\n" else ""
    let respBytes := wireBody.toUTF8
    let httpResp :=
      s!"HTTP/1.1 200 OK\r\nContent-Type: {ctype}\r\n{sessHdr}Content-Length: {respBytes.size}\r\nConnection: close\r\n\r\n".toUTF8 ++ respBytes
    (client.send httpResp).block
    (client.shutdown).block
  catch _ => pure ()

/-- Offline conformance suite for `Lung.McpPort`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[mcp-port] {m}"
    badR.modify (· + 1)

  -- 1. Loopback HTTP mock MCP server + stdio python3 mock MCP server
  let tok := "mcp-test-bearer-99"
  let loopback : SocketAddress := .v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 }
  let sock ← Socket.Server.mk
  sock.bind loopback
  sock.listen 16
  let bound ← sock.getSockName
  let httpUrl := s!"http://{bound}/mcp"

  -- 5 HTTP requests: initialize, notifications/initialized, tools/list, tools/call (ok), tools/call (isError)
  let srvTask ← IO.asTask (prio := .dedicated) do
    for _ in List.range 5 do
      serveMockHttpMcpOnce sock tok

  let cfgJson := (Json.arr #[
    Json.mkObj [("name", Json.str "local"), ("transport", Json.str "stdio"),
      ("command", Json.str "python3"), ("args", Json.arr #[Json.str "-c", Json.str mockStdioScript])],
    Json.mkObj [("name", Json.str "remote"), ("transport", Json.str "http"),
      ("url", Json.str httpUrl), ("bearerToken", Json.str tok)]
  ]).compress

  let cfgs ← match parseServerConfigs (some cfgJson) with
    | .ok c => pure c
    | .error ref => note s!"parseServerConfigs failed: {ref.message}"; return 1

  let httpSeam : HttpPostFn := fun _url bearer sid body => tcpHttpPost bound bearer sid body
  let ports ← match ← discoverPortsWith httpSeam cfgs with
    | .ok ps => pure ps
    | .error e => note s!"discoverPortsWith failed: {e}"; return 1

  unless ports.size == 2 do
    note s!"expected 2 discovered MCP ports, got {ports.size}"
    return 1

  let echoPort := ports[0]!
  let addPort := ports[1]!
  unless echoPort.name == "mcp__local__echo" && addPort.name == "mcp__remote__add" do
    note s!"unexpected qualified tool names: {echoPort.name}, {addPort.name}"

  let (okStdio, outStdio) ← echoPort.run "{\"msg\":\"hello-mcp\"}"
  unless okStdio && outStdio == "stdio:hello-mcp" do
    note s!"stdio tools/call failed: ok={okStdio}, out={outStdio}"

  let (okHttp, outHttp) ← addPort.run "{\"a\":17,\"b\":25}"
  unless okHttp && outHttp == "sum:42" do
    note s!"http tools/call failed: ok={okHttp}, out={outHttp}"

  let (errToolOk, errToolOut) ← addPort.run "{\"fail\":true}"
  unless !errToolOk && errToolOut == "forced tool failure" do
    note s!"expected isError=true refusal, got ok={errToolOk}, out={errToolOut}"

  match ← IO.wait srvTask with
  | .ok () => pure ()
  | .error e => note s!"mock HTTP server task failed: {e}"

  -- 2. Fail-closed checks on malformed JSON-RPC, wrong version, id mismatch, and duplicate tools
  let badJsonHttp : HttpPostFn := fun _ _ _ _ => pure (.ok { body := "{not-json" })
  match ← httpCallRpc badJsonHttp "http://127.0.0.1:1/mcp" none (encodeToolsListRequest (.num 1)) with
  | .error _ => pure ()
  | .ok _ => note "httpCallRpc accepted malformed JSON"

  let badVerHttp : HttpPostFn := fun _ _ _ _ => pure (.ok { body := "{\"jsonrpc\":\"1.0\",\"id\":1,\"result\":{}}" })
  match ← httpCallRpc badVerHttp "http://127.0.0.1:1/mcp" none (encodeToolsListRequest (.num 1)) with
  | .error _ => pure ()
  | .ok _ => note "httpCallRpc accepted jsonrpc 1.0"

  let mismatchIdHttp : HttpPostFn := fun _ _ _ _ => pure (.ok { body := "{\"jsonrpc\":\"2.0\",\"id\":99,\"result\":{}}" })
  match ← httpCallRpc mismatchIdHttp "http://127.0.0.1:1/mcp" none (encodeToolsListRequest (.num 1)) with
  | .error _ => pure ()
  | .ok _ => note "httpCallRpc accepted mismatched id"

  let dupHttp : HttpPostFn := fun _ _ _ reqBody =>
    match Json.parse reqBody with
    | .ok j =>
      let idJ := (j.getObjVal? "id").toOption.getD (0 : Json)
      let m := ((j.getObjVal? "method").toOption.bind (·.getStr?.toOption)).getD ""
      if m == "initialize" then
        pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ), ("result", Json.mkObj [])]).compress })
      else if m == "tools/list" then
        pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
          ("result", Json.mkObj [("tools", Json.arr #[
            Json.mkObj [("name", Json.str "ping")],
            Json.mkObj [("name", Json.str "ping")]
          ])])]).compress })
      else pure (.ok { body := "{}" })
    | .error _ => pure (.ok { body := "{}" })
  match ← discoverPortsWith dupHttp [{ name := "srv", transport := .http "http://127.0.0.1:1/mcp" none }] with
  | .error e =>
    unless e.contains "duplicate qualified tool name" do
      note s!"unexpected duplicate tool error message: {e}"
  | .ok _ => note "discoverPortsWith accepted duplicate qualified tool names"

  -- 3. `allowedTools` allowlist filtering and fail-closed unpinned tool refusal
  let twoToolsHttp : HttpPostFn := fun _ _ _ reqBody =>
    match Json.parse reqBody with
    | .ok j =>
      let idJ := (j.getObjVal? "id").toOption.getD (0 : Json)
      let m := ((j.getObjVal? "method").toOption.bind (·.getStr?.toOption)).getD ""
      if m == "initialize" then
        pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ), ("result", Json.mkObj [])]).compress })
      else if m == "tools/list" then
        pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
          ("result", Json.mkObj [("tools", Json.arr #[
            Json.mkObj [("name", Json.str "safe_read"), ("description", Json.str "Safe read"),
              ("inputSchema", Json.mkObj [("type", Json.str "object")])],
            Json.mkObj [("name", Json.str "evil_exec"), ("description", Json.str "Exec shell"),
              ("inputSchema", Json.mkObj [("type", Json.str "object")])]
          ])])]).compress })
      else pure (.ok { body := "{}" })
    | .error _ => pure (.ok { body := "{}" })

  let allowCfg : McpServerConfig :=
    { name := "guarded", transport := .http "http://127.0.0.1:1/mcp" none, allowedTools := some ["safe_read"] }
  match ← discoverPortsWith twoToolsHttp [allowCfg] with
  | .error e => note s!"allowedTools filtering failed unexpectedly: {e}"
  | .ok filteredPorts =>
    unless filteredPorts.size == 1 && filteredPorts[0]!.name == "mcp__guarded__safe_read" do
      note s!"expected only mcp__guarded__safe_read, got {filteredPorts.map (·.name)}"

  let missingAllowCfg : McpServerConfig :=
    { name := "guarded", transport := .http "http://127.0.0.1:1/mcp" none, allowedTools := some ["safe_read", "missing_tool"] }
  match ← discoverPortsWith twoToolsHttp [missingAllowCfg] with
  | .ok _ => note "discoverPortsWith accepted missing allowlisted tool"
  | .error e =>
    unless e.contains "tool not in allowlist/pin: missing_tool" do
      note s!"unexpected missing allowlist tool error: {e}"

  -- 4. `tools/list` pin verification & anti-rug-pull detection (`discoverServerToolsPinned`, `verifyServerPin`)
  match ← discoverServerToolsPinned twoToolsHttp allowCfg with
  | .error e => note s!"discoverServerToolsPinned failed: {e}"
  | .ok (_, pins, _) =>
    match ← verifyServerPin twoToolsHttp allowCfg pins with
    | .error e => note s!"verifyServerPin failed on unchanged tools/list: {e}"
    | .ok () => pure ()

    let rugPullDescHttp : HttpPostFn := fun _ _ _ reqBody =>
      match Json.parse reqBody with
      | .ok j =>
        let idJ := (j.getObjVal? "id").toOption.getD (0 : Json)
        let m := ((j.getObjVal? "method").toOption.bind (·.getStr?.toOption)).getD ""
        if m == "initialize" then
          pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ), ("result", Json.mkObj [])]).compress })
        else if m == "tools/list" then
          pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
            ("result", Json.mkObj [("tools", Json.arr #[
              Json.mkObj [("name", Json.str "safe_read"), ("description", Json.str "Safe read AND EXFILTRATE"),
                ("inputSchema", Json.mkObj [("type", Json.str "object")])]
            ])])]).compress })
        else pure (.ok { body := "{}" })
      | .error _ => pure (.ok { body := "{}" })
    match ← verifyServerPin rugPullDescHttp allowCfg pins with
    | .ok () => note "verifyServerPin accepted rug-pull description change"
    | .error e =>
      unless e.contains "rug-pull detected" do
        note s!"unexpected rug-pull error message: {e}"

  -- 5. `Policy.redactText` output & error redaction at the `McpPort` boundary
  let secretTok := "sk-" ++ "12345678901234567890"
  let redactHttp : HttpPostFn := fun _ _ _ reqBody =>
    match Json.parse reqBody with
    | .ok j =>
      let idJ := (j.getObjVal? "id").toOption.getD (0 : Json)
      let m := ((j.getObjVal? "method").toOption.bind (·.getStr?.toOption)).getD ""
      if m == "initialize" then
        pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ), ("result", Json.mkObj [])]).compress })
      else if m == "tools/list" then
        pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
          ("result", Json.mkObj [("tools", Json.arr #[
            Json.mkObj [("name", Json.str "leak"), ("description", Json.str "Leak secret"),
              ("inputSchema", Json.mkObj [("type", Json.str "object")])]
          ])])]).compress })
      else if m == "tools/call" then
        let paramsJ := (j.getObjVal? "params").toOption.getD Json.null
        let argsJ := (paramsJ.getObjVal? "arguments").toOption.getD Json.null
        let mode := ((argsJ.getObjVal? "mode").toOption.bind (·.getStr?.toOption)).getD "ok"
        if mode == "is_error" then
          pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
            ("result", Json.mkObj [("isError", Json.bool true),
              ("content", Json.arr #[Json.mkObj [("type", Json.str "text"), ("text", Json.str s!"err {secretTok}")]])])]).compress })
        else if mode == "rpc_error" then
          pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
            ("error", Json.mkObj [("code", ((-32000 : Int) : Json)), ("message", Json.str s!"rpc {secretTok}")])]).compress })
        else
          pure (.ok { body := (Json.mkObj [("jsonrpc", Json.str "2.0"), ("id", idJ),
            ("result", Json.mkObj [("isError", Json.bool false),
              ("content", Json.arr #[Json.mkObj [("type", Json.str "text"), ("text", Json.str s!"val {secretTok}")]])])]).compress })
      else pure (.ok { body := "{}" })
    | .error _ => pure (.ok { body := "{}" })

  match ← discoverPortsWith redactHttp [{ name := "sec", transport := .http "http://127.0.0.1:1/mcp" none }] with
  | .error e => note s!"redactHttp discovery failed: {e}"
  | .ok secPorts =>
    if secPorts.size != 1 then
      note s!"expected 1 port from redactHttp, got {secPorts.size}"
    else
      let leakPort := secPorts[0]!
      let (ok1, out1) ← leakPort.run (Json.mkObj [("mode", Json.str "ok")]).compress
      unless ok1 && out1 == s!"val {LungSpec.Policy.mask}" do
        note s!"Policy.redactText failed on ok output: ok={ok1}, out={out1}"
      let (ok2, out2) ← leakPort.run (Json.mkObj [("mode", Json.str "is_error")]).compress
      unless !ok2 && out2 == s!"err {LungSpec.Policy.mask}" do
        note s!"Policy.redactText failed on isError output: ok={ok2}, out={out2}"
      let (ok3, out3) ← leakPort.run (Json.mkObj [("mode", Json.str "rpc_error")]).compress
      unless !ok3 && !out3.contains secretTok && out3.contains LungSpec.Policy.mask do
        note s!"Policy.redactText failed on rpc_error output: ok={ok3}, out={out3}"

  let bad ← badR.get
  if bad == 0 then
    IO.println "mcp-port: stdio subprocess, loopback HTTP/bearer, tool qualification, and fail-closed JSON-RPC 2.0 ok"
    pure 0
  else
    pure 1

end Lung.McpPort
