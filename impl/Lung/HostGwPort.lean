import LeanJson.Compat
import LungSpec.HostGw
import Std.Async.TCP
import Std.Net.Addr

/-! # `Lung.HostGwPort`: host-side HTTP/bearer capability dispatcher over `LungSpec.HostGw` (I-20 A5, **unwired**)

Thin host-side I/O boundary over `LungSpec.HostGw` (decision 0081):
* **Capability registry & execution (`CapabilityHandler`, `CapabilityEntry`, `Registry`, `executeRegistry`)**:
  pairs declared `LungSpec.HostGw.CapabilitySpec` metadata with host-side `IO (Except String String)`
  handlers, validated fail-closed with `LungSpec.HostGw.validateAllowlist`.
* **HTTP/1.1 request framing (`HttpRequestFrame`, `parseHttpRequest`, `formatHttpResponse`)**:
  parses an HTTP/1.1 request head (`METHOD PATH VERSION`, case-insensitive `Authorization` and
  `Content-Length` headers, and exact body bytes) and formats an HTTP/1.1 JSON response with
  `Connection: close`.
* **Pure-delegating HTTP/bearer dispatch (`handleHttpBytes`, `handleHttpText`)**:
  enforces `POST /v1/invoke` (404 on unknown route, 405 on wrong method, 400 on malformed HTTP),
  delegates bearer auth, JSON decode, capability allowlist lookup, required-arg validation, and
  execution to `LungSpec.HostGw.dispatchRequest`, and serializes `LungSpec.HostGw.encodeResponse`.
* **Loopback / TCP server (`HostGwServer`, `start`, `serveOnce`, `serveLoop`, `stop`)**:
  binds a `Std.Async.TCP.Socket.Server` on `Std.Net.SocketAddress` (supporting port `0` ephemeral
  binding for offline tests), accepts connections, reads framed HTTP requests, and responds.
* **`selfTest`**: offline conformance suite (auto-registered in `lung-check`) exercising
  real loopback TCP + HTTP/1.1 roundtrips, constant-time bearer auth refusal (401), unknown
  capability refusal (403), missing required arg refusal (400), malformed JSON refusal (400),
  duplicate-allowlist refusal, and `LungSpec.HostGw.hostGwPortM` client-to-server end-to-end
  dispatch over `Std.Async.TCP`.

Unwired (`Lung.lean` and `CoreMain.lean` do not import this module yet; wiring follows in a later
slice per decision 0081). Generic: names no machine, network address, project, forge, or person. -/

namespace Lung.HostGwPort

open LeanJson.Compat
open LungSpec.HostGw
open Std.Net
open Std.Async.TCP

/-- Host-side execution callback for a declared capability. -/
abbrev CapabilityHandler := Json → IO (Except String String)

/-- A declared capability paired with its host-side `CapabilityHandler`. -/
structure CapabilityEntry where
  spec    : CapabilitySpec
  handler : CapabilityHandler

/-- Validated host-side capability registry: allowlist order + handler lookup. -/
structure Registry where
  allowlist : Allowlist
  handlers  : List (String × CapabilityHandler)

/-- Validate and build a `Registry` from capability entries, failing closed on empty or duplicate names. -/
def buildRegistry (entries : List CapabilityEntry) : Except GwRefusal Registry := do
  let allowlist ← validateAllowlist (entries.map (·.spec))
  let handlers := entries.map fun e => (trimWs e.spec.name, e.handler)
  pure { allowlist, handlers }

/-- Execute a validated `CapabilitySpec` against a `Registry` (refuses if no handler is bound). -/
def execInRegistry (reg : Registry) (cap : CapabilitySpec) (args : Json) :
    IO (Except String String) := do
  let key := trimWs cap.name
  match reg.handlers.find? (fun (nm, _) => nm == key) with
  | none => pure (.error s!"no handler registered for capability: {key}")
  | some (_, h) =>
    try h args
    catch e => pure (.error (toString e))

/-- Parsed HTTP/1.1 request frame (method, path, optional `Authorization` header, body). -/
structure HttpRequestFrame where
  method        : String
  path          : String
  authorization : Option String := none
  body          : String := ""
  deriving DecidableEq, Repr

private def splitFirst (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | [] | [_] => none
  | head :: rest => some (head, String.intercalate sep rest)

private def asciiLower (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

private def trimCr (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

private def parseHeaders (lines : List String) :
    Except String (Option String × Option Nat) := do
  let mut auth : Option String := none
  let mut contentLen : Option Nat := none
  for rawLine in lines do
    let line := trimCr rawLine
    if !line.isEmpty then
      match splitFirst line ":" with
      | none => throw s!"malformed header line: {line}"
      | some (k, v) =>
        let kl := asciiLower (trimWs k)
        let val := trimWs v
        if kl == "authorization" then
          auth := some val
        else if kl == "content-length" then
          match val.toNat? with
          | none => throw s!"invalid Content-Length: {val}"
          | some n => contentLen := some n
  pure (auth, contentLen)

/-- Find the byte offset of the `\r\n\r\n` (or `\n\n`) header/body separator. -/
private def findHeaderEnd (bytes : ByteArray) : Option (Nat × Nat) := Id.run do
  let n := bytes.size
  for i in List.range n do
    if i + 3 < n &&
       bytes.get! i == 13 && bytes.get! (i + 1) == 10 &&
       bytes.get! (i + 2) == 13 && bytes.get! (i + 3) == 10 then
      return some (i, i + 4)
    if i + 1 < n &&
       bytes.get! i == 10 && bytes.get! (i + 1) == 10 then
      return some (i, i + 2)
  return none

/-- Parse a complete HTTP/1.1 request from raw bytes, checking `Content-Length` if present. -/
def parseHttpRequest (raw : ByteArray) : Except String HttpRequestFrame := do
  let (hdrEnd, bodyStart) ← match findHeaderEnd raw with
    | none => throw "incomplete HTTP headers"
    | some pair => pure pair
  let hdrBytes := raw.extract 0 hdrEnd
  let hdrText ← match String.fromUTF8? hdrBytes with
    | none => throw "non-UTF8 HTTP headers"
    | some s => pure s
  let lines := hdrText.splitOn "\n"
  let reqLine ← match lines with
    | [] => throw "empty HTTP request"
    | l :: _ => pure (trimCr l)
  let parts := (reqLine.splitOn " ").filter (!·.isEmpty)
  let (method, rawPath) ← match parts with
    | [m, p, _ver] => pure (m, p)
    | [m, p] => pure (m, p)
    | _ => throw s!"malformed HTTP request line: {reqLine}"
  let path := match splitFirst rawPath "?" with
    | some (p, _) => p
    | none => rawPath
  let (auth, contentLen) ← parseHeaders (lines.drop 1)
  let bodyBytes := raw.extract bodyStart raw.size
  let bodySlice := match contentLen with
    | none => bodyBytes
    | some len =>
      if bodyBytes.size < len then bodyBytes
      else bodyBytes.extract 0 len
  if let some len := contentLen then
    if bodyBytes.size < len then
      throw s!"incomplete HTTP body: expected {len} bytes, got {bodyBytes.size}"
  let bodyText ← match String.fromUTF8? bodySlice with
    | none => throw "non-UTF8 HTTP body"
    | some s => pure s
  pure { method, path, authorization := auth, body := bodyText }

private def statusText : Nat → String
  | 200 => "OK"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 500 => "Internal Server Error"
  | _   => "Error"

/-- Format an HTTP/1.1 JSON response with explicit `Content-Length` and `Connection: close`. -/
def formatHttpResponse (status : Nat) (resp : InvokeResponse) : ByteArray :=
  let jsonStr := (encodeResponse resp).compress
  let bodyBytes := jsonStr.toUTF8
  let head :=
    s!"HTTP/1.1 {status} {statusText status}\r\n" ++
    "Content-Type: application/json\r\n" ++
    s!"Content-Length: {bodyBytes.size}\r\n" ++
    "Connection: close\r\n\r\n"
  head.toUTF8 ++ bodyBytes

/-- Dispatch one raw HTTP/1.1 request buffer through `LungSpec.HostGw.dispatchRequest`. -/
def handleHttpBytes (expectedToken : String) (reg : Registry) (raw : ByteArray) :
    IO (Nat × InvokeResponse × ByteArray) := do
  match parseHttpRequest raw with
  | .error e =>
    let resp : InvokeResponse := { ok := false, output := "", error := some s!"bad http request: {e}" }
    pure (400, resp, formatHttpResponse 400 resp)
  | .ok frame =>
    if frame.path != "/v1/invoke" then
      let resp : InvokeResponse := { ok := false, output := "", error := some s!"unknown route: {frame.path}" }
      pure (404, resp, formatHttpResponse 404 resp)
    else if frame.method != "POST" then
      let resp : InvokeResponse := { ok := false, output := "", error := some s!"method not allowed: {frame.method}" }
      pure (405, resp, formatHttpResponse 405 resp)
    else
      let (status, resp) ←
        dispatchRequest expectedToken reg.allowlist frame.authorization frame.body
          (execInRegistry reg)
      pure (status, resp, formatHttpResponse status resp)

/-- Convenience wrapper for handling a UTF-8 HTTP/1.1 request string. -/
def handleHttpText (expectedToken : String) (reg : Registry) (raw : String) :
    IO (Nat × InvokeResponse × ByteArray) :=
  handleHttpBytes expectedToken reg raw.toUTF8

/-- Check whether `buf` contains a complete HTTP/1.1 request (headers + full `Content-Length` body). -/
private def requestComplete (buf : ByteArray) : Except String Bool := do
  match findHeaderEnd buf with
  | none => pure false
  | some (hdrEnd, bodyStart) =>
    let hdrBytes := buf.extract 0 hdrEnd
    let hdrText ← match String.fromUTF8? hdrBytes with
      | none => throw "non-UTF8 HTTP headers"
      | some s => pure s
    let lines := hdrText.splitOn "\n"
    let (_, contentLen) ← parseHeaders (lines.drop 1)
    let len := contentLen.getD 0
    pure (buf.size >= bodyStart + len)

/-- Read one framed HTTP/1.1 request from a `Std.Async.TCP.Socket.Client`. -/
private def readHttpFrameFromClient (client : Socket.Client) (maxBytes : Nat := 1048576) :
    IO (Except String ByteArray) := do
  let mut buf := ByteArray.empty
  for _ in List.range 256 do
    match requestComplete buf with
    | .error e => return .error e
    | .ok true => return .ok buf
    | .ok false => pure ()
    if buf.size >= maxBytes then
      return .error "HTTP request exceeds max frame size"
    match ← (client.recv? 65536).block with
    | none =>
      match findHeaderEnd buf with
      | none => return .error "connection closed before HTTP headers completed"
      | some _ => return .ok buf
    | some chunk =>
      buf := buf ++ chunk
  return .error "HTTP request read exceeded chunk limit"

/-- Handle one accepted TCP client connection and close its write side. -/
def handleClient (expectedToken : String) (reg : Registry) (client : Socket.Client) : IO Unit := do
  try
    let respBytes ← match ← readHttpFrameFromClient client with
      | .error e =>
        let resp : InvokeResponse := { ok := false, output := "", error := some s!"bad http request: {e}" }
        pure (formatHttpResponse 400 resp)
      | .ok raw =>
        let (_, _, bytes) ← handleHttpBytes expectedToken reg raw
        pure bytes
    (client.send respBytes).block
    (client.shutdown).block
  catch _ =>
    pure ()

/-- Running host-side TCP/HTTP gateway server handle. -/
structure HostGwServer where
  socket        : Socket.Server
  boundAddr     : SocketAddress
  expectedToken : String
  registry      : Registry
  stopped       : IO.Ref Bool

/-- Bind and listen a `HostGwServer` on `addr` (use port `0` for ephemeral loopback binding). -/
def start (addr : SocketAddress) (expectedToken : String) (reg : Registry)
    (backlog : UInt32 := 64) : IO (Except GwRefusal HostGwServer) := do
  if (trimWs expectedToken).isEmpty then
    return .error (.unauthorized "gateway bearer token unconfigured")
  let sock ← Socket.Server.mk
  sock.bind addr
  sock.listen backlog
  let bound ← sock.getSockName
  let stopped ← IO.mkRef false
  pure (.ok { socket := sock, boundAddr := bound, expectedToken, registry := reg, stopped })

/-- Base URL (`http://<ip>:<port>`) for a running `HostGwServer`. -/
def HostGwServer.baseUrl (srv : HostGwServer) : String :=
  s!"http://{srv.boundAddr}"

/-- Signal the accept loop to stop. -/
def HostGwServer.stop (srv : HostGwServer) : IO Unit :=
  srv.stopped.set true

/-- Accept and serve a single incoming HTTP/1.1 connection. -/
def HostGwServer.serveOnce (srv : HostGwServer) : IO Unit := do
  let client ← (srv.socket.accept).block
  handleClient srv.expectedToken srv.registry client

/-- Serve incoming connections until `srv.stop` is called (with an optional request count cap for bounded runs). -/
def HostGwServer.serveLoop (srv : HostGwServer) (maxRequests : Option Nat := none) : IO Unit := do
  let mut count : Nat := 0
  while !(← srv.stopped.get) do
    if let some cap := maxRequests then
      if count >= cap then break
    try
      srv.serveOnce
      count := count + 1
    catch _ =>
      if ← srv.stopped.get then break

/-- Minimal loopback HTTP/1.1 POST client over `Std.Async.TCP` for offline conformance testing. -/
private def tcpHttpPost (addr : SocketAddress) (path : String) (authHeader : Option String)
    (body : String) : IO (Except String (Nat × String)) := do
  try
    let client ← Socket.Client.mk
    (client.connect addr).block
    let bodyBytes := body.toUTF8
    let authLine := match authHeader with
      | none => ""
      | some h =>
        if h.startsWith "Authorization:" then s!"{h}\r\n"
        else s!"Authorization: {h}\r\n"
    let reqHead :=
      s!"POST {path} HTTP/1.1\r\n" ++
      s!"Host: {addr}\r\n" ++
      "Content-Type: application/json\r\n" ++
      authLine ++
      s!"Content-Length: {bodyBytes.size}\r\n" ++
      "Connection: close\r\n\r\n"
    (client.send (reqHead.toUTF8 ++ bodyBytes)).block
    (client.shutdown).block
    let mut raw := ByteArray.empty
    for _ in List.range 256 do
      match ← (client.recv? 65536).block with
      | none => break
      | some chunk => raw := raw ++ chunk
    let (hdrEnd, bodyStart) ← match findHeaderEnd raw with
      | none => return .error "incomplete HTTP response headers"
      | some p => pure p
    let hdrText ← match String.fromUTF8? (raw.extract 0 hdrEnd) with
      | none => return .error "non-UTF8 response headers"
      | some s => pure s
    let statusLine := (hdrText.splitOn "\n").headD ""
    let statusCode := ((trimCr statusLine).splitOn " ").getD 1 "" |>.toNat?.getD 0
    let bodyText ← match String.fromUTF8? (raw.extract bodyStart raw.size) with
      | none => return .error "non-UTF8 response body"
      | some s => pure s
    pure (.ok (statusCode, bodyText))
  catch e =>
    pure (.error (toString e))

/-- Offline conformance suite for `Lung.HostGwPort`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[host-gw-port] {m}"
    badR.modify (· + 1)

  -- 1. Registry validation: duplicate and empty capability names fail closed
  match buildRegistry [
    { spec := { name := "echo", description := "echo" }, handler := fun _ => pure (.ok "ok") },
    { spec := { name := "echo", description := "dup" }, handler := fun _ => pure (.ok "dup") }
  ] with
  | .error (.duplicateCapability "echo") => pure ()
  | .error e => note s!"expected duplicateCapability, got {e.message}"
  | .ok _ => note "buildRegistry accepted duplicate capability"

  match buildRegistry [
    { spec := { name := "  ", description := "empty" }, handler := fun _ => pure (.ok "ok") }
  ] with
  | .error (.emptyField "capability.name") => pure ()
  | .error e => note s!"expected emptyField capability.name, got {e.message}"
  | .ok _ => note "buildRegistry accepted empty capability name"

  -- 2. Valid registry with allowlisted capabilities
  let invokedR ← IO.mkRef (0 : Nat)
  let reg ← match buildRegistry [
    { spec := { name := "ping", description := "health ping" }
      handler := fun _ => do invokedR.modify (· + 1); pure (.ok "pong") },
    { spec := { name := "greet", description := "greet user", requiredArgs := ["name"] }
      handler := fun args => do
        invokedR.modify (· + 1)
        match args.getObjVal? "name" with
        | .ok (Json.str nm) => pure (.ok s!"hello {nm}")
        | _ => pure (.error "missing name") }
  ] with
  | .ok r => pure r
  | .error e => note s!"buildRegistry failed: {e.message}"; return 1

  let tok := "gw-secret-token-42"

  -- 3. Pure HTTP/1.1 frame dispatch checks (auth, method, route, capability, args)
  let mkReq (method path : String) (auth : Option String) (body : String) : ByteArray :=
    let b := body.toUTF8
    let a := match auth with | none => "" | some h => s!"Authorization: {h}\r\n"
    (s!"{method} {path} HTTP/1.1\r\nHost: localhost\r\n{a}Content-Length: {b.size}\r\n\r\n").toUTF8 ++ b

  -- 3a. Missing Authorization -> 401, handler not invoked
  let (st401a, r401a, _) ← handleHttpBytes tok reg (mkReq "POST" "/v1/invoke" none "{\"capability\":\"ping\"}")
  unless st401a == 401 && !r401a.ok && (← invokedR.get) == 0 do
    note s!"expected 401 without calling handler, got {st401a} {repr r401a}"

  -- 3b. Wrong bearer token -> 401
  let (st401b, r401b, _) ← handleHttpBytes tok reg (mkReq "POST" "/v1/invoke" (some "Bearer wrong") "{\"capability\":\"ping\"}")
  unless st401b == 401 && !r401b.ok && (← invokedR.get) == 0 do
    note s!"expected 401 on wrong token, got {st401b} {repr r401b}"

  -- 3c. Unknown capability -> 403
  let (st403, r403, _) ← handleHttpBytes tok reg (mkReq "POST" "/v1/invoke" (some s!"Bearer {tok}") "{\"capability\":\"shell_exec\"}")
  unless st403 == 403 && !r403.ok && (← invokedR.get) == 0 do
    note s!"expected 403 on unknown capability, got {st403} {repr r403}"

  -- 3d. Missing required arg -> 400
  let (st400a, r400a, _) ← handleHttpBytes tok reg (mkReq "POST" "/v1/invoke" (some s!"Bearer {tok}") "{\"capability\":\"greet\",\"args\":{}}")
  unless st400a == 400 && !r400a.ok && (← invokedR.get) == 0 do
    note s!"expected 400 on missing required arg, got {st400a} {repr r400a}"

  -- 3e. Malformed JSON -> 400
  let (st400b, r400b, _) ← handleHttpBytes tok reg (mkReq "POST" "/v1/invoke" (some s!"Bearer {tok}") "{bad json")
  unless st400b == 400 && !r400b.ok && (← invokedR.get) == 0 do
    note s!"expected 400 on malformed JSON, got {st400b} {repr r400b}"

  -- 3f. Wrong HTTP method -> 405; wrong path -> 404
  let (st405, _, _) ← handleHttpBytes tok reg (mkReq "GET" "/v1/invoke" (some s!"Bearer {tok}") "")
  unless st405 == 405 do note s!"expected 405 on GET, got {st405}"
  let (st404, _, _) ← handleHttpBytes tok reg (mkReq "POST" "/v1/other" (some s!"Bearer {tok}") "{}")
  unless st404 == 404 do note s!"expected 404 on unknown route, got {st404}"

  -- 4. Real loopback TCP server + HTTP/1.1 + LungSpec.HostGw.hostGwPortM roundtrip
  let loopback : SocketAddress := .v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 }
  match ← start loopback "" reg with
  | .error (.unauthorized _) => pure ()
  | _ => note "start accepted empty bearer token"

  let srv ← match ← start loopback tok reg with
    | .ok s => pure s
    | .error e => note s!"server start failed: {e.message}"; return 1

  let serverTask ← IO.asTask (prio := .dedicated) (srv.serveLoop (maxRequests := some 4))

  -- 4a. Direct TCP POST with valid bearer -> 200 ok
  match ← tcpHttpPost srv.boundAddr "/v1/invoke" (some s!"Bearer {tok}") "{\"capability\":\"ping\"}" with
  | .ok (200, body) =>
    match parseResponse body with
    | .ok resp =>
      unless resp == { ok := true, output := "pong", error := none } do
        note s!"unexpected ping response: {repr resp}"
    | .error e => note s!"failed to decode ping response: {e.message}"
  | other => note s!"expected 200 on ping over TCP, got {repr other}"

  -- 4b. Direct TCP POST with missing auth -> 401
  match ← tcpHttpPost srv.boundAddr "/v1/invoke" none "{\"capability\":\"ping\"}" with
  | .ok (401, body) =>
    match parseResponse body with
    | .ok resp => unless !resp.ok do note "401 response had ok=true"
    | .error e => note s!"failed to decode 401 response: {e.message}"
  | other => note s!"expected 401 over TCP, got {repr other}"

  -- 4c. Direct TCP POST with unknown capability -> 403
  match ← tcpHttpPost srv.boundAddr "/v1/invoke" (some s!"Bearer {tok}") "{\"capability\":\"rm_rf\"}" with
  | .ok (403, _) => pure ()
  | other => note s!"expected 403 over TCP, got {repr other}"

  -- 4d. Agent-side LungSpec.HostGw.hostGwPortM wired to loopback TCP client
  let port := hostGwPortM
    (pure (some srv.baseUrl))
    (pure (some tok))
    (fun _url authHdr body => do
      match ← tcpHttpPost srv.boundAddr "/v1/invoke" (some authHdr) body with
      | .error e => pure (.error e)
      | .ok (_st, respBody) => pure (.ok respBody))
  let (toolOk, toolOut) ← port.run "{\"capability\":\"greet\",\"args\":{\"name\":\"Spire\"}}"
  unless toolOk && toolOut == "hello Spire" do
    note s!"hostGwPortM roundtrip failed: ok={toolOk}, out={toolOut}"

  srv.stop
  match ← IO.wait serverTask with
  | .ok () => pure ()
  | .error e => note s!"server task failed: {e}"

  unless (← invokedR.get) == 2 do
    note s!"expected handler invoked exactly twice (ping + greet), got {← invokedR.get}"

  let bad ← badR.get
  if bad == 0 then
    IO.println "host-gw-port: allowlist, constant-time bearer auth, HTTP/1.1 framing, and loopback TCP roundtrip ok"
    pure 0
  else
    pure 1

end Lung.HostGwPort
