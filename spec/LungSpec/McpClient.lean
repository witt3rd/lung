import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.ToolPorts

/-! # LungSpec.McpClient: MCP JSON-RPC 2.0 codecs, fail-closed `LUNG_MCP_SERVERS` parser, tool qualification, and `mcpToolPortM` (I-20 A2, **unwired**)

Unwired specification module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet.
Defines the pure contract for Lung's Model Context Protocol (MCP) JSON-RPC 2.0 client:

* **Typed server configuration (`McpTransport`, `McpServerConfig`, `parseServerConfigs`)**:
  supports `stdio` (`command`, optional `args`, optional `env` string map) and `http` (`url`, optional `bearerToken`).
  Parses `LUNG_MCP_SERVERS` JSON fail-closed: refuses malformed JSON, non-array root, missing/empty server `name`,
  duplicate server names, unknown `transport`, or missing/empty `command` (for `stdio`) / `url` (for `http`).
  Empty/unset env (`none` or whitespace-only) yields `.ok []`.
* **JSON-RPC 2.0 codecs (`JsonRpcId`, `JsonRpcRequest`, `JsonRpcError`, `JsonRpcResponse`,
  `encodeRequest`, `decodeRequest`, `encodeResponse`, `decodeResponse`, `parseResponse`)**:
  encodes and decodes JSON-RPC 2.0 envelopes (`jsonrpc: "2.0"`, `id`, `method`, `params`, `result`, `error`),
  failing closed on wrong `jsonrpc` version, missing `id`, or malformed error/result payloads.
* **MCP `initialize` / `tools/list` / `tools/call` codecs (`McpToolInfo`, `McpCallResult`,
  `encodeInitializeRequest`, `encodeInitializedNotification`, `encodeToolsListRequest`, `encodeToolsCallRequest`,
  `decodeToolsListResult`, `decodeToolsCallResult`)**:
  typed payloads and fail-closed decoders for MCP capability negotiation, tool discovery, and tool invocation.
* **Deterministic tool-name qualification (`qualifyToolName`, `registerDiscoveredTools`)**:
  qualifies external tool names as `mcp__<server>__<tool>` and fails closed on empty server/tool names
  or qualified-name collisions across/within servers.
* **Agent-side `ToolPorts.ToolPortM` (`mcpToolSchema`, `mcpToolValid`, `mcpToolPortM`)**:
  wraps a discovered MCP tool into a `ToolPorts.ToolPortM m` over an abstract JSON-RPC call callback,
  validating object arguments and failing closed on JSON-RPC errors, `isError = true`, or invalid JSON args.

Generic: names no machine, network address, project, forge, or person.
Every conditional theorem has a concrete non-vacuity witness beside it. -/

namespace LungSpec.McpClient

open LeanJson.Compat
open LungSpec.Records (mkObj_get)

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Trim leading and trailing ASCII whitespace (kernel-reducible). -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-! ## Typed Refusals -/

/-- Typed refusal reasons for MCP config parsing, JSON-RPC 2.0 codecs, and tool qualification. -/
inductive McpRefusal where
  | invalidJson (detail : String)
  | wrongType (field : String)
  | missingField (field : String)
  | emptyField (field : String)
  | unknownTransport (transport : String)
  | duplicateServer (name : String)
  | duplicateTool (qualifiedName : String)
  | invalidJsonRpcVersion (version : String)
  | rpcError (code : Int) (message : String)
  | toolError (message : String)
  deriving DecidableEq, Repr

/-- Human-readable refusal message (never embeds bearer tokens or env secrets). -/
def McpRefusal.message : McpRefusal → String
  | .invalidJson d => s!"mcp: invalid json: {d}"
  | .wrongType f => s!"mcp: wrong type for field: {f}"
  | .missingField f => s!"mcp: missing required field: {f}"
  | .emptyField f => s!"mcp: empty required field: {f}"
  | .unknownTransport t => s!"mcp: unknown transport: {t}"
  | .duplicateServer n => s!"mcp: duplicate server name: {n}"
  | .duplicateTool n => s!"mcp: duplicate qualified tool name: {n}"
  | .invalidJsonRpcVersion v => s!"mcp: invalid jsonrpc version: {v}"
  | .rpcError c m => s!"mcp: json-rpc error ({c}): {m}"
  | .toolError m => s!"mcp: tool error: {m}"

/-! ## Server Configuration (`LUNG_MCP_SERVERS`) -/

/-- Transport configuration for an external MCP server. -/
inductive McpTransport where
  | stdio (command : String) (args : List String := []) (env : List (String × String) := [])
  | http (url : String) (bearerToken : Option String := none)
  deriving DecidableEq, Repr

/-- Declared external MCP server entry parsed from `LUNG_MCP_SERVERS`. -/
structure McpServerConfig where
  name      : String
  transport : McpTransport
  deriving DecidableEq, Repr

private def decodeStringList (field : String) (j : Json) : Except McpRefusal (List String) := do
  let arr ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw (.wrongType field)
  let mut out : List String := []
  for item in arr do
    match item.getStr? with
    | .ok s => out := out ++ [s]
    | .error _ => throw (.wrongType s!"{field}[]")
  pure out

private def decodeStringPairs (field : String) (j : Json) : Except McpRefusal (List (String × String)) := do
  let obj ← match j.getObj? with
    | .ok o => pure o
    | .error _ => throw (.wrongType field)
  let mut out : List (String × String) := []
  for (k, v) in obj.entries do
    match v.getStr? with
    | .ok s => out := out ++ [(k, s)]
    | .error _ => throw (.wrongType s!"{field}.{k}")
  pure out

private def reqNonEmptyStr (j : Json) (field : String) : Except McpRefusal String := do
  match j.getObjVal? field with
  | .error _ => throw (.missingField field)
  | .ok v =>
    match v.getStr? with
    | .error _ => throw (.wrongType field)
    | .ok s =>
      let t := trimWs s
      if t.isEmpty then throw (.emptyField field)
      else pure t

private def optStr (j : Json) (field : String) : Except McpRefusal (Option String) := do
  match j.getObjVal? field with
  | .error _ | .ok .null => pure none
  | .ok v =>
    match v.getStr? with
    | .ok s =>
      let t := trimWs s
      pure (if t.isEmpty then none else some t)
    | .error _ => throw (.wrongType field)

/-- Decode a single `McpServerConfig` JSON object fail-closed. -/
def decodeServerConfig (j : Json) : Except McpRefusal McpServerConfig := do
  if !(j.getObj?).isOk then throw (McpRefusal.wrongType "server")
  let name ← reqNonEmptyStr j "name"
  let transportStr ← reqNonEmptyStr j "transport"
  match transportStr with
  | "stdio" =>
    let cmd ← reqNonEmptyStr j "command"
    let args ← match j.getObjVal? "args" with
      | .error _ | .ok .null => pure []
      | .ok v => decodeStringList "args" v
    let env ← match j.getObjVal? "env" with
      | .error _ | .ok .null => pure []
      | .ok v => decodeStringPairs "env" v
    pure { name, transport := .stdio cmd args env }
  | "http" =>
    let url ← reqNonEmptyStr j "url"
    let bearer ← optStr j "bearerToken"
    pure { name, transport := .http url bearer }
  | other => throw (.unknownTransport other)

/-- Parse `LUNG_MCP_SERVERS` JSON array fail-closed.
    Unset (`none`) or whitespace-only env returns `.ok []` (no MCP servers configured).
    Malformed JSON, non-array root, invalid server entries, or duplicate server names fail closed. -/
def parseServerConfigs (envVal : Option String) : Except McpRefusal (List McpServerConfig) := do
  let raw := trimWs (envVal.getD "")
  if raw.isEmpty then
    pure []
  else
    let j ← match Json.parse raw with
      | .error e => throw (.invalidJson e)
      | .ok v => pure v
    let arr ← match j.getArr? with
      | .error _ => throw (.wrongType "LUNG_MCP_SERVERS")
      | .ok a => pure a
    let mut configs : List McpServerConfig := []
    let mut seen : List String := []
    for entry in arr do
      let cfg ← decodeServerConfig entry
      if seen.contains cfg.name then
        throw (.duplicateServer cfg.name)
      seen := cfg.name :: seen
      configs := configs ++ [cfg]
    pure configs

/-! ## JSON-RPC 2.0 Codecs -/

/-- JSON-RPC 2.0 request/response identifier. -/
inductive JsonRpcId where
  | num (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

def JsonRpcId.toJson : JsonRpcId → Json
  | .num n => (n : Json)
  | .str s => Json.str s

def JsonRpcId.fromJson (j : Json) : Except McpRefusal JsonRpcId :=
  match j.getNat? with
  | .ok n => .ok (.num n)
  | .error _ =>
    match j.getStr? with
    | .ok s => .ok (.str s)
    | .error _ => .error (.wrongType "id")

/-- JSON-RPC 2.0 request envelope. -/
structure JsonRpcRequest where
  id     : JsonRpcId
  method : String
  params : Option Json := none

/-- JSON-RPC 2.0 error object. -/
structure JsonRpcError where
  code    : Int
  message : String
  deriving DecidableEq, Repr

/-- JSON-RPC 2.0 response envelope. -/
structure JsonRpcResponse where
  id     : JsonRpcId
  result : Option Json := none
  error  : Option JsonRpcError := none

/-- Encode a `JsonRpcRequest` with `"jsonrpc": "2.0"`. -/
def encodeRequest (req : JsonRpcRequest) : Json :=
  let base : List (String × Json) :=
    [ ("jsonrpc", Json.str "2.0")
    , ("id", req.id.toJson)
    , ("method", Json.str req.method)
    ]
  let fields := match req.params with
    | none => base
    | some p => base ++ [("params", p)]
  Json.mkObj fields

/-- Decode a `JsonRpcRequest`, enforcing `"jsonrpc" = "2.0"`, valid `id`, and non-empty `method`. -/
def decodeRequest (j : Json) : Except McpRefusal JsonRpcRequest := do
  let ver ← reqNonEmptyStr j "jsonrpc"
  if ver != "2.0" then throw (.invalidJsonRpcVersion ver)
  let idJson ← match j.getObjVal? "id" with
    | .error _ => throw (.missingField "id")
    | .ok v => pure v
  let id ← JsonRpcId.fromJson idJson
  let method ← reqNonEmptyStr j "method"
  let params := match j.getObjVal? "params" with
    | .ok .null | .error _ => none
    | .ok p => some p
  pure { id, method, params }

/-- Encode a `JsonRpcError`. -/
def encodeRpcError (e : JsonRpcError) : Json :=
  Json.mkObj
    [ ("code", (e.code : Json))
    , ("message", Json.str e.message)
    ]

/-- Decode a `JsonRpcError` fail-closed. -/
def decodeRpcError (j : Json) : Except McpRefusal JsonRpcError := do
  let code ← match j.getObjVal? "code" with
    | .error _ => throw (.missingField "error.code")
    | .ok v =>
      match v.getInt? with
      | .ok i => pure i
      | .error _ => throw (.wrongType "error.code")
  let msg ← match j.getObjVal? "message" with
    | .error _ => throw (.missingField "error.message")
    | .ok v =>
      match v.getStr? with
      | .ok s => pure s
      | .error _ => throw (.wrongType "error.message")
  pure { code, message := msg }

/-- Encode a `JsonRpcResponse` with `"jsonrpc": "2.0"`. -/
def encodeResponse (resp : JsonRpcResponse) : Json :=
  let base : List (String × Json) :=
    [ ("jsonrpc", Json.str "2.0")
    , ("id", resp.id.toJson)
    ]
  let withRes := match resp.result with
    | none => base
    | some r => base ++ [("result", r)]
  let fields := match resp.error with
    | none => withRes
    | some e => withRes ++ [("error", encodeRpcError e)]
  Json.mkObj fields

/-- Decode a `JsonRpcResponse` fail-closed: requires `"jsonrpc": "2.0"`, `id`, and either `error` or `result`. -/
def decodeResponse (j : Json) : Except McpRefusal JsonRpcResponse := do
  let ver ← reqNonEmptyStr j "jsonrpc"
  if ver != "2.0" then throw (.invalidJsonRpcVersion ver)
  let idJson ← match j.getObjVal? "id" with
    | .error _ => throw (.missingField "id")
    | .ok v => pure v
  let id ← JsonRpcId.fromJson idJson
  let errOpt ← match j.getObjVal? "error" with
    | .error _ | .ok .null => pure none
    | .ok ej => some <$> decodeRpcError ej
  let resOpt := match j.getObjVal? "result" with
    | .error _ | .ok .null => none
    | .ok rj => some rj
  match errOpt, resOpt with
  | none, none => throw (.missingField "result")
  | _, _ => pure { id, result := resOpt, error := errOpt }

/-- Parse raw JSON text into a `JsonRpcResponse`. -/
def parseResponse (raw : String) : Except McpRefusal JsonRpcResponse :=
  match Json.parse raw with
  | .error e => .error (.invalidJson e)
  | .ok j => decodeResponse j

/-! ## MCP Protocol Codecs (`initialize`, `tools/list`, `tools/call`) -/

/-- MCP protocol version advertised by Lung's `initialize` request. -/
def mcpProtocolVersion : String := "2024-11-05"

/-- Encode an MCP `initialize` JSON-RPC 2.0 request. -/
def encodeInitializeRequest (id : JsonRpcId) (clientName : String := "lung-agent")
    (clientVersion : String := "0.1.0") : JsonRpcRequest :=
  { id
  , method := "initialize"
  , params := some (Json.mkObj
      [ ("protocolVersion", Json.str mcpProtocolVersion)
      , ("capabilities", Json.mkObj [])
      , ("clientInfo", Json.mkObj [("name", Json.str clientName), ("version", Json.str clientVersion)])
      ])
  }

/-- Encode an MCP `notifications/initialized` notification (JSON object without `id`). -/
def encodeInitializedNotification : Json :=
  Json.mkObj [("jsonrpc", Json.str "2.0"), ("method", Json.str "notifications/initialized")]

/-- Encode an MCP `tools/list` JSON-RPC 2.0 request. -/
def encodeToolsListRequest (id : JsonRpcId) : JsonRpcRequest :=
  { id, method := "tools/list", params := some (Json.mkObj []) }

/-- Encode an MCP `tools/call` JSON-RPC 2.0 request. -/
def encodeToolsCallRequest (id : JsonRpcId) (toolName : String) (arguments : Json) : JsonRpcRequest :=
  { id
  , method := "tools/call"
  , params := some (Json.mkObj
      [ ("name", Json.str toolName)
      , ("arguments", arguments)
      ])
  }

/-- Tool metadata returned by MCP `tools/list`. -/
structure McpToolInfo where
  name        : String
  description : String := ""
  inputSchema : Json := Json.mkObj [("type", Json.str "object"), ("properties", Json.mkObj [])]

/-- Decode a single tool entry from `tools/list` `result.tools[]`. -/
def decodeToolInfo (j : Json) : Except McpRefusal McpToolInfo := do
  let name ← reqNonEmptyStr j "name"
  let desc := ((j.getObjVal? "description").toOption.bind (·.getStr?.toOption)).getD ""
  let schema := match j.getObjVal? "inputSchema" with
    | .ok s => if (s.getObj?).isOk then s else Json.mkObj [("type", Json.str "object"), ("properties", Json.mkObj [])]
    | .error _ => Json.mkObj [("type", Json.str "object"), ("properties", Json.mkObj [])]
  pure { name, description := desc, inputSchema := schema }

/-- Decode the `result` object of an MCP `tools/list` response. -/
def decodeToolsListResult (result : Json) : Except McpRefusal (List McpToolInfo) := do
  let arrJson ← match result.getObjVal? "tools" with
    | .error _ => throw (.missingField "tools")
    | .ok v => pure v
  let arr ← match arrJson.getArr? with
    | .error _ => throw (.wrongType "tools")
    | .ok a => pure a
  let mut out : List McpToolInfo := []
  for item in arr do
    out := out ++ [← decodeToolInfo item]
  pure out

/-- Result of an MCP `tools/call` response. -/
structure McpCallResult where
  isError : Bool := false
  text    : String := ""
  deriving DecidableEq, Repr

private def extractContentText (contentArr : Array Json) : String :=
  let parts := contentArr.toList.filterMap fun item =>
    (item.getObjVal? "text").toOption.bind (·.getStr?.toOption)
  String.intercalate "\n" parts

/-- Decode the `result` object of an MCP `tools/call` response. -/
def decodeToolsCallResult (result : Json) : Except McpRefusal McpCallResult := do
  let isErr := match result.getObjVal? "isError" with
    | .ok (.bool b) => b
    | _ => false
  let text ← match result.getObjVal? "content" with
    | .error _ => pure ""
    | .ok v =>
      match v.getArr? with
      | .ok arr => pure (extractContentText arr)
      | .error _ => throw (.wrongType "content")
  pure { isError := isErr, text }

/-! ## Tool-Name Qualification & Collision Refusal -/

/-- Deterministic MCP tool-name qualification: `mcp__<server>__<tool>`. -/
def qualifyToolName (serverName toolName : String) : Except McpRefusal String :=
  let s := trimWs serverName
  let t := trimWs toolName
  if s.isEmpty then .error (.emptyField "serverName")
  else if t.isEmpty then .error (.emptyField "toolName")
  else .ok s!"mcp__{s}__{t}"

/-- A qualified MCP tool binding ready for `ToolPortM` registration. -/
structure QualifiedMcpTool where
  qualifiedName : String
  serverName    : String
  tool          : McpToolInfo

/-- Qualify and register a batch of `(serverName, McpToolInfo)` pairs, failing closed on empty names or collisions. -/
def registerDiscoveredTools (items : List (String × McpToolInfo)) : Except McpRefusal (List QualifiedMcpTool) := do
  let mut out : List QualifiedMcpTool := []
  let mut seen : List String := []
  for (srv, info) in items do
    let q ← qualifyToolName srv info.name
    if seen.contains q then
      throw (.duplicateTool q)
    seen := q :: seen
    out := out ++ [{ qualifiedName := q, serverName := trimWs srv, tool := info }]
  pure out

/-! ## Agent-Side `mcpToolPortM` -/

/-- Provider JSON schema for a qualified MCP tool. -/
def mcpToolSchema (qualifiedName : String) (info : McpToolInfo) : Json :=
  Json.mkObj
    [ ("type", Json.str "function")
    , ("function", Json.mkObj
        [ ("name", Json.str qualifiedName)
        , ("description", Json.str info.description)
        , ("parameters", info.inputSchema)
        ])
    ]

/-- Validate tool-call arguments for an MCP tool: must be a JSON object. -/
def mcpToolValid (j : Json) : Bool :=
  (j.getObj?).isOk

/-- Parse raw tool-call arguments into a JSON object, failing closed on invalid JSON or non-objects. -/
def parseToolArgs (raw : String) : Except McpRefusal Json :=
  let t := trimWs raw
  if t.isEmpty then .ok (Json.mkObj [])
  else
    match Json.parse t with
    | .error e => .error (.invalidJson e)
    | .ok j =>
      if (j.getObj?).isOk then .ok j
      else .error (.wrongType "arguments")

/-- Render an MCP `JsonRpcResponse` for `tools/call` into `(Bool × String)`. -/
def renderCallResponse (resp : JsonRpcResponse) : Bool × String :=
  match resp.error with
  | some err => (false, (McpRefusal.rpcError err.code err.message).message)
  | none =>
    match resp.result with
    | none => (false, (McpRefusal.missingField "result").message)
    | some r =>
      match decodeToolsCallResult r with
      | .error ref => (false, ref.message)
      | .ok callRes =>
        if callRes.isError then
          let msg := trimWs callRes.text
          (false, if msg.isEmpty then "mcp: tool returned error" else msg)
        else
          (true, callRes.text)

/-- Monadic orchestration of an MCP tool port over an abstract JSON-RPC call runner. -/
def mcpToolPortM {m : Type → Type} [Monad m]
    (qtool : QualifiedMcpTool)
    (callRpc : JsonRpcRequest → m (Except String JsonRpcResponse)) :
    ToolPorts.ToolPortM m where
  name := qtool.qualifiedName
  schema := mcpToolSchema qtool.qualifiedName qtool.tool
  valid := mcpToolValid
  run rawArgs := do
    match parseToolArgs rawArgs with
    | .error ref => pure (false, ref.message)
    | .ok argsObj =>
      let req := encodeToolsCallRequest (.num 1) qtool.tool.name argsObj
      match ← callRpc req with
      | .error e => pure (false, s!"mcp: transport error: {e}")
      | .ok resp => pure (renderCallResponse resp)

/-! ## Theorems & Non-Vacuity Witnesses -/

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem mkObj_get_none (l : List (String × Json)) (k : String)
    (hne : ∀ p ∈ l, p.1 ≠ k) : (Json.mkObj l).getObjVal? k = .error s!"property not found: {k}" := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
    intro m rest hm hne'
    induction rest generalizing m with
    | nil => exact hm
    | cons p t ih =>
      rw [List.foldl_cons]
      apply ih
      · change SMap.lookup k (SMap.insertEntry p.1 p.2 m.entries) = none
        rw [lookup_insertEntry_ne (Ne.symm (hne' p (List.mem_cons_self ..)))]
        exact hm
      · intro q hq; exact hne' q (List.mem_cons_of_mem _ hq)
  have hnone : (SMap.ofList l).get? k = none := go SMap.empty l rfl hne
  change (match (SMap.ofList l).get? k with
    | some v => pure v | none => throw s!"property not found: {k}") = Except.error s!"property not found: {k}"
  rw [hnone]; rfl

/-- **Unconfigured `LUNG_MCP_SERVERS` yields empty server list**: `none` or whitespace returns `.ok []`. -/
theorem parseServerConfigs_empty (v : Option String) (he : (trimWs (v.getD "")).isEmpty = true) :
    parseServerConfigs v = .ok [] := by
  simp [parseServerConfigs, he, pure, Except.pure]

example : parseServerConfigs none = .ok [] := by decide
example : parseServerConfigs (some "   ") = .ok [] := by decide

/-- **Malformed `LUNG_MCP_SERVERS` JSON fails closed**. -/
theorem parseServerConfigs_bad_json (raw : String)
    (hne : (trimWs raw).isEmpty = false)
    (e : String) (hp : Json.parse (trimWs raw) = .error e) :
    parseServerConfigs (some raw) = .error (.invalidJson e) := by
  simp [parseServerConfigs, Option.getD, hne, hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

#guard (parseServerConfigs (some "{not-json")).isOk == false

-- Duplicate server names fail closed in `parseServerConfigs`.
#guard parseServerConfigs (some "[{\"name\":\"s1\",\"transport\":\"stdio\",\"command\":\"cat\"},{\"name\":\"s1\",\"transport\":\"http\",\"url\":\"http://localhost:8080\"}]") ==
    .error (.duplicateServer "s1")

-- Unknown transport fails closed in `decodeServerConfig`.
#guard decodeServerConfig (Json.mkObj [("name", Json.str "s1"), ("transport", Json.str "grpc")]) ==
    .error (.unknownTransport "grpc")

/-- **`JsonRpcId.toJson` round-trips through `JsonRpcId.fromJson`**. -/
theorem jsonRpcId_roundtrip (id : JsonRpcId) : JsonRpcId.fromJson id.toJson = .ok id := by
  cases id with
  | num n => rfl
  | str s => rfl

/-- **`encodeRpcError` round-trips through `decodeRpcError`**. -/
theorem decodeRpcError_encodeRpcError (e : JsonRpcError) :
    decodeRpcError (encodeRpcError e) = .ok e := by
  have h1 : (encodeRpcError e).getObjVal? "code" = .ok (e.code : Json) :=
    mkObj_get _ ["code", "message"] rfl (by decide) (by simp)
  have h2 : (encodeRpcError e).getObjVal? "message" = .ok (Json.str e.message) :=
    mkObj_get _ ["code", "message"] rfl (by decide) (by simp)
  cases e with
  | mk code msg =>
    simp only at h1 h2
    simp [decodeRpcError, h1, h2, Json.getInt?, Json.getStr?, bind, Except.bind, pure, Except.pure]
    rfl

example : decodeRpcError (encodeRpcError { code := -32601, message := "method not found" }) =
    .ok { code := -32601, message := "method not found" } := by decide

/-- **Wrong `jsonrpc` version fails closed in `decodeResponse`**. -/
theorem decodeResponse_bad_version (j : Json) (v : String)
    (hver : reqNonEmptyStr j "jsonrpc" = .ok v) (hne : v ≠ "2.0") :
    decodeResponse j = .error (.invalidJsonRpcVersion v) := by
  have hb : (v != "2.0") = true := bne_iff_ne.mpr hne
  simp [decodeResponse, hver, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

#guard match decodeResponse (Json.mkObj [("jsonrpc", Json.str "1.0"), ("id", (1 : Json)), ("result", Json.mkObj [])]) with
  | .error (.invalidJsonRpcVersion "1.0") => true
  | _ => false

/-- **Qualified tool name format is `mcp__<server>__<tool>` when non-empty**. -/
theorem qualifyToolName_ok (serverName toolName : String)
    (hs : (trimWs serverName).isEmpty = false)
    (ht : (trimWs toolName).isEmpty = false) :
    qualifyToolName serverName toolName = .ok s!"mcp__{trimWs serverName}__{trimWs toolName}" := by
  simp [qualifyToolName, hs, ht]

example : qualifyToolName "fs" "read_file" = .ok "mcp__fs__read_file" := by decide
example : qualifyToolName "  " "read_file" = .error (.emptyField "serverName") := by decide
example : qualifyToolName "fs" "" = .error (.emptyField "toolName") := by decide

/-- **Duplicate qualified tool names fail closed in `registerDiscoveredTools`**. -/
example :
    (registerDiscoveredTools
      [("srv", { name := "ping" }), ("srv", { name := "ping" })]).isOk = false := by
  decide

/-- **`mcpToolSchema` declares the qualified tool name**. -/
theorem mcpToolSchema_name (qname : String) (info : McpToolInfo) :
    ToolPorts.schemaName (mcpToolSchema qname info) = qname := by
  have h1 : (mcpToolSchema qname info).getObjVal? "function" = .ok (Json.mkObj
      [ ("name", Json.str qname)
      , ("description", Json.str info.description)
      , ("parameters", info.inputSchema)
      ]) :=
    mkObj_get _ ["type", "function"] rfl (by decide) (by simp)
  have h2 : (Json.mkObj
      [ ("name", Json.str qname)
      , ("description", Json.str info.description)
      , ("parameters", info.inputSchema)
      ]).getObjVal? "name" = .ok (Json.str qname) :=
    mkObj_get _ ["name", "description", "parameters"] rfl (by decide) (by simp)
  dsimp only [ToolPorts.schemaName]
  rw [h1]
  simp [h2, Json.getStr?, Except.toOption, pure, Except.pure]

example : ToolPorts.schemaName (mcpToolSchema "mcp__fs__read" { name := "read" }) = "mcp__fs__read" := by decide

/-- **`mcpToolPortM` name equals `qtool.qualifiedName`**. -/
theorem mcpToolPortM_name {m : Type → Type} [Monad m]
    (qtool : QualifiedMcpTool) (callRpc : JsonRpcRequest → m (Except String JsonRpcResponse)) :
    (mcpToolPortM qtool callRpc).name = qtool.qualifiedName := rfl

/-- **Invalid JSON arguments short-circuit `mcpToolPortM` without calling `callRpc`**. -/
theorem mcpToolPortM_bad_args_skips_rpc {m : Type → Type} [Monad m]
    (qtool : QualifiedMcpTool)
    (c1 c2 : JsonRpcRequest → m (Except String JsonRpcResponse))
    (rawArgs : String) (ref : McpRefusal) (hbad : parseToolArgs rawArgs = .error ref) :
    (mcpToolPortM qtool c1).run rawArgs = (mcpToolPortM qtool c2).run rawArgs := by
  simp [mcpToolPortM, hbad]

#guard (Id.run ((mcpToolPortM (m := Id) { qualifiedName := "mcp__fs__read", serverName := "fs", tool := { name := "read" } }
      (fun _ => .ok { id := .num 1, result := some (Json.mkObj []) })).run "{bad")).1 == false

/-- **JSON-RPC error response renders as `(false, ...)`**. -/
theorem renderCallResponse_rpc_error (id : JsonRpcId) (err : JsonRpcError) (res : Option Json) :
    renderCallResponse { id, result := res, error := some err } =
      (false, (McpRefusal.rpcError err.code err.message).message) := rfl

/-- **`isError = true` in `tools/call` result renders as `(false, ...)`**. -/
theorem renderCallResponse_tool_error (id : JsonRpcId) (r : Json) (txt : String)
    (hdec : decodeToolsCallResult r = .ok { isError := true, text := txt }) :
    (renderCallResponse { id, result := some r, error := none }).1 = false := by
  simp [renderCallResponse, hdec]

example :
    (renderCallResponse { id := .num 1, result := some (Json.mkObj [("isError", Json.bool true), ("content", Json.arr #[Json.mkObj [("text", Json.str "boom")]])]), error := none }) =
      (false, "boom") := by
  decide


/-- **`encodeRequest` round-trips through `decodeRequest`** for trimmed non-empty `method` and non-null `params`. -/
theorem decodeRequest_encodeRequest (req : JsonRpcRequest)
    (htrim : trimWs req.method = req.method)
    (hne : req.method.isEmpty = false)
    (hnull : ∀ p, req.params = some p → p ≠ Json.null) :
    decodeRequest (encodeRequest req) = .ok req := by
  have hidFrom : JsonRpcId.fromJson req.id.toJson = .ok req.id := jsonRpcId_roundtrip req.id
  cases req with
  | mk id method params =>
    simp only at htrim hne hnull hidFrom
    cases params with
    | none =>
      have h1 : (encodeRequest { id, method, params := none }).getObjVal? "jsonrpc" = .ok (Json.str "2.0") :=
        mkObj_get _ ["jsonrpc", "id", "method"] rfl (by decide) (by simp)
      have h2 : (encodeRequest { id, method, params := none }).getObjVal? "id" = .ok id.toJson :=
        mkObj_get _ ["jsonrpc", "id", "method"] rfl (by decide) (by simp)
      have h3 : (encodeRequest { id, method, params := none }).getObjVal? "method" = .ok (Json.str method) :=
        mkObj_get _ ["jsonrpc", "id", "method"] rfl (by decide) (by simp)
      have h4 : (encodeRequest { id, method, params := none }).getObjVal? "params" = .error "property not found: params" :=
        mkObj_get_none _ "params" (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with h | h | h <;> simp [h])
      have hne_str : method ≠ "" := by intro h; subst h; simp at hne
      have hv : reqNonEmptyStr (encodeRequest { id, method, params := none }) "jsonrpc" = .ok "2.0" := by
        simp [reqNonEmptyStr, h1, Json.getStr?, pure, Except.pure]; rfl
      have hm : reqNonEmptyStr (encodeRequest { id, method, params := none }) "method" = .ok method := by
        simp [reqNonEmptyStr, h3, Json.getStr?, htrim, hne_str, pure, Except.pure]
      simp [decodeRequest, hv, h2, hidFrom, hm, h4, bind, Except.bind, pure, Except.pure]
    | some p =>
      have hne_str : method ≠ "" := by intro h; subst h; simp at hne
      have hpne : p ≠ Json.null := hnull p rfl
      have h1 : (encodeRequest { id, method, params := some p }).getObjVal? "jsonrpc" = .ok (Json.str "2.0") :=
        mkObj_get _ ["jsonrpc", "id", "method", "params"] rfl (by decide) (by simp)
      have h2 : (encodeRequest { id, method, params := some p }).getObjVal? "id" = .ok id.toJson :=
        mkObj_get _ ["jsonrpc", "id", "method", "params"] rfl (by decide) (by simp)
      have h3 : (encodeRequest { id, method, params := some p }).getObjVal? "method" = .ok (Json.str method) :=
        mkObj_get _ ["jsonrpc", "id", "method", "params"] rfl (by decide) (by simp)
      have h4 : (encodeRequest { id, method, params := some p }).getObjVal? "params" = .ok p :=
        mkObj_get _ ["jsonrpc", "id", "method", "params"] rfl (by decide) (by simp)
      have hv : reqNonEmptyStr (encodeRequest { id, method, params := some p }) "jsonrpc" = .ok "2.0" := by
        simp [reqNonEmptyStr, h1, Json.getStr?, pure, Except.pure]; rfl
      have hm : reqNonEmptyStr (encodeRequest { id, method, params := some p }) "method" = .ok method := by
        simp [reqNonEmptyStr, h3, Json.getStr?, htrim, hne_str, pure, Except.pure]
      simp [decodeRequest, hv, h2, hidFrom, hm, h4, bind, Except.bind, pure, Except.pure]

#guard (decodeRequest (encodeRequest (encodeInitializeRequest (.num 1)))).map (·.method) == .ok "initialize"
#guard (decodeRequest (encodeRequest (encodeToolsListRequest (.str "req-2")))).map (·.method) == .ok "tools/list"

end LungSpec.McpClient
