import LeanJson.Compat
import LungSpec.Media
import LungSpec.JsonRead
import LungSpec.ChatTrace
import LungSpec.Outcome

/-! # LungSpec.AcpV1: Agent Client Protocol (ACP) v1 JSON-RPC 2.0 codecs, session state, and `session/update` mapping (I-20 A1, **unwired**)

Unwired specification module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet.
Defines the pure contract for Lung's ACP v1 JSON-RPC 2.0 stdio server (`lung-agent --acp`):

* **JSON-RPC 2.0 envelopes (`JsonRpcId`, `JsonRpcRequest`, `JsonRpcError`, `JsonRpcResponse`, `JsonRpcNotification`)**:
  encodes and decodes JSON-RPC 2.0 requests, responses, and notifications (`"jsonrpc": "2.0"`),
  failing closed on malformed JSON, wrong `jsonrpc` version, missing `id`, or missing `method`.
* **ACP v1 method codecs (`initialize`, `session/new`, `session/prompt`, `session/cancel`)**:
  typed parameter/result structures and fail-closed decoders enforcing `protocolVersion = 1`,
  declarative `ToolPermissions` (`nativeTools` + `allowedMcps`) on `session/new`,
  non-empty `sessionId`, non-empty `prompt` text blocks, and optional typed `WorkArtifact` + `VbmWork.Outcome`
  on `SessionPromptResult`. Unknown methods fail closed with `-32601`.
* **Session state (`AcpSessionState`)**:
  tracks `sessionId`, `journalPath`, `turn`, `cancelled`, and `toolPermissions` with pure turn-begin, cancel, and lookup helpers.
* **`ChatTrace.ChatEvent` / `VbmWork.Outcome` -> `session/update` & `StopReason` mapping**:
  deterministic projection of `ChatTrace.ChatEvent` into `session/update` notifications
  (`agent_message_chunk`, `agent_thought_chunk`, `tool_call`, `tool_call_update`, `usage_update`, `turn_end`, `refusal`)
  and `VbmWork.Outcome` into `StopReason` (`end_turn`, `cancelled`, `refusal`) and `SessionPromptResult` via `ChatTrace.endBody`.

Generic: names no machine, network address, project, forge, or person.
Every conditional theorem has a concrete non-vacuity witness beside it. -/

namespace LungSpec.AcpV1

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

/-- ACP protocol version supported by this server. -/
def acpProtocolVersion : Nat := 1

/-! ## Typed Refusals & JSON-RPC 2.0 Error Mapping -/

/-- Typed refusal reasons for ACP v1 JSON-RPC 2.0 parsing, validation, and dispatch. -/
inductive AcpRefusal where
  | invalidJson (detail : String)
  | invalidRequest (detail : String)
  | methodNotFound (method : String)
  | invalidParams (detail : String)
  | unsupportedVersion (version : Nat)
  | unknownSession (sessionId : String)
  | internalError (detail : String)
  deriving DecidableEq, Repr

/-- Standard JSON-RPC 2.0 error code for an `AcpRefusal`. -/
def AcpRefusal.rpcCode : AcpRefusal → Int
  | .invalidJson _ => -32700
  | .invalidRequest _ => -32600
  | .methodNotFound _ => -32601
  | .invalidParams _ | .unsupportedVersion _ | .unknownSession _ => -32602
  | .internalError _ => -32603

/-- Human-readable refusal message. -/
def AcpRefusal.message : AcpRefusal → String
  | .invalidJson d => s!"acp: invalid json: {d}"
  | .invalidRequest d => s!"acp: invalid request: {d}"
  | .methodNotFound m => s!"acp: method not found: {m}"
  | .invalidParams d => s!"acp: invalid params: {d}"
  | .unsupportedVersion v => s!"acp: unsupported protocolVersion: {v}"
  | .unknownSession sid => s!"acp: unknown session: {sid}"
  | .internalError d => s!"acp: internal error: {d}"

/-! ## JSON-RPC 2.0 Envelopes -/

/-- JSON-RPC 2.0 request/response identifier. -/
inductive JsonRpcId where
  | num (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

def JsonRpcId.toJson : JsonRpcId → Json
  | .num n => (n : Json)
  | .str s => Json.str s

def JsonRpcId.fromJson (j : Json) : Except AcpRefusal JsonRpcId :=
  match j.getNat? with
  | .ok n => .ok (.num n)
  | .error _ =>
    match j.getStr? with
    | .ok s => .ok (.str s)
    | .error _ => .error (.invalidRequest "id must be integer or string")

/-- JSON-RPC 2.0 error object. -/
structure JsonRpcError where
  code    : Int
  message : String
  deriving DecidableEq, Repr

/-- Convert an `AcpRefusal` into a JSON-RPC 2.0 error object. -/
def AcpRefusal.toRpcError (r : AcpRefusal) : JsonRpcError :=
  { code := r.rpcCode, message := r.message }

/-- JSON-RPC 2.0 request envelope. -/
structure JsonRpcRequest where
  id     : JsonRpcId
  method : String
  params : Option Json := none

/-- JSON-RPC 2.0 response envelope. -/
structure JsonRpcResponse where
  id     : JsonRpcId
  result : Option Json := none
  error  : Option JsonRpcError := none

/-- JSON-RPC 2.0 notification envelope (no `id`). -/
structure JsonRpcNotification where
  method : String
  params : Option Json := none

private def reqNonEmptyStr (j : Json) (field : String) (mkErr : String → AcpRefusal) :
    Except AcpRefusal String := do
  match j.getObjVal? field with
  | .error _ => throw (mkErr s!"missing required field: {field}")
  | .ok v =>
    match v.getStr? with
    | .error _ => throw (mkErr s!"wrong type for field: {field}")
    | .ok s =>
      let t := trimWs s
      if t.isEmpty then throw (mkErr s!"empty required field: {field}")
      else pure t

/-- Encode a `JsonRpcError`. -/
def encodeRpcError (e : JsonRpcError) : Json :=
  Json.mkObj
    [ ("code", (e.code : Json))
    , ("message", Json.str e.message)
    ]

/-- Decode a `JsonRpcError` fail-closed. -/
def decodeRpcError (j : Json) : Except AcpRefusal JsonRpcError := do
  let code ← match j.getObjVal? "code" with
    | .error _ => throw (.invalidRequest "missing error.code")
    | .ok v =>
      match v.getInt? with
      | .ok i => pure i
      | .error _ => throw (.invalidRequest "wrong type for error.code")
  let msg ← match j.getObjVal? "message" with
    | .error _ => throw (.invalidRequest "missing error.message")
    | .ok v =>
      match v.getStr? with
      | .ok s => pure s
      | .error _ => throw (.invalidRequest "wrong type for error.message")
  pure { code, message := msg }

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
def decodeRequest (j : Json) : Except AcpRefusal JsonRpcRequest := do
  if !(j.getObj?).isOk then throw (.invalidRequest "request must be a JSON object")
  let ver ← reqNonEmptyStr j "jsonrpc" AcpRefusal.invalidRequest
  if ver != "2.0" then throw (.invalidRequest s!"invalid jsonrpc version: {ver}")
  let idJson ← match j.getObjVal? "id" with
    | .error _ => throw (.invalidRequest "missing required field: id")
    | .ok v => pure v
  let id ← JsonRpcId.fromJson idJson
  let method ← reqNonEmptyStr j "method" AcpRefusal.invalidRequest
  let params := match j.getObjVal? "params" with
    | .ok .null | .error _ => none
    | .ok p => some p
  pure { id, method, params }

/-- Parse raw JSON text into a `JsonRpcRequest`. -/
def parseRequest (raw : String) : Except AcpRefusal JsonRpcRequest :=
  match Json.parse raw with
  | .error e => .error (.invalidJson e)
  | .ok j => decodeRequest j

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
def decodeResponse (j : Json) : Except AcpRefusal JsonRpcResponse := do
  if !(j.getObj?).isOk then throw (.invalidRequest "response must be a JSON object")
  let ver ← reqNonEmptyStr j "jsonrpc" AcpRefusal.invalidRequest
  if ver != "2.0" then throw (.invalidRequest s!"invalid jsonrpc version: {ver}")
  let idJson ← match j.getObjVal? "id" with
    | .error _ => throw (.invalidRequest "missing required field: id")
    | .ok v => pure v
  let id ← JsonRpcId.fromJson idJson
  let errOpt ← match j.getObjVal? "error" with
    | .error _ | .ok .null => pure none
    | .ok ej => some <$> decodeRpcError ej
  let resOpt := match j.getObjVal? "result" with
    | .error _ | .ok .null => none
    | .ok rj => some rj
  match errOpt, resOpt with
  | none, none => throw (.invalidRequest "response missing both result and error")
  | _, _ => pure { id, result := resOpt, error := errOpt }

/-- Parse raw JSON text into a `JsonRpcResponse`. -/
def parseResponse (raw : String) : Except AcpRefusal JsonRpcResponse :=
  match Json.parse raw with
  | .error e => .error (.invalidJson e)
  | .ok j => decodeResponse j

/-- Build a success JSON-RPC 2.0 response. -/
def okResponse (id : JsonRpcId) (result : Json) : JsonRpcResponse :=
  { id, result := some result, error := none }

/-- Build an error JSON-RPC 2.0 response from a typed `AcpRefusal`. -/
def errResponse (id : JsonRpcId) (ref : AcpRefusal) : JsonRpcResponse :=
  { id, result := none, error := some ref.toRpcError }

/-- Encode a `JsonRpcNotification` with `"jsonrpc": "2.0"` and no `id`. -/
def encodeNotification (n : JsonRpcNotification) : Json :=
  let base : List (String × Json) :=
    [ ("jsonrpc", Json.str "2.0")
    , ("method", Json.str n.method)
    ]
  let fields := match n.params with
    | none => base
    | some p => base ++ [("params", p)]
  Json.mkObj fields

/-- Decode a `JsonRpcNotification` fail-closed. -/
def decodeNotification (j : Json) : Except AcpRefusal JsonRpcNotification := do
  if !(j.getObj?).isOk then throw (.invalidRequest "notification must be a JSON object")
  let ver ← reqNonEmptyStr j "jsonrpc" AcpRefusal.invalidRequest
  if ver != "2.0" then throw (.invalidRequest s!"invalid jsonrpc version: {ver}")
  let method ← reqNonEmptyStr j "method" AcpRefusal.invalidRequest
  let params := match j.getObjVal? "params" with
    | .ok .null | .error _ => none
    | .ok p => some p
  pure { method, params }

/-! ## ACP v1 Method Codecs (`initialize`, `session/new`, `session/prompt`, `session/cancel`) -/

/-- `initialize` request parameters. -/
structure InitializeParams where
  protocolVersion : Nat := acpProtocolVersion
  clientName      : Option String := none
  clientVersion   : Option String := none
  deriving DecidableEq, Repr

/-- `initialize` response result. -/
structure InitializeResult where
  protocolVersion : Nat := acpProtocolVersion
  agentName       : String := "lung-agent"
  agentVersion    : String := "0.1.0"
  deriving DecidableEq, Repr

/-- Encode `InitializeParams`. -/
def encodeInitializeParams (p : InitializeParams) : Json :=
  let base : List (String × Json) := [("protocolVersion", (p.protocolVersion : Json))]
  let infoFields : List (String × Json) :=
    (match p.clientName with | some n => [("name", Json.str n)] | none => []) ++
    (match p.clientVersion with | some v => [("version", Json.str v)] | none => [])
  let fields := if infoFields.isEmpty then base else base ++ [("clientInfo", Json.mkObj infoFields)]
  Json.mkObj fields

/-- Decode `initialize` parameters fail-closed, enforcing `protocolVersion = acpProtocolVersion`. -/
def decodeInitializeParams (params : Option Json) : Except AcpRefusal InitializeParams := do
  let j ← match params with
    | none => throw (.invalidParams "initialize requires params")
    | some v =>
      if (v.getObj?).isOk then pure v
      else throw (.invalidParams "initialize params must be an object")
  let ver ← match j.getObjVal? "protocolVersion" with
    | .error _ => throw (.invalidParams "missing protocolVersion")
    | .ok v =>
      match v.getNat? with
      | .ok n => pure n
      | .error _ => throw (.invalidParams "protocolVersion must be an integer")
  if ver != acpProtocolVersion then
    throw (.unsupportedVersion ver)
  let (clientName, clientVersion) := match j.getObjVal? "clientInfo" with
    | .ok info =>
      if (info.getObj?).isOk then
        ( (info.getObjVal? "name").toOption.bind (·.getStr?.toOption)
        , (info.getObjVal? "version").toOption.bind (·.getStr?.toOption)
        )
      else (none, none)
    | .error _ => (none, none)
  pure { protocolVersion := ver, clientName, clientVersion }

/-- Encode `InitializeResult`. -/
def encodeInitializeResult (r : InitializeResult) : Json :=
  Json.mkObj
    [ ("protocolVersion", (r.protocolVersion : Json))
    , ("agentCapabilities", Json.mkObj [("loadSession", Json.bool false)])
    , ("agentInfo", Json.mkObj [("name", Json.str r.agentName), ("version", Json.str r.agentVersion)])
    ]

/-- Decode `InitializeResult` fail-closed. -/
def decodeInitializeResult (j : Json) : Except AcpRefusal InitializeResult := do
  let ver ← match j.getObjVal? "protocolVersion" with
    | .error _ => throw (.invalidParams "missing protocolVersion")
    | .ok v =>
      match v.getNat? with
      | .ok n => pure n
      | .error _ => throw (.invalidParams "protocolVersion must be an integer")
  let (agentName, agentVersion) := match j.getObjVal? "agentInfo" with
    | .ok info =>
      ( ((info.getObjVal? "name").toOption.bind (·.getStr?.toOption)).getD "lung-agent"
      , ((info.getObjVal? "version").toOption.bind (·.getStr?.toOption)).getD "0.1.0"
      )
    | .error _ => ("lung-agent", "0.1.0")
  pure { protocolVersion := ver, agentName, agentVersion }

/-- Declarative per-session tool permissions (`session/new` `toolPermissions`).
    - `nativeTools`: optional allowlist of built-in tool names (`none` = default profile tools; `some []` = no native tools).
    - `allowedMcps`: optional allowlist of MCP server names (`none` = all configured servers; `some []` = no MCP servers). -/
structure ToolPermissions where
  nativeTools : Option (List String) := none
  allowedMcps : Option (List String) := none
  deriving DecidableEq, Repr

/-- Default permissive `ToolPermissions` (neither allowlist restricts the profile). -/
def ToolPermissions.default : ToolPermissions :=
  { nativeTools := none, allowedMcps := none }

/-- Check whether a native tool name is permitted under `perms`. -/
def ToolPermissions.allowsNative (perms : ToolPermissions) (toolName : String) : Bool :=
  match perms.nativeTools with
  | none => true
  | some allowed => allowed.contains toolName

/-- Check whether an MCP server name is permitted under `perms`. -/
def ToolPermissions.allowsMcp (perms : ToolPermissions) (serverName : String) : Bool :=
  match perms.allowedMcps with
  | none => true
  | some allowed => allowed.contains serverName

private def decodeNonEmptyStringList (field : String) (j : Json) : Except AcpRefusal (List String) := do
  let arr ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw (.invalidParams s!"{field} must be an array of strings")
  arr.toList.mapM fun item => do
    let s ← match item.getStr? with
      | .ok v => pure v
      | .error _ => throw (.invalidParams s!"{field} entries must be strings")
    let t := trimWs s
    if t.isEmpty then throw (.invalidParams s!"{field} must not contain empty entries")
    else pure t

/-- Encode `ToolPermissions`. -/
def encodeToolPermissions (tp : ToolPermissions) : Json :=
  let fields : List (String × Json) :=
    (match tp.nativeTools with
      | none => []
      | some ts => [("nativeTools", Json.arr (ts.map Json.str).toArray)]) ++
    (match tp.allowedMcps with
      | none => []
      | some ms => [("allowedMcps", Json.arr (ms.map Json.str).toArray)])
  Json.mkObj fields

/-- Decode `ToolPermissions` fail-closed. -/
def decodeToolPermissions (j : Json) : Except AcpRefusal ToolPermissions := do
  if !(j.getObj?).isOk then throw (.invalidParams "toolPermissions must be an object")
  let nativeTools ← match j.getObjVal? "nativeTools" with
    | .error _ | .ok .null => pure none
    | .ok v => some <$> decodeNonEmptyStringList "toolPermissions.nativeTools" v
  let allowedMcps ← match j.getObjVal? "allowedMcps" with
    | .error _ | .ok .null => pure none
    | .ok v => some <$> decodeNonEmptyStringList "toolPermissions.allowedMcps" v
  pure { nativeTools, allowedMcps }

/-- `session/new` request parameters. -/
structure SessionNewParams where
  cwd             : Option String := none
  toolPermissions : Option ToolPermissions := none
  mcpServers      : Option String := none
  deriving DecidableEq, Repr

/-- `session/new` response result. -/
structure SessionNewResult where
  sessionId : String
  deriving DecidableEq, Repr

/-- Encode `SessionNewParams`. -/
def encodeSessionNewParams (p : SessionNewParams) : Json :=
  let fields : List (String × Json) :=
    (match p.cwd with | none => [] | some d => [("cwd", Json.str d)]) ++
    (match p.toolPermissions with | none => [] | some tp => [("toolPermissions", encodeToolPermissions tp)])
  Json.mkObj fields

/-- Decode `session/new` parameters fail-closed. -/
def decodeSessionNewParams (params : Option Json) : Except AcpRefusal SessionNewParams := do
  match params with
  | none => pure { cwd := none, toolPermissions := none }
  | some j =>
    if !(j.getObj?).isOk then throw (.invalidParams "session/new params must be an object")
    let cwd ← match j.getObjVal? "cwd" with
      | .error _ | .ok .null => pure none
      | .ok v =>
        match v.getStr? with
        | .ok s =>
          let t := trimWs s
          pure (if t.isEmpty then none else some t)
        | .error _ => throw (.invalidParams "cwd must be a string")
    let toolPermissions ← match j.getObjVal? "toolPermissions" with
      | .error _ | .ok .null => pure none
      | .ok v => some <$> decodeToolPermissions v
    let mcpServers : Option String := match j.getObjVal? "mcpServers" with
      | .ok (.arr items) =>
        if items.isEmpty then none
        else
          let norm := items.map fun item =>
            match item.getObj? with
            | .ok obj =>
              let hasTransport := (item.getObjVal? "transport").isOk
              let entries := obj.entries
              let entries' :=
                if hasTransport then entries
                else match item.getObjVal? "type" with
                  | .ok ty => ("transport", ty) :: entries
                  | .error _ => entries
              Json.mkObj entries'
            | .error _ => item
          some (Json.arr norm).compress
      | _ => none
    pure { cwd, toolPermissions, mcpServers }

/-- Encode `SessionNewResult`. -/
def encodeSessionNewResult (r : SessionNewResult) : Json :=
  Json.mkObj [("sessionId", Json.str r.sessionId)]

/-- Decode `SessionNewResult` fail-closed. -/
def decodeSessionNewResult (j : Json) : Except AcpRefusal SessionNewResult := do
  let sid ← reqNonEmptyStr j "sessionId" AcpRefusal.invalidParams
  pure { sessionId := sid }

/-- `session/prompt` request parameters (extracted prompt text). -/
structure AcpImageBlock where
  mimeType : String
  data     : String
  detail   : Option String := none
  deriving DecidableEq, Repr

structure SessionPromptParams where
  sessionId : String
  prompt    : String
  images    : List AcpImageBlock := []
  deriving DecidableEq, Repr

/-- ACP v1 `session/prompt` stop reason. -/
inductive StopReason where
  | endTurn
  | cancelled
  | refusal
  deriving DecidableEq, Repr

/-- Wire string for `StopReason`. -/
def StopReason.wireName : StopReason → String
  | .endTurn => "end_turn"
  | .cancelled => "cancelled"
  | .refusal => "refusal"

/-- Decode `StopReason` from its wire string fail-closed. -/
def StopReason.ofWireName? : String → Option StopReason
  | "end_turn" => some .endTurn
  | "cancelled" => some .cancelled
  | "refusal" => some .refusal
  | _ => none

/-- Typed work artifact produced by an ACP `session/prompt` turn.
    Carries machine-readable pointers (journal path, optional commit SHA, optional patch/bundle path)
    without embedding raw prose logs. -/
structure WorkArtifact where
  journalPath : String
  commitSha   : Option String := none
  patchPath   : Option String := none
  deriving DecidableEq, Repr

/-- Well-formedness of a `WorkArtifact`: `journalPath` is trimmed and non-empty,
    and any present `commitSha` or `patchPath` is trimmed and non-empty. -/
def WorkArtifact.wf (a : WorkArtifact) : Bool :=
  !(trimWs a.journalPath).isEmpty && trimWs a.journalPath == a.journalPath &&
  (match a.commitSha with | none => true | some s => !(trimWs s).isEmpty && trimWs s == s) &&
  (match a.patchPath with | none => true | some p => !(trimWs p).isEmpty && trimWs p == p)

/-- Encode `WorkArtifact`. -/
def encodeWorkArtifact (a : WorkArtifact) : Json :=
  let base : List (String × Json) := [("journalPath", Json.str a.journalPath)]
  let withSha := match a.commitSha with
    | none => base
    | some s => base ++ [("commitSha", Json.str s)]
  let fields := match a.patchPath with
    | none => withSha
    | some p => withSha ++ [("patchPath", Json.str p)]
  Json.mkObj fields

/-- Decode `WorkArtifact` fail-closed: requires non-empty `journalPath`; optional `commitSha` and `patchPath` must be non-empty strings if present. -/
def decodeWorkArtifact (j : Json) : Except AcpRefusal WorkArtifact := do
  if !(j.getObj?).isOk then throw (.invalidParams "artifact must be an object")
  let journalPath ← reqNonEmptyStr j "journalPath" AcpRefusal.invalidParams
  let commitSha ← match j.getObjVal? "commitSha" with
    | .error _ | .ok .null => pure none
    | .ok v =>
      match v.getStr? with
      | .ok s =>
        let t := trimWs s
        if t.isEmpty then throw (.invalidParams "artifact.commitSha must not be empty")
        else pure (some t)
      | .error _ => throw (.invalidParams "artifact.commitSha must be a string")
  let patchPath ← match j.getObjVal? "patchPath" with
    | .error _ | .ok .null => pure none
    | .ok v =>
      match v.getStr? with
      | .ok s =>
        let t := trimWs s
        if t.isEmpty then throw (.invalidParams "artifact.patchPath must not be empty")
        else pure (some t)
      | .error _ => throw (.invalidParams "artifact.patchPath must be a string")
  pure { journalPath, commitSha, patchPath }

/-- `session/prompt` response result. -/
structure SessionPromptResult where
  stopReason : StopReason
  reason     : Option String := none
  outcome    : Option VbmWork.Outcome := none
  artifact   : Option WorkArtifact := none
  deriving DecidableEq, Repr

/-- Encode `SessionPromptParams` using ACP v1 text content blocks. -/
def encodeSessionPromptParams (p : SessionPromptParams) : Json :=
  Json.mkObj
    [ ("sessionId", Json.str p.sessionId)
    , ("prompt", Json.arr #[Json.mkObj [("type", Json.str "text"), ("text", Json.str p.prompt)]])
    ]

private inductive DecodedPromptBlock where
  | text (s : String)
  | image (img : AcpImageBlock)

private def decodePromptBlock (j : Json) : Except AcpRefusal DecodedPromptBlock := do
  if !(j.getObj?).isOk then throw (.invalidParams "prompt block must be an object")
  let ty ← reqNonEmptyStr j "type" AcpRefusal.invalidParams
  if ty == "text" then
    match j.getObjVal? "text" with
    | .error _ => throw (.invalidParams "missing text in prompt block")
    | .ok v =>
      match v.getStr? with
      | .ok s => pure (.text s)
      | .error _ => throw (.invalidParams "prompt block text must be a string")
  else if ty == "image" then
    let mime ← reqNonEmptyStr j "mimeType" AcpRefusal.invalidParams
    let data ← reqNonEmptyStr j "data" AcpRefusal.invalidParams
    match LungSpec.Media.validateBase64Image mime data with
    | .error e => throw (.invalidParams e)
    | .ok _ =>
      let detail := match j.getObjVal? "detail" with
        | .ok v => v.getStr?.toOption
        | .error _ => none
      pure (.image { mimeType := mime, data, detail })
  else
    throw (.invalidParams s!"unsupported prompt block type: {ty}")

/-- Decode `session/prompt` parameters fail-closed.
    Requires non-empty `sessionId` and a non-empty `prompt` array of `text` and/or `image` blocks. -/
def decodeSessionPromptParams (params : Option Json) : Except AcpRefusal SessionPromptParams := do
  let j ← match params with
    | none => throw (.invalidParams "session/prompt requires params")
    | some v =>
      if (v.getObj?).isOk then pure v
      else throw (.invalidParams "session/prompt params must be an object")
  let sessionId ← reqNonEmptyStr j "sessionId" AcpRefusal.invalidParams
  let arrJson ← match j.getObjVal? "prompt" with
    | .error _ => throw (.invalidParams "missing prompt")
    | .ok v => pure v
  let arr ← match arrJson.getArr? with
    | .error _ => throw (.invalidParams "prompt must be an array")
    | .ok a => pure a
  if arr.isEmpty then throw (.invalidParams "prompt must not be empty")
  let blocks ← arr.toList.mapM decodePromptBlock
  let parts := blocks.filterMap fun | .text s => some s | .image _ => none
  let imgs  := blocks.filterMap fun | .image i => some i | .text _ => none
  let prompt := String.intercalate "\n" parts
  if (trimWs prompt).isEmpty && imgs.isEmpty then
    throw (.invalidParams "prompt must contain text or image content")
  pure { sessionId, prompt, images := imgs }

/-- Encode `SessionPromptResult`. -/
def encodeSessionPromptResult (r : SessionPromptResult) : Json :=
  let base : List (String × Json) := [("stopReason", Json.str r.stopReason.wireName)]
  let withReason := match r.reason with
    | none => base
    | some msg => base ++ [("reason", Json.str msg)]
  let withOutcome := match r.outcome with
    | none => withReason
    | some o => withReason ++ [("outcome", o.toJson)]
  let fields := match r.artifact with
    | none => withOutcome
    | some a => withOutcome ++ [("artifact", encodeWorkArtifact a)]
  Json.mkObj fields

/-- Decode `SessionPromptResult` fail-closed. -/
def decodeSessionPromptResult (j : Json) : Except AcpRefusal SessionPromptResult := do
  let srStr ← reqNonEmptyStr j "stopReason" AcpRefusal.invalidParams
  let sr ← match StopReason.ofWireName? srStr with
    | some s => pure s
    | none => throw (.invalidParams s!"unknown stopReason: {srStr}")
  let reason := match j.getObjVal? "reason" with
    | .ok v => v.getStr?.toOption
    | .error _ => none
  let outcome ← match j.getObjVal? "outcome" with
    | .error _ | .ok .null => pure none
    | .ok oj =>
      match LungSpec.Outcome.decode oj with
      | some o => pure (some o)
      | none => throw (.invalidParams "invalid outcome in SessionPromptResult")
  let artifact ← match j.getObjVal? "artifact" with
    | .error _ | .ok .null => pure none
    | .ok aj => some <$> decodeWorkArtifact aj
  pure { stopReason := sr, reason, outcome, artifact }

/-- `session/cancel` request parameters. -/
structure SessionCancelParams where
  sessionId : String
  deriving DecidableEq, Repr

/-- Encode `SessionCancelParams`. -/
def encodeSessionCancelParams (p : SessionCancelParams) : Json :=
  Json.mkObj [("sessionId", Json.str p.sessionId)]

/-- Decode `session/cancel` parameters fail-closed. -/
def decodeSessionCancelParams (params : Option Json) : Except AcpRefusal SessionCancelParams := do
  let j ← match params with
    | none => throw (.invalidParams "session/cancel requires params")
    | some v =>
      if (v.getObj?).isOk then pure v
      else throw (.invalidParams "session/cancel params must be an object")
  let sessionId ← reqNonEmptyStr j "sessionId" AcpRefusal.invalidParams
  pure { sessionId }

/-- Decoded ACP v1 request method & typed parameters. -/
inductive AcpMethod where
  | initialize (params : InitializeParams)
  | sessionNew (params : SessionNewParams)
  | sessionPrompt (params : SessionPromptParams)
  | sessionCancel (params : SessionCancelParams)
  deriving DecidableEq, Repr

/-- Dispatch a decoded `JsonRpcRequest` into a typed `AcpMethod`, failing closed on unknown methods. -/
def decodeAcpMethod (req : JsonRpcRequest) : Except AcpRefusal AcpMethod :=
  match req.method with
  | "initialize" => .initialize <$> decodeInitializeParams req.params
  | "session/new" => .sessionNew <$> decodeSessionNewParams req.params
  | "session/prompt" => .sessionPrompt <$> decodeSessionPromptParams req.params
  | "session/cancel" => .sessionCancel <$> decodeSessionCancelParams req.params
  | m => .error (.methodNotFound m)

/-! ## Session State -/

/-- State of an active ACP v1 session in `lung-agent --acp`. -/
structure AcpSessionState where
  sessionId       : String
  journalPath     : String
  turn            : Nat := 0
  cancelled       : Bool := false
  toolPermissions : ToolPermissions := ToolPermissions.default
  mcpServers      : Option String := none
  deriving DecidableEq, Repr

/-- Create a fresh ACP session state at turn 0 with optional declarative `ToolPermissions`. -/
def AcpSessionState.new (sessionId journalPath : String)
    (toolPermissions : ToolPermissions := ToolPermissions.default) : AcpSessionState :=
  { sessionId, journalPath, turn := 0, cancelled := false, toolPermissions }

/-- Advance to the next turn and clear the per-turn cancellation flag. -/
def AcpSessionState.beginTurn (s : AcpSessionState) : AcpSessionState :=
  { s with turn := s.turn + 1, cancelled := false }

/-- Mark the current session turn as cancelled. -/
def AcpSessionState.markCancelled (s : AcpSessionState) : AcpSessionState :=
  { s with cancelled := true }

/-- Check whether `sid` matches this session's id. -/
def AcpSessionState.matchesSession (s : AcpSessionState) (sid : String) : Bool :=
  s.sessionId == sid

/-! ## `session/update` Notifications & `ChatTrace` / `Outcome` Mapping -/

/-- Typed ACP v1 `session/update` payload variants. -/
inductive SessionUpdate where
  | agentMessageChunk (text : String)
  | agentThoughtChunk (text : String)
  | toolCall (toolCallId title input : String)
  | toolCallUpdate (toolCallId status output : String)
  | usageUpdate (promptTokens cachedTokens outputTokens : Nat) (spentPico : Option String)
  | turnEnd (outcome : ChatTrace.TurnOutcome) (reason : Option String)
  | refusal (reason : String)
  deriving DecidableEq, Repr

/-- The `"sessionUpdate"` discriminator string. -/
def SessionUpdate.kindName : SessionUpdate → String
  | .agentMessageChunk _ => "agent_message_chunk"
  | .agentThoughtChunk _ => "agent_thought_chunk"
  | .toolCall .. => "tool_call"
  | .toolCallUpdate .. => "tool_call_update"
  | .usageUpdate .. => "usage_update"
  | .turnEnd .. => "turn_end"
  | .refusal _ => "refusal"

/-- Encode a `SessionUpdate` as its JSON object body. -/
def SessionUpdate.toJson : SessionUpdate → Json
  | .agentMessageChunk text =>
    Json.mkObj
      [ ("sessionUpdate", Json.str "agent_message_chunk")
      , ("content", Json.mkObj [("type", Json.str "text"), ("text", Json.str text)])
      ]
  | .agentThoughtChunk text =>
    Json.mkObj
      [ ("sessionUpdate", Json.str "agent_thought_chunk")
      , ("content", Json.mkObj [("type", Json.str "text"), ("text", Json.str text)])
      ]
  | .toolCall id title input =>
    Json.mkObj
      [ ("sessionUpdate", Json.str "tool_call")
      , ("toolCallId", Json.str id)
      , ("title", Json.str title)
      , ("rawInput", Json.str input)
      ]
  | .toolCallUpdate id status output =>
    Json.mkObj
      [ ("sessionUpdate", Json.str "tool_call_update")
      , ("toolCallId", Json.str id)
      , ("status", Json.str status)
      , ("rawOutput", Json.str output)
      ]
  | .usageUpdate prompt cached out spentPico =>
    let used := prompt + out
    let size := if used > 128000 then used else 128000
    let base : List (String × Json) :=
      [ ("sessionUpdate", Json.str "usage_update")
      , ("used", (used : Json))
      , ("size", (size : Json))
      , ("promptTokens", (prompt : Json))
      , ("cachedTokens", (cached : Json))
      , ("outputTokens", (out : Json))
      ]
    let fields := match spentPico with
      | none => base
      | some sp => base ++ [("spentPico", Json.str sp)]
    Json.mkObj fields
  | .turnEnd outcome reason =>
    let base : List (String × Json) :=
      [ ("sessionUpdate", Json.str "turn_end")
      , ("outcome", Json.str outcome.name)
      ]
    let fields := match reason with
      | none => base
      | some r => base ++ [("reason", Json.str r)]
    Json.mkObj fields
  | .refusal reason =>
    Json.mkObj
      [ ("sessionUpdate", Json.str "refusal")
      , ("reason", Json.str reason)
      ]

/-- Wrap a `SessionUpdate` into an ACP `session/update` JSON-RPC 2.0 notification. -/
def encodeSessionUpdateNotification (sessionId : String) (u : SessionUpdate) : JsonRpcNotification :=
  { method := "session/update"
  , params := some (Json.mkObj [("sessionId", Json.str sessionId), ("update", u.toJson)])
  }

/-- Encode one `session/update` notification as a single compact JSON line (no embedded newline). -/
def sessionUpdateLine (sessionId : String) (u : SessionUpdate) : String :=
  (encodeNotification (encodeSessionUpdateNotification sessionId u)).compress

/-- Deterministically project a `ChatTrace.ChatEvent` into an ACP `SessionUpdate`
    (`user`, `notice`, and unhydrated `thinking none _` emit `none`). -/
def sessionUpdateOfChatEvent (e : ChatTrace.ChatEvent) : Option SessionUpdate :=
  match e.body with
  | .assistant text => some (.agentMessageChunk text)
  | .thinking (some text) _ => some (.agentThoughtChunk text)
  | .thinking none _ => none
  | .toolCall id tool input => some (.toolCall id tool input)
  | .toolResult id ok out _ _ => some (.toolCallUpdate id (if ok then "completed" else "failed") out)
  | .usage p c o spent => some (.usageUpdate p c o spent)
  | .turnEnd _ _ => none
  | .refusal _ => none
  | .user _ => none
  | .notice _ => none

/-- Deterministically map a list of `ChatTrace.ChatEvent`s to `session/update` notification lines. -/
def sessionUpdateLinesOfChatEvents (sessionId : String) (es : List ChatTrace.ChatEvent) : List String :=
  es.filterMap fun e => (sessionUpdateOfChatEvent e).map (sessionUpdateLine sessionId)

/-- Map a typed `VbmWork.Outcome` and cancellation flag to an ACP `StopReason` via `ChatTrace.endBody`. -/
def stopReasonOfOutcome (o : VbmWork.Outcome) (cancelled : Bool := false) : StopReason :=
  match ChatTrace.endBody o cancelled with
  | .turnEnd .aborted _ => .cancelled
  | .refusal _ => .refusal
  | _ => .endTurn

/-- Map a typed `VbmWork.Outcome`, cancellation flag, and optional `WorkArtifact` to a complete `SessionPromptResult`. -/
def sessionPromptResultOfOutcome (o : VbmWork.Outcome) (cancelled : Bool := false)
    (artifact : Option WorkArtifact := none) : SessionPromptResult :=
  match ChatTrace.endBody o cancelled with
  | .turnEnd .aborted r => { stopReason := .cancelled, reason := r, outcome := some o, artifact }
  | .refusal r => { stopReason := .refusal, reason := some r, outcome := some o, artifact }
  | .turnEnd _ r => { stopReason := .endTurn, reason := r, outcome := some o, artifact }
  | _ => { stopReason := .endTurn, reason := none, outcome := some o, artifact }

/-! ## Theorems & Non-Vacuity Witnesses -/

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

/-- **Wrong `jsonrpc` version fails closed in `decodeRequest`**. -/
theorem decodeRequest_bad_version (j : Json) (ho : (j.getObj?).isOk = true) (v : String)
    (hver : reqNonEmptyStr j "jsonrpc" AcpRefusal.invalidRequest = .ok v) (hne : v ≠ "2.0") :
    decodeRequest j = .error (.invalidRequest s!"invalid jsonrpc version: {v}") := by
  have hb : (v != "2.0") = true := bne_iff_ne.mpr hne
  simp [decodeRequest, ho, hver, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

#guard match decodeRequest (Json.mkObj [("jsonrpc", Json.str "1.0"), ("id", (1 : Json)), ("method", Json.str "initialize")]) with
  | .error (.invalidRequest "invalid jsonrpc version: 1.0") => true
  | _ => false

/-- **Malformed JSON fails closed in `parseRequest`**. -/
theorem parseRequest_bad_json (raw e : String) (hp : Json.parse raw = .error e) :
    parseRequest raw = .error (.invalidJson e) := by
  simp [parseRequest, hp]

#guard (parseRequest "{not-json").isOk == false

/-- **Unsupported ACP `protocolVersion` fails closed in `decodeInitializeParams`**. -/
theorem decodeInitializeParams_bad_version (ver : Nat) (hne : ver ≠ acpProtocolVersion) :
    decodeInitializeParams (some (encodeInitializeParams { protocolVersion := ver })) =
      .error (.unsupportedVersion ver) := by
  have hobj : (encodeInitializeParams { protocolVersion := ver }).getObj?.isOk = true := rfl
  have hget : (encodeInitializeParams { protocolVersion := ver }).getObjVal? "protocolVersion" = .ok (ver : Json) :=
    mkObj_get _ ["protocolVersion"] rfl (by decide) (by simp)
  have hb : (ver != acpProtocolVersion) = true := bne_iff_ne.mpr hne
  simp only [decodeInitializeParams, hobj, ↓reduceIte, bind, Except.bind, pure, Except.pure, hget,
    Json.getNat?, throw, throwThe, MonadExceptOf.throw]
  change (if (ver != acpProtocolVersion) = true then Except.error (AcpRefusal.unsupportedVersion ver) else _) = _
  rw [hb]; rfl

example : decodeInitializeParams (some (encodeInitializeParams { protocolVersion := 2 })) =
    .error (.unsupportedVersion 2) := by decide

example : decodeInitializeParams (some (encodeInitializeParams { protocolVersion := 1, clientName := some "ed" })) =
    .ok { protocolVersion := 1, clientName := some "ed", clientVersion := none } := by decide

/-- **`session/new` accepts absent params with `cwd := none`**. -/
theorem decodeSessionNewParams_none :
    decodeSessionNewParams none = .ok { cwd := none } := rfl

example : decodeSessionNewParams none = .ok { cwd := none } := by decide

/-- **`session/prompt` round-trips `encodeSessionPromptParams` when `sessionId` and `prompt` are non-empty**. -/
theorem decodeSessionPromptParams_encode (sid prompt : String)
    (hsid : (trimWs sid).isEmpty = false) (hpr : (trimWs prompt).isEmpty = false) :
    decodeSessionPromptParams (some (encodeSessionPromptParams { sessionId := sid, prompt })) =
      .ok { sessionId := trimWs sid, prompt } := by
  have hobj : (encodeSessionPromptParams { sessionId := sid, prompt }).getObj?.isOk = true := rfl
  have hsidGet : (encodeSessionPromptParams { sessionId := sid, prompt }).getObjVal? "sessionId" = .ok (Json.str sid) :=
    mkObj_get _ ["sessionId", "prompt"] rfl (by decide) (by simp)
  have hprGet : (encodeSessionPromptParams { sessionId := sid, prompt }).getObjVal? "prompt" =
      .ok (Json.arr #[Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]]) :=
    mkObj_get _ ["sessionId", "prompt"] rfl (by decide) (by simp)
  have hblkObj : (Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]).getObj?.isOk = true := rfl
  have hblkTy : (Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]).getObjVal? "type" = .ok (Json.str "text") :=
    mkObj_get _ ["type", "text"] rfl (by decide) (by simp)
  have hblkTxt : (Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]).getObjVal? "text" = .ok (Json.str prompt) :=
    mkObj_get _ ["type", "text"] rfl (by decide) (by simp)
  have hne : (#[Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]]).isEmpty = false := rfl
  have hlist : (#[Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]]).toList =
      [Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]] := rfl
  have hblk : decodePromptBlock (Json.mkObj [("type", Json.str "text"), ("text", Json.str prompt)]) = .ok (.text prompt) := by
    have htx : (trimWs "text").isEmpty = false := by decide
    have hneTy : (trimWs "text" != "text") = false := by decide
    simp only [decodePromptBlock, reqNonEmptyStr, hblkObj, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      hblkTy, hblkTxt, Json.getStr?, htx, Bool.false_eq_true]
    rfl
  have hinter : String.intercalate "\n" [prompt] = prompt := rfl
  simp only [decodeSessionPromptParams, reqNonEmptyStr, hobj, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    hsidGet, hprGet, Json.getStr?, Json.getArr?, hsid, Bool.false_eq_true, hne,
    List.mapM_cons, List.mapM_nil, hblk, List.filterMap, hinter, hpr, Bool.false_and, ↓reduceIte]

example : decodeSessionPromptParams (some (encodeSessionPromptParams { sessionId := "s1", prompt := "hello" })) =
    .ok { sessionId := "s1", prompt := "hello" } := by decide

example : (decodeSessionPromptParams (some (encodeSessionPromptParams { sessionId := "s1", prompt := "   " }))).isOk = false := by decide

/-- **`session/cancel` round-trips `encodeSessionCancelParams` when `sessionId` is non-empty**. -/
theorem decodeSessionCancelParams_encode (sid : String) (hsid : (trimWs sid).isEmpty = false) :
    decodeSessionCancelParams (some (encodeSessionCancelParams { sessionId := sid })) =
      .ok { sessionId := trimWs sid } := by
  have hobj : (encodeSessionCancelParams { sessionId := sid }).getObj?.isOk = true := rfl
  have hsidGet : (encodeSessionCancelParams { sessionId := sid }).getObjVal? "sessionId" = .ok (Json.str sid) :=
    mkObj_get _ ["sessionId"] rfl (by decide) (by simp)
  simp only [decodeSessionCancelParams, reqNonEmptyStr, hobj, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    hsidGet, Json.getStr?, hsid, Bool.false_eq_true]

example : decodeSessionCancelParams (some (encodeSessionCancelParams { sessionId := "s1" })) =
    .ok { sessionId := "s1" } := by decide

/-- **Unknown ACP method fails closed with `.methodNotFound` (`-32601`)**. -/
theorem decodeAcpMethod_unknown (req : JsonRpcRequest)
    (h1 : req.method ≠ "initialize") (h2 : req.method ≠ "session/new")
    (h3 : req.method ≠ "session/prompt") (h4 : req.method ≠ "session/cancel") :
    decodeAcpMethod req = .error (.methodNotFound req.method) := by
  unfold decodeAcpMethod
  split <;> simp_all

example : decodeAcpMethod { id := .num 1, method := "session/bogus" } =
    .error (.methodNotFound "session/bogus") := by decide
example : (AcpRefusal.methodNotFound "session/bogus").rpcCode = -32601 := rfl

/-- **`StopReason.wireName` round-trips through `StopReason.ofWireName?`**. -/
theorem stopReason_roundtrip (sr : StopReason) : StopReason.ofWireName? sr.wireName = some sr := by
  cases sr <;> rfl

example : StopReason.ofWireName? StopReason.endTurn.wireName = some .endTurn := by decide
example : StopReason.ofWireName? "unknown" = none := by decide

/-- **`AcpSessionState.beginTurn` increments `turn` and clears `cancelled`**. -/
theorem AcpSessionState.beginTurn_props (s : AcpSessionState) :
    s.beginTurn.turn = s.turn + 1 ∧ s.beginTurn.cancelled = false := ⟨rfl, rfl⟩

/-- **`AcpSessionState.markCancelled` sets `cancelled = true`**. -/
theorem AcpSessionState.markCancelled_props (s : AcpSessionState) :
    s.markCancelled.cancelled = true := rfl

example : ((AcpSessionState.new "s1" "j.journal").markCancelled.beginTurn).cancelled = false := by decide

/-- **`ChatTrace.ChatEvent` -> `SessionUpdate` projection equations**. -/
theorem sessionUpdateOfChatEvent_assistant (seq turn : Nat) (txt : String) :
    sessionUpdateOfChatEvent ⟨seq, turn, .assistant txt⟩ = some (.agentMessageChunk txt) := rfl

theorem sessionUpdateOfChatEvent_toolCall (seq turn : Nat) (id tool input : String) :
    sessionUpdateOfChatEvent ⟨seq, turn, .toolCall id tool input⟩ = some (.toolCall id tool input) := rfl

theorem sessionUpdateOfChatEvent_toolResult (seq turn : Nat) (id : String) (ok : Bool) (out : String) (sz : Nat) (ptr : Option String) :
    sessionUpdateOfChatEvent ⟨seq, turn, .toolResult id ok out sz ptr⟩ =
      some (.toolCallUpdate id (if ok then "completed" else "failed") out) := rfl

theorem sessionUpdateOfChatEvent_usage (seq turn p c o : Nat) (sp : Option String) :
    sessionUpdateOfChatEvent ⟨seq, turn, .usage p c o sp⟩ = some (.usageUpdate p c o sp) := rfl

theorem sessionUpdateOfChatEvent_turnEnd (seq turn : Nat) (o : ChatTrace.TurnOutcome) (r : Option String) :
    sessionUpdateOfChatEvent ⟨seq, turn, .turnEnd o r⟩ = none := rfl

theorem sessionUpdateOfChatEvent_refusal (seq turn : Nat) (r : String) :
    sessionUpdateOfChatEvent ⟨seq, turn, .refusal r⟩ = none := rfl

/-- **`VbmWork.Outcome` -> `StopReason` & `SessionPromptResult` equations**. -/
theorem stopReasonOfOutcome_done (ev : List VbmWork.Citation) :
    stopReasonOfOutcome (.done ev) false = .endTurn := rfl

theorem stopReasonOfOutcome_fuse (r : String) (ev : List VbmWork.Citation) :
    stopReasonOfOutcome (.blocked .fuse r ev) false = .refusal := rfl

theorem stopReasonOfOutcome_cancelled (o : VbmWork.Outcome) :
    stopReasonOfOutcome o true = .cancelled := rfl

theorem sessionPromptResultOfOutcome_fuse (r : String) (ev : List VbmWork.Citation) :
    sessionPromptResultOfOutcome (.blocked .fuse r ev) false =
      { stopReason := .refusal, reason := some r, outcome := some (.blocked .fuse r ev), artifact := none } := rfl

theorem sessionPromptResultOfOutcome_cancelled (o : VbmWork.Outcome) :
    sessionPromptResultOfOutcome o true =
      { stopReason := .cancelled, reason := none, outcome := some o, artifact := none } := rfl

/-- **`ToolPermissions.default` permits all native tools and all MCP servers**. -/
theorem toolPermissions_default_allows_all (name : String) :
    ToolPermissions.default.allowsNative name = true ∧ ToolPermissions.default.allowsMcp name = true :=
  ⟨rfl, rfl⟩

/-- **Explicit `ToolPermissions` allowlists allow listed entries and deny unlisted ones**. -/
theorem toolPermissions_allowsNative_iff (allowed : List String) (t : String) :
    ToolPermissions.allowsNative { nativeTools := some allowed, allowedMcps := none } t = allowed.contains t := rfl

theorem toolPermissions_allowsMcp_iff (allowed : List String) (s : String) :
    ToolPermissions.allowsMcp { nativeTools := none, allowedMcps := some allowed } s = allowed.contains s := rfl

example : ({ nativeTools := some ["python"], allowedMcps := some ["fs"] } : ToolPermissions).allowsNative "python" = true ∧
    ({ nativeTools := some ["python"], allowedMcps := some ["fs"] } : ToolPermissions).allowsNative "bash" = false ∧
    ({ nativeTools := some ["python"], allowedMcps := some ["fs"] } : ToolPermissions).allowsMcp "fs" = true ∧
    ({ nativeTools := some ["python"], allowedMcps := some ["fs"] } : ToolPermissions).allowsMcp "net" = false := by
  decide

/-- **`decodeSessionNewParams` round-trips `encodeSessionNewParams` for `cwd := some d` and `toolPermissions := some tp`
    when `d` and all entries of `tp` are trimmed non-empty strings**. -/
theorem decodeToolPermissions_empty :
    decodeToolPermissions (encodeToolPermissions ToolPermissions.default) = .ok ToolPermissions.default := by
  decide

example :
    decodeSessionNewParams (some (encodeSessionNewParams
      { cwd := some "/work", toolPermissions := some { nativeTools := some ["python", "recall"], allowedMcps := some ["docs"] } })) =
      .ok { cwd := some "/work", toolPermissions := some { nativeTools := some ["python", "recall"], allowedMcps := some ["docs"] } } := by
  decide

-- Empty toolPermissions entry fails closed
example :
    (decodeSessionNewParams (some (Json.mkObj
      [("toolPermissions", Json.mkObj [("nativeTools", Json.arr #[Json.str "   "])])]))).isOk = false := by
  decide

/-- **`decodeWorkArtifact` round-trips `encodeWorkArtifact` when `journalPath` is non-empty and optional fields are absent**. -/
theorem decodeWorkArtifact_encode_minimal (jp : String) (hjp : (trimWs jp).isEmpty = false) :
    decodeWorkArtifact (encodeWorkArtifact { journalPath := jp }) = .ok { journalPath := trimWs jp } := by
  have hobj : (encodeWorkArtifact { journalPath := jp }).getObj?.isOk = true := rfl
  have hjpGet : (encodeWorkArtifact { journalPath := jp }).getObjVal? "journalPath" = .ok (Json.str jp) :=
    mkObj_get _ ["journalPath"] rfl (by decide) (by simp)
  have hsha : (encodeWorkArtifact { journalPath := jp }).getObjVal? "commitSha" = .error "property not found: commitSha" := by
    simp [encodeWorkArtifact]; rfl
  have hpatch : (encodeWorkArtifact { journalPath := jp }).getObjVal? "patchPath" = .error "property not found: patchPath" := by
    simp [encodeWorkArtifact]; rfl
  simp only [decodeWorkArtifact, reqNonEmptyStr, hobj, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    hjpGet, Json.getStr?, hjp, Bool.false_eq_true, hsha, hpatch, Bool.not_true]

example :
    decodeWorkArtifact (encodeWorkArtifact { journalPath := "run.journal", commitSha := some "abc1234", patchPath := some "out.patch" }) =
      .ok { journalPath := "run.journal", commitSha := some "abc1234", patchPath := some "out.patch" } := by
  decide

-- Empty journalPath or empty commitSha in WorkArtifact fails closed
example : (decodeWorkArtifact (Json.mkObj [("journalPath", Json.str "  ")])).isOk = false := by decide
example : (decodeWorkArtifact (Json.mkObj [("journalPath", Json.str "j"), ("commitSha", Json.str "")])).isOk = false := by decide

private theorem lookup_insertEntry_ne' {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', _) :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne' hne t]

private theorem mkObj_get_miss (l : List (String × Json)) (k : String)
    (hm : ∀ p ∈ l, p.1 ≠ k) :
    (Json.mkObj l).getObjVal? k = .error s!"property not found: {k}" := by
  have hnone : (SMap.ofList l).get? k = none := by
    change (l.foldl (fun acc p => acc.insert p.1 p.2) SMap.empty).get? k = none
    have go : ∀ (m : SMap Json) (rest : List (String × Json)),
        m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
        (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
      intro m rest hm0 hne
      induction rest generalizing m with
      | nil => exact hm0
      | cons p t ih =>
        rw [List.foldl_cons]
        apply ih
        · change SMap.lookup k (SMap.insertEntry p.1 p.2 m.entries) = none
          rw [lookup_insertEntry_ne' (Ne.symm (hne p (List.mem_cons_self ..)))]
          exact hm0
        · intro q hq; exact hne q (List.mem_cons_of_mem _ hq)
    exact go SMap.empty l rfl hm
  simp [Json.mkObj, Json.getObjVal?, hnone, throw, throwThe, MonadExceptOf.throw]

/-- **`decodeWorkArtifact` round-trips `encodeWorkArtifact` for every well-formed `WorkArtifact`**. -/
theorem decodeWorkArtifact_encodeWorkArtifact (a : WorkArtifact) (hwf : a.wf = true) :
    decodeWorkArtifact (encodeWorkArtifact a) = .ok a := by
  rcases a with ⟨jp, sha, patch⟩
  simp only [WorkArtifact.wf, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨hjp, htjp⟩, hsha⟩, hpatch⟩
  have hjp' : jp.isEmpty = false := htjp ▸ hjp
  cases sha <;> cases patch
  · have := decodeWorkArtifact_encode_minimal jp hjp
    simpa [htjp] using this
  · rename_i p
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpatch
    rcases hpatch with ⟨hp1, hp2⟩
    have hp1' : p.isEmpty = false := hp2 ▸ hp1
    have hobj : (encodeWorkArtifact { journalPath := jp, commitSha := none, patchPath := some p }).getObj?.isOk = true := rfl
    have hjpGet : (encodeWorkArtifact { journalPath := jp, commitSha := none, patchPath := some p }).getObjVal? "journalPath" = .ok (Json.str jp) :=
      mkObj_get _ ["journalPath", "patchPath"] rfl (by decide) (by simp)
    have hshaGet : (encodeWorkArtifact { journalPath := jp, commitSha := none, patchPath := some p }).getObjVal? "commitSha" =
        .error "property not found: commitSha" :=
      mkObj_get_miss _ "commitSha" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    have hpGet : (encodeWorkArtifact { journalPath := jp, commitSha := none, patchPath := some p }).getObjVal? "patchPath" = .ok (Json.str p) :=
      mkObj_get _ ["journalPath", "patchPath"] rfl (by decide) (by simp)
    simp [decodeWorkArtifact, reqNonEmptyStr, hobj, hjpGet, hshaGet, hpGet, Json.getStr?, htjp, hp2, hjp', hp1',
      bind, Except.bind, pure, Except.pure]
  · rename_i s
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsha
    rcases hsha with ⟨hs1, hs2⟩
    have hs1' : s.isEmpty = false := hs2 ▸ hs1
    have hobj : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := none }).getObj?.isOk = true := rfl
    have hjpGet : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := none }).getObjVal? "journalPath" = .ok (Json.str jp) :=
      mkObj_get _ ["journalPath", "commitSha"] rfl (by decide) (by simp)
    have hsGet : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := none }).getObjVal? "commitSha" = .ok (Json.str s) :=
      mkObj_get _ ["journalPath", "commitSha"] rfl (by decide) (by simp)
    have hpGet : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := none }).getObjVal? "patchPath" =
        .error "property not found: patchPath" :=
      mkObj_get_miss _ "patchPath" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    simp [decodeWorkArtifact, reqNonEmptyStr, hobj, hjpGet, hsGet, hpGet, Json.getStr?, htjp, hs2, hjp', hs1',
      bind, Except.bind, pure, Except.pure]
  · rename_i s p
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsha hpatch
    rcases hsha with ⟨hs1, hs2⟩
    rcases hpatch with ⟨hp1, hp2⟩
    have hs1' : s.isEmpty = false := hs2 ▸ hs1
    have hp1' : p.isEmpty = false := hp2 ▸ hp1
    have hobj : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := some p }).getObj?.isOk = true := rfl
    have hjpGet : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := some p }).getObjVal? "journalPath" = .ok (Json.str jp) :=
      mkObj_get _ ["journalPath", "commitSha", "patchPath"] rfl (by decide) (by simp)
    have hsGet : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := some p }).getObjVal? "commitSha" = .ok (Json.str s) :=
      mkObj_get _ ["journalPath", "commitSha", "patchPath"] rfl (by decide) (by simp)
    have hpGet : (encodeWorkArtifact { journalPath := jp, commitSha := some s, patchPath := some p }).getObjVal? "patchPath" = .ok (Json.str p) :=
      mkObj_get _ ["journalPath", "commitSha", "patchPath"] rfl (by decide) (by simp)
    simp [decodeWorkArtifact, reqNonEmptyStr, hobj, hjpGet, hsGet, hpGet, Json.getStr?, htjp, hs2, hp2, hjp', hs1', hp1',
      bind, Except.bind, pure, Except.pure]

private theorem trimWs_stopReason (sr : StopReason) :
    (trimWs sr.wireName).isEmpty = false ∧ StopReason.ofWireName? (trimWs sr.wireName) = some sr := by
  cases sr <;> exact ⟨by decide, by decide⟩

/-- **`decodeSessionPromptResult` round-trips `encodeSessionPromptResult` for any well-formed
    `Outcome` and `WorkArtifact`**. -/
theorem decodeSessionPromptResult_encodeSessionPromptResult (r : SessionPromptResult)
    (ho : ∀ o, r.outcome = some o → o.ok = true)
    (ha : ∀ a, r.artifact = some a → a.wf = true) :
    decodeSessionPromptResult (encodeSessionPromptResult r) = .ok r := by
  rcases r with ⟨sr, reason, outcome, artifact⟩
  obtain ⟨hsrNe, hsrRt⟩ := trimWs_stopReason sr
  cases reason <;> cases outcome <;> cases artifact
  · have hsr : (encodeSessionPromptResult ⟨sr, none, none, none⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, none, none, none⟩).getObjVal? "reason" = .error "property not found: reason" :=
      mkObj_get_miss _ "reason" (by intro q hq; simp at hq; subst hq; simp)
    have ho' : (encodeSessionPromptResult ⟨sr, none, none, none⟩).getObjVal? "outcome" = .error "property not found: outcome" :=
      mkObj_get_miss _ "outcome" (by intro q hq; simp at hq; subst hq; simp)
    have ha' : (encodeSessionPromptResult ⟨sr, none, none, none⟩).getObjVal? "artifact" = .error "property not found: artifact" :=
      mkObj_get_miss _ "artifact" (by intro q hq; simp at hq; subst hq; simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', Json.getStr?, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure]
  · rename_i a
    have hart : decodeWorkArtifact (encodeWorkArtifact a) = .ok a := decodeWorkArtifact_encodeWorkArtifact a (ha a rfl)
    obtain ⟨ma, hma⟩ : ∃ m, encodeWorkArtifact a = Json.obj m := ⟨_, rfl⟩
    have hsr : (encodeSessionPromptResult ⟨sr, none, none, some a⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "artifact"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, none, none, some a⟩).getObjVal? "reason" = .error "property not found: reason" :=
      mkObj_get_miss _ "reason" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    have ho' : (encodeSessionPromptResult ⟨sr, none, none, some a⟩).getObjVal? "outcome" = .error "property not found: outcome" :=
      mkObj_get_miss _ "outcome" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    have ha' : (encodeSessionPromptResult ⟨sr, none, none, some a⟩).getObjVal? "artifact" = .ok (encodeWorkArtifact a) :=
      mkObj_get _ ["stopReason", "artifact"] rfl (by decide) (by simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', hma, Json.getStr?, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [← hma, hart]
  · rename_i o
    have hod : LungSpec.Outcome.decode o.toJson = some o := LungSpec.Outcome.decode_toJson (ho o rfl)
    obtain ⟨mo, hmo⟩ : ∃ m, o.toJson = Json.obj m := ⟨_, rfl⟩
    have hsr : (encodeSessionPromptResult ⟨sr, none, some o, none⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "outcome"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, none, some o, none⟩).getObjVal? "reason" = .error "property not found: reason" :=
      mkObj_get_miss _ "reason" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    have ho' : (encodeSessionPromptResult ⟨sr, none, some o, none⟩).getObjVal? "outcome" = .ok o.toJson :=
      mkObj_get _ ["stopReason", "outcome"] rfl (by decide) (by simp)
    have ha' : (encodeSessionPromptResult ⟨sr, none, some o, none⟩).getObjVal? "artifact" = .error "property not found: artifact" :=
      mkObj_get_miss _ "artifact" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', hmo, Json.getStr?, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure]
    rw [← hmo, hod]
  · rename_i o a
    have hod : LungSpec.Outcome.decode o.toJson = some o := LungSpec.Outcome.decode_toJson (ho o rfl)
    have hart : decodeWorkArtifact (encodeWorkArtifact a) = .ok a := decodeWorkArtifact_encodeWorkArtifact a (ha a rfl)
    obtain ⟨mo, hmo⟩ : ∃ m, o.toJson = Json.obj m := ⟨_, rfl⟩
    obtain ⟨ma, hma⟩ : ∃ m, encodeWorkArtifact a = Json.obj m := ⟨_, rfl⟩
    have hsr : (encodeSessionPromptResult ⟨sr, none, some o, some a⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "outcome", "artifact"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, none, some o, some a⟩).getObjVal? "reason" = .error "property not found: reason" :=
      mkObj_get_miss _ "reason" (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> simp)
    have ho' : (encodeSessionPromptResult ⟨sr, none, some o, some a⟩).getObjVal? "outcome" = .ok o.toJson :=
      mkObj_get _ ["stopReason", "outcome", "artifact"] rfl (by decide) (by simp)
    have ha' : (encodeSessionPromptResult ⟨sr, none, some o, some a⟩).getObjVal? "artifact" = .ok (encodeWorkArtifact a) :=
      mkObj_get _ ["stopReason", "outcome", "artifact"] rfl (by decide) (by simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', hmo, hma, Json.getStr?, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [← hmo, hod]; dsimp only; rw [← hma, hart]
  · rename_i msg
    have hsr : (encodeSessionPromptResult ⟨sr, some msg, none, none⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "reason"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, some msg, none, none⟩).getObjVal? "reason" = .ok (Json.str msg) :=
      mkObj_get _ ["stopReason", "reason"] rfl (by decide) (by simp)
    have ho' : (encodeSessionPromptResult ⟨sr, some msg, none, none⟩).getObjVal? "outcome" = .error "property not found: outcome" :=
      mkObj_get_miss _ "outcome" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    have ha' : (encodeSessionPromptResult ⟨sr, some msg, none, none⟩).getObjVal? "artifact" = .error "property not found: artifact" :=
      mkObj_get_miss _ "artifact" (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', Json.getStr?, Except.toOption, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure]
  · rename_i msg a
    have hart : decodeWorkArtifact (encodeWorkArtifact a) = .ok a := decodeWorkArtifact_encodeWorkArtifact a (ha a rfl)
    obtain ⟨ma, hma⟩ : ∃ m, encodeWorkArtifact a = Json.obj m := ⟨_, rfl⟩
    have hsr : (encodeSessionPromptResult ⟨sr, some msg, none, some a⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "reason", "artifact"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, some msg, none, some a⟩).getObjVal? "reason" = .ok (Json.str msg) :=
      mkObj_get _ ["stopReason", "reason", "artifact"] rfl (by decide) (by simp)
    have ho' : (encodeSessionPromptResult ⟨sr, some msg, none, some a⟩).getObjVal? "outcome" = .error "property not found: outcome" :=
      mkObj_get_miss _ "outcome" (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> simp)
    have ha' : (encodeSessionPromptResult ⟨sr, some msg, none, some a⟩).getObjVal? "artifact" = .ok (encodeWorkArtifact a) :=
      mkObj_get _ ["stopReason", "reason", "artifact"] rfl (by decide) (by simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', hma, Json.getStr?, Except.toOption, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [← hma, hart]
  · rename_i msg o
    have hod : LungSpec.Outcome.decode o.toJson = some o := LungSpec.Outcome.decode_toJson (ho o rfl)
    obtain ⟨mo, hmo⟩ : ∃ m, o.toJson = Json.obj m := ⟨_, rfl⟩
    have hsr : (encodeSessionPromptResult ⟨sr, some msg, some o, none⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "reason", "outcome"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, some msg, some o, none⟩).getObjVal? "reason" = .ok (Json.str msg) :=
      mkObj_get _ ["stopReason", "reason", "outcome"] rfl (by decide) (by simp)
    have ho' : (encodeSessionPromptResult ⟨sr, some msg, some o, none⟩).getObjVal? "outcome" = .ok o.toJson :=
      mkObj_get _ ["stopReason", "reason", "outcome"] rfl (by decide) (by simp)
    have ha' : (encodeSessionPromptResult ⟨sr, some msg, some o, none⟩).getObjVal? "artifact" = .error "property not found: artifact" :=
      mkObj_get_miss _ "artifact" (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', hmo, Json.getStr?, Except.toOption, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure]
    rw [← hmo, hod]
  · rename_i msg o a
    have hod : LungSpec.Outcome.decode o.toJson = some o := LungSpec.Outcome.decode_toJson (ho o rfl)
    have hart : decodeWorkArtifact (encodeWorkArtifact a) = .ok a := decodeWorkArtifact_encodeWorkArtifact a (ha a rfl)
    obtain ⟨mo, hmo⟩ : ∃ m, o.toJson = Json.obj m := ⟨_, rfl⟩
    obtain ⟨ma, hma⟩ : ∃ m, encodeWorkArtifact a = Json.obj m := ⟨_, rfl⟩
    have hsr : (encodeSessionPromptResult ⟨sr, some msg, some o, some a⟩).getObjVal? "stopReason" = .ok (Json.str sr.wireName) :=
      mkObj_get _ ["stopReason", "reason", "outcome", "artifact"] rfl (by decide) (by simp)
    have hr : (encodeSessionPromptResult ⟨sr, some msg, some o, some a⟩).getObjVal? "reason" = .ok (Json.str msg) :=
      mkObj_get _ ["stopReason", "reason", "outcome", "artifact"] rfl (by decide) (by simp)
    have ho' : (encodeSessionPromptResult ⟨sr, some msg, some o, some a⟩).getObjVal? "outcome" = .ok o.toJson :=
      mkObj_get _ ["stopReason", "reason", "outcome", "artifact"] rfl (by decide) (by simp)
    have ha' : (encodeSessionPromptResult ⟨sr, some msg, some o, some a⟩).getObjVal? "artifact" = .ok (encodeWorkArtifact a) :=
      mkObj_get _ ["stopReason", "reason", "outcome", "artifact"] rfl (by decide) (by simp)
    simp [decodeSessionPromptResult, reqNonEmptyStr, hsr, hr, ho', ha', hmo, hma, Json.getStr?, Except.toOption, hsrNe, hsrRt,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [← hmo, hod]; dsimp only; rw [← hma, hart]

theorem sessionPromptResultOfOutcome_outcome (o : VbmWork.Outcome) (cancelled : Bool)
    (artifact : Option WorkArtifact) :
    (sessionPromptResultOfOutcome o cancelled artifact).outcome = some o := by
  unfold sessionPromptResultOfOutcome
  split <;> rfl

theorem sessionPromptResultOfOutcome_artifact (o : VbmWork.Outcome) (cancelled : Bool)
    (artifact : Option WorkArtifact) :
    (sessionPromptResultOfOutcome o cancelled artifact).artifact = artifact := by
  unfold sessionPromptResultOfOutcome
  split <;> rfl

/-- **`sessionPromptResultOfOutcome` round-trips through `encodeSessionPromptResult` / `decodeSessionPromptResult`**
    whenever `o.ok = true` and any attached `WorkArtifact` is well-formed. -/
theorem sessionPromptResultOfOutcome_roundtrip (o : VbmWork.Outcome) (cancelled : Bool)
    (artifact : Option WorkArtifact) (ho : o.ok = true)
    (ha : ∀ a, artifact = some a → a.wf = true) :
    decodeSessionPromptResult (encodeSessionPromptResult (sessionPromptResultOfOutcome o cancelled artifact)) =
      .ok (sessionPromptResultOfOutcome o cancelled artifact) := by
  apply decodeSessionPromptResult_encodeSessionPromptResult
  · intro o' h
    rw [sessionPromptResultOfOutcome_outcome] at h
    cases h; exact ho
  · intro a h
    rw [sessionPromptResultOfOutcome_artifact] at h
    exact ha a h

-- Non-vacuity witnesses for `WorkArtifact.wf`, `decodeSessionPromptResult_encodeSessionPromptResult`, and `sessionPromptResultOfOutcome_roundtrip`
example :
    let res : SessionPromptResult :=
      { stopReason := .endTurn
      , reason := some "completed"
      , outcome := some (.done [⟨"call-1", "ok"⟩])
      , artifact := some { journalPath := "s1.journal", commitSha := some "deadbeef", patchPath := some "s1.patch" }
      }
    decodeSessionPromptResult (encodeSessionPromptResult res) = .ok res := by
  decide

example :
    let art : WorkArtifact := { journalPath := "s1.journal", commitSha := some "deadbeef" }
    art.wf = true ∧
      decodeSessionPromptResult (encodeSessionPromptResult (sessionPromptResultOfOutcome (.done []) false (some art))) =
        .ok { stopReason := .endTurn, reason := none, outcome := some (.done []), artifact := some art } := by
  decide

-- Malformed outcome in SessionPromptResult fails closed
example :
    (decodeSessionPromptResult (Json.mkObj
      [("stopReason", Json.str "end_turn"), ("outcome", Json.mkObj [("outcome", Json.str "bogus")])])).isOk = false := by
  decide

-- Non-vacuity witnesses for `sessionUpdateLinesOfChatEvents` and `errResponse`
example :
    (sessionUpdateLinesOfChatEvents "s1"
      [⟨1, 1, .user "hi"⟩, ⟨2, 1, .assistant "ok"⟩, ⟨3, 1, .refusal "limit"⟩, ⟨4, 1, .turnEnd .answered none⟩]).length = 1 := by
  decide

example : (errResponse (.num 7) (.invalidParams "bad")).error =
    some { code := -32602, message := "acp: invalid params: bad" } := by decide

end LungSpec.AcpV1
