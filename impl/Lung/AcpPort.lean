import LeanJson.Compat
import LungSpec.AcpV1
import LungSpec.AcpCancel
import LungSpec.Media
import VbmJournal.Sha256
import LungSpec.ChatTrace

/-! # `Lung.AcpPort`: ACP v1 stdio JSON-RPC 2.0 adapter and offline `selfTest` (I-20 A1 / I-26 D4+D6)

Thin I/O boundary over `LungSpec.AcpV1` (decision 0081):
* **Newline-delimited JSON-RPC 2.0 stdio server (`serveWith`, `serveStdio`)**:
  reads stdin line-by-line (skipping blank lines until EOF), parses and validates each request
  via `LungSpec.AcpV1.parseRequest` and `LungSpec.AcpV1.decodeAcpMethod`, dispatches
  `initialize`, `session/new`, `session/prompt`, and `session/cancel` over injectable
  session/prompt/journal callbacks (`AcpHandlers`), streams `session/update` notifications
  incrementally (or via `sessionUpdateLinesOfChatEvents`) and flushes stdout after every line.
* **Fail-closed error handling**:
  malformed JSON (`-32700`), invalid JSON-RPC (`-32600`), unknown method (`-32601`),
  unsupported `protocolVersion` / invalid params / unknown `sessionId` (`-32602`), and
  handler errors (`-32603`) produce deterministic JSON-RPC 2.0 error responses without crashing
  the stdio loop. (When JSON parsing fails and no `id` is recoverable, `id := .num 0` is used.)
* **`selfTest`**: offline conformance suite (auto-registered in `lung-check` via
  `scripts/gen-aggregates.sh`) exercising `initialize`, `session/new`, `session/prompt`
  (with live `session/update` streaming and `end_turn`), multi-turn continuation,
  `session/cancel` -> `cancelled`, spend refusal -> `refusal`, and fail-closed JSON-RPC errors.

Wired into `Lung/CoreMain.lean` (`runAcpServer` -> `Lung.AcpPort.serveStdio`).
Generic: names no machine, network address, project, forge, or person. -/

namespace Lung.AcpPort

open LeanJson.Compat
open LungSpec.AcpV1 LungSpec.AcpCancel

/-- Result of running one `session/prompt` turn against the agent core:
    the typed `VbmWork.Outcome`, whether the turn was cancelled, and any `ChatTrace.ChatEvent`s
    produced (for callers that do not stream incrementally via `emitUpdate`). -/
structure PromptTurnResult where
  outcome   : VbmWork.Outcome
  cancelled : Bool := false
  events    : List LungSpec.ChatTrace.ChatEvent := []
  artifact  : Option WorkArtifact := none
  deriving Repr

/-- Extract the MCP server name from a qualified `mcp__<server>__<tool>` name (`none` for native tools). -/
def mcpServerOfQualified? (toolName : String) : Option String :=
  if !toolName.startsWith "mcp__" then none
  else
    let rest := (toolName.drop 5).toString
    match rest.splitOn "__" with
    | srv :: _ :: _ => if srv.isEmpty then none else some srv
    | _ => none

/-- Check whether `toolName` (native or `mcp__<server>__<tool>`) is permitted under `perms`. -/
def toolPermitted (perms : ToolPermissions) (toolName : String) : Bool :=
  match mcpServerOfQualified? toolName with
  | some srv => perms.allowsMcp srv
  | none => perms.allowsNative toolName

/-- Filter a tool-port array (or any array of named tools) against `perms`. -/
def filterToolPorts {α : Type} (nameOf : α → String) (perms : ToolPermissions) (ports : Array α) : Array α :=
  ports.filter (fun p => toolPermitted perms (nameOf p))

/-- Injectable callbacks for `serveWith` / `serveStdio`. -/
structure AcpHandlers where
  /-- Allocate a fresh session (returning its `sessionId` and `journalPath`). -/
  createSession : Option String → IO (Except String AcpSessionState)
  /-- Run one turn for `session` with `prompt`, invoking `emitUpdate` for each live `SessionUpdate`. -/
  runPrompt     : AcpSessionState → String → (SessionUpdate → IO Unit) → Token → IO (Except String PromptTurnResult)
  /-- Optional notification callback when `session/cancel` is received for `session`. -/
  onCancel      : AcpSessionState → IO Unit := fun _ => pure ()
  /-- Server name/version advertised in `initialize` result. -/
  agentName     : String := "lung-agent"
  agentVersion  : String := "0.1.0"

/-- Write one line to `out` and flush immediately so ACP clients observe every NDJSON frame live. -/
def writeLineFlush (out : IO.FS.Stream) (line : String) : IO Unit := do
  out.putStr (line ++ "\n")
  out.flush

/-- Emit a `JsonRpcResponse` as one compact JSON line and flush. -/
def emitResponse (out : IO.FS.Stream) (resp : JsonRpcResponse) : IO Unit :=
  writeLineFlush out (encodeResponse resp).compress

/-- Emit a `session/update` notification line and flush. -/
def emitSessionUpdate (out : IO.FS.Stream) (sessionId : String) (u : SessionUpdate) : IO Unit :=
  writeLineFlush out (sessionUpdateLine sessionId u)

/-- Mutable server state across turns on one stdio connection. -/
structure ServerState where
  initialized : Bool := false
  sessions    : List AcpSessionState := []

private def findSession? (st : ServerState) (sid : String) : Option AcpSessionState :=
  st.sessions.find? (·.matchesSession sid)

private def upsertSession (st : ServerState) (sess : AcpSessionState) : ServerState :=
  let rest := st.sessions.filter (fun s => !s.matchesSession sess.sessionId)
  { st with sessions := sess :: rest }

/-- Extract a fallback `JsonRpcId` when `decodeRequest` fails after JSON parsing succeeds. -/
private def extractIdFallback (raw : String) : JsonRpcId :=
  match Json.parse raw with
  | .error _ => .num 0
  | .ok j =>
    match j.getObjVal? "id" with
    | .error _ => .num 0
    | .ok idJ =>
      match JsonRpcId.fromJson idJ with
      | .ok rid => rid
      | .error _ => .num 0

/-- Process a single trimmed JSON-RPC 2.0 request line against `stRef`, emitting any
    `session/update` notifications and the final JSON-RPC 2.0 response to `out`. -/
def handleLine (handlers : AcpHandlers) (stRef : IO.Ref ServerState)
    (out : IO.FS.Stream) (trimmed : String) : IO Unit := do
  if let some (none, sid) := cancel? trimmed then
    if let some sess := findSession? (← stRef.get) sid then handlers.onCancel sess.markCancelled
    return
  let req ← match parseRequest trimmed with
    | .error ref =>
      emitResponse out (errResponse (extractIdFallback trimmed) ref)
      return
    | .ok r => pure r
  let method ← match decodeAcpMethod req with
    | .error ref =>
      emitResponse out (errResponse req.id ref)
      return
    | .ok m => pure m
  match method with
  | .initialize p =>
    stRef.modify (fun s => { s with initialized := true })
    let res : InitializeResult :=
      { protocolVersion := p.protocolVersion
      , agentName := handlers.agentName
      , agentVersion := handlers.agentVersion
      }
    emitResponse out (okResponse req.id (encodeInitializeResult res))
  | .sessionNew p =>
    match ← handlers.createSession p.cwd with
    | .error e =>
      emitResponse out (errResponse req.id (.internalError e))
    | .ok sess =>
      let perms := p.toolPermissions.getD sess.toolPermissions
      let sess' := { sess with toolPermissions := perms, mcpServers := p.mcpServers.or sess.mcpServers }
      stRef.modify (fun s => upsertSession s sess')
      emitResponse out (okResponse req.id (encodeSessionNewResult { sessionId := sess'.sessionId }))
  | .sessionPrompt p =>
    let st ← stRef.get
    match findSession? st p.sessionId with
    | none =>
      emitResponse out (errResponse req.id (.unknownSession p.sessionId))
    | some sess =>
      let sess' := sess.beginTurn
      stRef.modify (fun s => upsertSession s sess')
      let streamedRef ← IO.mkRef false
      let emitOne : SessionUpdate → IO Unit := fun u => do
        streamedRef.set true
        emitSessionUpdate out sess'.sessionId u
      let mut imgMarkers : List String := []
      if !p.images.isEmpty then
        let mdir ← do
          match ← IO.getEnv "LUNG_MEDIA_DIR" with
          | some d => if !d.isEmpty then pure d else pure (if (trimWs sess'.journalPath).isEmpty then "lung.journal.media" else sess'.journalPath ++ ".media")
          | none => pure (if (trimWs sess'.journalPath).isEmpty then "lung.journal.media" else sess'.journalPath ++ ".media")
        IO.FS.createDirAll (System.FilePath.mk mdir)
        for img in p.images do
          match LungSpec.Media.ImageMime.ofMimeString? img.mimeType with
          | none => pure ()
          | some mime =>
            let sha := (String.fromUTF8? (VbmJournal.hexOf (VbmJournal.sha256 img.data.toUTF8).toList).toByteArray).getD ""
            let ref : LungSpec.Media.ImageRef := { name := s!"acp-{sha.take 8}.{mime.toExt}", mime, sha256 := sha, detail := img.detail }
            let b64File := System.FilePath.mk s!"{mdir}/{LungSpec.Media.sidecarFileName ref}.b64"
            if !(← b64File.pathExists) then
              IO.FS.writeFile b64File img.data
            imgMarkers := imgMarkers ++ [LungSpec.Media.marker ref]
      let promptWithImgs :=
        if imgMarkers.isEmpty then p.prompt
        else if p.prompt.isEmpty then "\n".intercalate imgMarkers
        else "\n".intercalate imgMarkers ++ "\n" ++ p.prompt
      match ← handlers.runPrompt sess' promptWithImgs emitOne (← LungSpec.AcpCancel.new) with
      | .error e =>
        emitResponse out (errResponse req.id (.internalError e))
      | .ok turnRes =>
        let streamed ← streamedRef.get
        if !streamed then
          for line in sessionUpdateLinesOfChatEvents sess'.sessionId turnRes.events do
            writeLineFlush out line
        -- Only the settled writer can attest cancellation, not the request flag.
        let cancelled := turnRes.cancelled
        let fallbackArt := if (trimWs sess'.journalPath).isEmpty then none else some { journalPath := sess'.journalPath }
        let artifact := turnRes.artifact.or fallbackArt
        let result := sessionPromptResultOfOutcome turnRes.outcome cancelled artifact
        emitResponse out (okResponse req.id (encodeSessionPromptResult result))
  | .sessionCancel p =>
    let st ← stRef.get
    match findSession? st p.sessionId with
    | none =>
      emitResponse out (errResponse req.id (.unknownSession p.sessionId))
    | some sess =>
      let sess' := sess.markCancelled
      stRef.modify (fun s => upsertSession s sess')
      handlers.onCancel sess'
      emitResponse out (okResponse req.id (Json.mkObj []))

/-- Keep one outstanding read across prompt boundaries. Only cancellation
may overtake queued work. One turn owns the journal; its updates and control
replies share the turn mutex. EOF drains rather than abandoning the writer. -/
def serveWith (handlers : AcpHandlers) (inp out : IO.FS.Stream) : IO UInt32 := do
  let stRef ← IO.mkRef ({} : ServerState)
  let pending ← IO.mkRef (← IO.asTask (prio := .dedicated) inp.getLine)
  let queued ← IO.mkRef (∅ : Std.Queue String)
  let readLine : IO String := do
    let line ← IO.ofExcept (← IO.wait (← pending.get))
    if !line.isEmpty then pending.set (← IO.asTask (prio := .dedicated) inp.getLine)
    return line
  let run := fun (sess : AcpSessionState) (prompt : String) (emit : SessionUpdate → IO Unit) (t : Token) => do
    let guarded : SessionUpdate → IO Unit := fun u => t.atomically do
      if (← get).phase != .stopped then liftM (emit u)
    let worker ← IO.asTask (prio := .dedicated) (handlers.runPrompt sess prompt guarded t)
    let done := worker.map (fun _ => true)
    try
      while !(← IO.waitAny [done, (← pending.get).map (fun _ => false)]) do
        let raw ← readLine
        if raw.isEmpty then break
        if let some (_, sid) := cancel? (trimWs raw) then
          stop t sess.sessionId sid
          t.atomically do liftM (handleLine handlers stRef out (trimWs raw))
        else queued.modify (·.enqueue raw)
    catch err =>
      stop t sess.sessionId sess.sessionId
      discard (IO.wait worker)
      throw err
    match ← IO.wait worker with
    | .ok result => pure result
    | .error e => pure (.error e.toString)
  let live := {handlers with runPrompt := run}
  repeat
    let next ← queued.modifyGet fun q => match q.dequeue? with
      | some (x, xs) => (some x, xs)
      | none => (none, q)
    let raw ← match next with | some x => pure x | none => readLine
    if raw.isEmpty then break
    let line := trimWs raw
    unless line.isEmpty do handleLine live stRef out line
  return 0

/-- Serve ACP v1 JSON-RPC 2.0 over process `stdin` and `stdout` (`lung-agent --acp`). -/
def serveStdio (handlers : AcpHandlers) : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  serveWith handlers inp out

/-! ## Offline Conformance Suite (`selfTest`) -/



/-- Offline conformance suite for `Lung.AcpPort`. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[acp-port] {m}"
    badR.modify (· + 1)

  let nextIdRef ← IO.mkRef (0 : Nat)
  let cancelledLogRef ← IO.mkRef ([] : List String)
  let turnPromptsRef ← IO.mkRef ([] : List (String × Nat × String))
  let observedPermsRef ← IO.mkRef ([] : List (String × ToolPermissions))

  let handlers : AcpHandlers :=
    { createSession := fun _cwd => do
        let n ← nextIdRef.modifyGet fun k => (k + 1, k + 1)
        pure (.ok (AcpSessionState.new s!"acp-s{n}" s!"/tmp/acp-s{n}.journal"))
    , runPrompt := fun sess prompt emitUpdate _ => do
        turnPromptsRef.modify (fun xs => xs ++ [(sess.sessionId, sess.turn, prompt)])
        observedPermsRef.modify (fun xs => xs ++ [(sess.sessionId, sess.toolPermissions)])
        if prompt == "cancel-me" then
          emitUpdate (.agentMessageChunk "partial")
          pure (.ok { outcome := .done [], cancelled := true })
        else if prompt == "spend-stop" then
          emitUpdate (.refusal "budget fuse")
          pure (.ok { outcome := .blocked .fuse "budget fuse" [] })
        else if prompt == "with-artifact" then
          emitUpdate (.agentMessageChunk "artifact-ok")
          emitUpdate (.turnEnd .answered none)
          pure (.ok
            { outcome := .done [⟨"call-1", "ok"⟩]
            , artifact := some { journalPath := sess.journalPath, commitSha := some "deadbeef", patchPath := some "/tmp/acp-s2.patch" }
            })
        else
          emitUpdate (.agentMessageChunk s!"turn{sess.turn}:{prompt}")
          emitUpdate (.toolCall "tc1" "python" "1+1")
          emitUpdate (.toolCallUpdate "tc1" "completed" "2")
          emitUpdate (.usageUpdate 10 2 5 (some "1200"))
          emitUpdate (.turnEnd .answered none)
          pure (.ok { outcome := .done [] })
    , onCancel := fun sess => cancelledLogRef.modify (· ++ [sess.sessionId])
    }

  let reqs : List String :=
    [ (encodeRequest { id := .num 1, method := "initialize", params := some (encodeInitializeParams { protocolVersion := 1, clientName := some "test-client" }) }).compress
    , (encodeRequest { id := .num 2, method := "initialize", params := some (encodeInitializeParams { protocolVersion := 99 }) }).compress
    , (encodeRequest { id := .num 3, method := "session/new", params := some (encodeSessionNewParams { cwd := some "/work" }) }).compress
    -- Idle cancel precedes the first prompt; a pipelined cancel after it can now interrupt it.
    , (encodeRequest { id := .num 6, method := "session/cancel", params := some (encodeSessionCancelParams { sessionId := "acp-s1" }) }).compress
    , (encodeRequest { id := .num 4, method := "session/prompt", params := some (encodeSessionPromptParams { sessionId := "acp-s1", prompt := "hello" }) }).compress
    , (encodeRequest { id := .num 5, method := "session/prompt", params := some (encodeSessionPromptParams { sessionId := "acp-s1", prompt := "follow-up" }) }).compress
    , (encodeRequest { id := .num 7, method := "session/prompt", params := some (encodeSessionPromptParams { sessionId := "acp-s1", prompt := "cancel-me" }) }).compress
    , (encodeRequest { id := .num 8, method := "session/prompt", params := some (encodeSessionPromptParams { sessionId := "acp-s1", prompt := "spend-stop" }) }).compress
    , (encodeRequest { id := .num 9, method := "session/prompt", params := some (encodeSessionPromptParams { sessionId := "unknown-sid", prompt := "hi" }) }).compress
    , (encodeRequest { id := .num 10, method := "session/bogus" }).compress
    , "{bad-json"
    , (encodeRequest { id := .num 11, method := "session/new", params := some (encodeSessionNewParams { cwd := some "/work", toolPermissions := some { nativeTools := some ["python"], allowedMcps := some ["docs"] } }) }).compress
    , (encodeRequest { id := .num 12, method := "session/prompt", params := some (encodeSessionPromptParams { sessionId := "acp-s2", prompt := "with-artifact" }) }).compress
    ]

  -- Build connected memory streams sharing the output buffer
  let inRef ← IO.mkRef reqs
  let outBufRef ← IO.mkRef ""
  let outLinesRef ← IO.mkRef ([] : List String)
  let inp : IO.FS.Stream :=
    { flush := pure ()
    , read := fun _ => pure ByteArray.empty
    , write := fun _ => pure ()
    , getLine := inRef.modifyGet fun xs =>
        match xs with
        | [] => ("", [])
        | h :: t => (h ++ "\n", t)
    , putStr := fun _ => pure ()
    , isTty := pure false
    }
  let out : IO.FS.Stream :=
    { flush := do
        let buf ← outBufRef.get
        if !buf.isEmpty then
          let nonEmpty := (buf.splitOn "\n").filter (fun s => !s.isEmpty)
          outLinesRef.modify (· ++ nonEmpty)
          outBufRef.set ""
    , read := fun _ => pure ByteArray.empty
    , write := fun _ => pure ()
    , getLine := pure ""
    , putStr := fun s => outBufRef.modify (· ++ s)
    , isTty := pure false
    }

  let rc ← serveWith handlers inp out
  unless rc == 0 do
    note s!"serveWith exited {rc}"

  let outLines ← outLinesRef.get
  -- Partition emitted lines into responses vs session/update notifications
  let mut responses : List JsonRpcResponse := []
  let mut updates : List (String × String) := []
  for line in outLines do
    match Json.parse line with
    | .error e => note s!"emitted non-JSON line: {e}: {line}"
    | .ok j =>
      match j.getObjVal? "id" with
      | .ok _ =>
        match decodeResponse j with
        | .error ref => note s!"failed to decode response: {ref.message}: {line}"
        | .ok resp => responses := responses ++ [resp]
      | .error _ =>
        match decodeNotification j with
        | .error ref => note s!"failed to decode notification: {ref.message}: {line}"
        | .ok notif =>
          unless notif.method == "session/update" do
            note s!"unexpected notification method: {notif.method}"
          let updKind := match notif.params with
            | some pj =>
              match pj.getObjVal? "update" with
              | .ok uj => ((uj.getObjVal? "sessionUpdate").toOption.bind (·.getStr?.toOption)).getD ""
              | .error _ => ""
            | none => ""
          updates := updates ++ [(notif.method, updKind)]

  unless responses.length == 13 do
    note s!"expected 13 responses, got {responses.length}"

  let findResp (id : JsonRpcId) : Option JsonRpcResponse :=
    responses.find? (fun r => r.id == id)

  -- 1. initialize ok
  match findResp (.num 1) with
  | some r =>
    match r.result with
    | some resJ =>
      match decodeInitializeResult resJ with
      | .ok ir =>
        unless ir.protocolVersion == 1 && ir.agentName == "lung-agent" do
          note s!"unexpected initialize result: {repr ir}"
      | .error ref => note s!"decodeInitializeResult failed: {ref.message}"
    | none => note "initialize id=1 missing result"
  | none => note "missing response id=1"

  -- 2. initialize unsupported version -> -32602
  match findResp (.num 2) with
  | some r =>
    match r.error with
    | some err =>
      unless err.code == -32602 do
        note s!"expected -32602 for unsupported version, got {err.code}"
    | none => note "initialize id=2 expected error"
  | none => note "missing response id=2"

  -- 3. session/new -> acp-s1
  match findResp (.num 3) with
  | some r =>
    match r.result with
    | some resJ =>
      match decodeSessionNewResult resJ with
      | .ok sn =>
        unless sn.sessionId == "acp-s1" do
          note s!"expected acp-s1, got {sn.sessionId}"
      | .error ref => note s!"decodeSessionNewResult failed: {ref.message}"
    | none => note "session/new id=3 missing result"
  | none => note "missing response id=3"

  -- 4 & 5. session/prompt turn 1 and turn 2 -> end_turn
  for rid in [4, 5] do
    match findResp (.num rid) with
    | some r =>
      match r.result with
      | some resJ =>
        match decodeSessionPromptResult resJ with
        | .ok pr =>
          unless pr.stopReason == .endTurn && pr.outcome == some (.done []) && pr.artifact == some { journalPath := "/tmp/acp-s1.journal" } do
            note s!"expected end_turn + outcome + artifact for id={rid}, got {repr pr}"
        | .error ref => note s!"decodeSessionPromptResult id={rid} failed: {ref.message}"
      | none => note s!"session/prompt id={rid} missing result"
    | none => note s!"missing response id={rid}"

  -- 6. session/cancel -> ok + onCancel invoked
  match findResp (.num 6) with
  | some r =>
    unless r.result.isSome && r.error.isNone do
      note "session/cancel id=6 expected ok result"
  | none => note "missing response id=6"
  let cLog ← cancelledLogRef.get
  unless cLog == ["acp-s1"] do
    note s!"expected onCancel [acp-s1], got {repr cLog}"

  -- 7. cancelled prompt -> cancelled
  match findResp (.num 7) with
  | some r =>
    match r.result with
    | some resJ =>
      match decodeSessionPromptResult resJ with
      | .ok pr =>
        unless pr.stopReason == .cancelled && pr.outcome == some (.done []) && pr.artifact == some { journalPath := "/tmp/acp-s1.journal" } do
          note s!"expected cancelled + outcome + artifact for id=7, got {repr pr}"
      | .error ref => note s!"decodeSessionPromptResult id=7 failed: {ref.message}"
    | none => note "session/prompt id=7 missing result"
  | none => note "missing response id=7"

  -- 8. spend-stop prompt -> refusal
  match findResp (.num 8) with
  | some r =>
    match r.result with
    | some resJ =>
      match decodeSessionPromptResult resJ with
      | .ok pr =>
        unless pr.stopReason == .refusal && pr.reason == some "budget fuse" &&
            pr.outcome == some (.blocked .fuse "budget fuse" []) && pr.artifact == some { journalPath := "/tmp/acp-s1.journal" } do
          note s!"expected refusal + outcome + artifact for id=8, got {repr pr}"
      | .error ref => note s!"decodeSessionPromptResult id=8 failed: {ref.message}"
    | none => note "session/prompt id=8 missing result"
  | none => note "missing response id=8"

  -- 9. unknown session -> -32602
  match findResp (.num 9) with
  | some r =>
    match r.error with
    | some err =>
      unless err.code == -32602 do
        note s!"expected -32602 for unknown session, got {err.code}"
    | none => note "unknown session id=9 expected error"
  | none => note "missing response id=9"

  -- 10. unknown method -> -32601
  match findResp (.num 10) with
  | some r =>
    match r.error with
    | some err =>
      unless err.code == -32601 do
        note s!"expected -32601 for unknown method, got {err.code}"
    | none => note "unknown method id=10 expected error"
  | none => note "missing response id=10"

  -- 11. malformed JSON -> -32700 with fallback id=0
  match findResp (.num 0) with
  | some r =>
    match r.error with
    | some err =>
      unless err.code == -32700 do
        note s!"expected -32700 for malformed json, got {err.code}"
    | none => note "malformed json id=0 expected error"
  | none => note "missing response id=0"

  -- 12. session/new with ToolPermissions -> acp-s2
  match findResp (.num 11) with
  | some r =>
    match r.result with
    | some resJ =>
      match decodeSessionNewResult resJ with
      | .ok sn =>
        unless sn.sessionId == "acp-s2" do
          note s!"expected acp-s2, got {sn.sessionId}"
      | .error ref => note s!"decodeSessionNewResult id=11 failed: {ref.message}"
    | none => note "session/new id=11 missing result"
  | none => note "missing response id=11"

  -- 13. session/prompt on acp-s2 -> WorkArtifact with commitSha + Outcome
  match findResp (.num 12) with
  | some r =>
    match r.result with
    | some resJ =>
      match decodeSessionPromptResult resJ with
      | .ok pr =>
        let expectedArt : WorkArtifact := { journalPath := "/tmp/acp-s2.journal", commitSha := some "deadbeef", patchPath := some "/tmp/acp-s2.patch" }
        unless pr.stopReason == .endTurn && pr.outcome == some (.done [⟨"call-1", "ok"⟩]) && pr.artifact == some expectedArt do
          note s!"unexpected result for id=12: {repr pr}"
      | .error ref => note s!"decodeSessionPromptResult id=12 failed: {ref.message}"
    | none => note "session/prompt id=12 missing result"
  | none => note "missing response id=12"

  -- Verify ToolPermissions propagation and filterToolPorts enforcement
  let obsPerms ← observedPermsRef.get
  let restrictedPerms : ToolPermissions := { nativeTools := some ["python"], allowedMcps := some ["docs"] }
  unless obsPerms.any (fun (sid, tp) => sid == "acp-s2" && tp == restrictedPerms) do
    note s!"acp-s2 did not receive expected ToolPermissions: {repr obsPerms}"
  let allTools : Array String := #["python", "recall", "mcp__docs__search", "mcp__net__fetch"]
  let filtered := filterToolPorts id restrictedPerms allTools
  unless filtered == #["python", "mcp__docs__search"] do
    note s!"filterToolPorts mismatch: {repr filtered}"

  -- Verify session/update notifications were streamed (5 + 5 + 1 + 1 + 2 = 14)
  unless updates.length == 14 do
    note s!"expected 14 session/update notifications, got {updates.length}"

  -- Verify turn numbers incremented across turns on the same session
  let prompts ← turnPromptsRef.get
  unless prompts == [("acp-s1", 1, "hello"), ("acp-s1", 2, "follow-up"), ("acp-s1", 3, "cancel-me"), ("acp-s1", 4, "spend-stop"), ("acp-s2", 1, "with-artifact")] do
    note s!"unexpected turn progression: {repr prompts}"

  let bad ← badR.get
  if bad == 0 then
    IO.println "acp-port: stdio JSON-RPC 2.0 dispatch, session/update streaming, cancel/refusal stop reasons, and fail-closed errors ok"
    pure 0
  else
    pure 1

end Lung.AcpPort
