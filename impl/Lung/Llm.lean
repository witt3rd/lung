import LeanJson.Compat
import Lung.Breaker
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
import LungSpec.Actor
import LungSpec.Agent
import LungSpec.CallProgress
import LungSpec.Policy
import LungSpec.ChatRequest
import Lung.Native
import LungSpec.JsonBridge
import LungSpec.Judge
import LungSpec.JudgeSteps
import LungSpec.Stored
import LungSpec.WireError
import LungSpec.WireReply
import LungSpec.WireRequest
import Lung.Judge
import Std.Internal.UV.Timer
/-! The model-call plumbing shared by every driver: the chat-completions request body, the call (with the Copilot bearer
and the machine-wide breaker), reply parsing, and the compaction prompts. Moved out of `Main.lean` (decision 0007: the
driver shrinks to handlers). -/
open LungSpec LeanJson.Compat

namespace Lung.Llm

/-- The one size estimate (`LungSpec.Policy.estimateTokens`, in UTF-8 bytes). -/
def estimateTokens (text : String) : Nat := LungSpec.Policy.estimateTokens text.utf8ByteSize

/-- The request body for a context: each block is a message, in order; the library writes the bytes (`LungSpec.WireRequest.body`, the pinned `Request.encodeBytes`), with the cache marker
request `cacheAt` (the index of the one message to mark: `LungSpec.CacheMark.markIndex` over the HISTORY, `none` when `LUNG_CACHE` is unset; it is never a message the tail adds). -/
def chatBody (model : String) (maxTokens : Option Nat) (msgs : Array LungSpec.Stored.Msg)
    (tools : List VbmLlm.OpenAI.Tool := []) (toolsOff : Bool := false) (stream : Bool := true) (reasoning : Option String := none)
    (cacheAt : Option Nat := none) : String :=
  LungSpec.WireRequest.body model maxTokens msgs tools toolsOff stream reasoning cacheAt

/-- One raw chat-completions call (a server-sent-event stream when the provider streams). With a Copilot profile the
bearer and host are resolved *per request* (the credential is minted on demand), the editor headers are added, and a
401 forces one refresh and one retry (never a loop). A missing login or a refused exchange is an `auth` failure naming
the fix. -/
def chatRaw (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) : IO String := do
  -- the machine-wide call breaker (Lung.Breaker): every model call from any lung process passes it first
  match ← Lung.Breaker.check with
  | .error why => throw (IO.userError (LungSpec.WireError.breakerRefusal why))     -- a quota failure: never retried
  | .ok () => pure ()
  match cp with
  | none => Lung.httpPost (LungSpec.ChatRequest.chatUrl base) key body timeoutMs cancel
  | some prof => do
    let go (force : Bool) : IO String := do
      let (tok, b) ← try Lung.Copilot.bearer prof force Lung.CopilotNet.mint
        catch e => throw (IO.userError (LungSpec.WireError.exchangeRefusal (toString e)))
      Lung.httpRequest "POST" (LungSpec.ChatRequest.chatUrl b) tok (Lung.Copilot.requestHeaders agentInit)
        "application/json" body timeoutMs cancel
    try go false
    catch e =>
      -- a stale bearer is refused as 401, or as a malformed Authorization header: refresh once (`LungSpec.ChatRequest.retryBearer`)
      match LungSpec.ChatRequest.retryBearer (toString e) with
      | some () => go true
      | none => throw e

/-- One chat-completions call, its answer read (`decodeReply`). The call's own failure is the IO error; a reply that cannot be read is the `Except`. -/
def chatReply (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) : IO (Except String LungSpec.WireReply.Reply) := do
  pure (Lung.Native.decodeReply (← chatRaw cp base key body timeoutMs agentInit cancel))

/-! ## A provider that has gone quiet is a progress decision (`LungSpec.CallProgress`)

Off (`LUNG_CALL_PROGRESS` unset, the default) a call is today's call, byte for byte: `chatReply` with the fixed silence deadline. On, NO fixed deadline decides that a call is dead (`CallProgress.bound_on`): the call runs under the
substrate's own largest word and is WATCHED. When it has been outstanding as long as the slowest similar call this process has seen (`CallProgress.moment`, from the latencies of the calls it made: data, no constant), and again at doubling
multiples, the judge is asked one typed question and the spec's table decides (`CallProgress.move`): `progressing` and an unreachable judge WAIT; `stuck` abandons the attempt (the cancel handle) and sends the SAME request again on the SAME
session (the same body, so the cache prefix is kept; the process, its journal and its spend are untouched). Only the money fuse and the wall budget, which end a run elsewhere, can end it. Every judged moment appends one typed record to the
judge's trail. This file only moves bytes and the clock: the decisions are the spec's. -/

/-- The latencies of the calls this process has completed under the watch (the history `CallProgress.moment` reads). -/
initialize latencies : IO.Ref (List LungSpec.CallProgress.Sample) ← IO.mkRef []

/-- **One moment of a watched call**: ask the judge the spec's question about the observation, write the one typed record, and return the spec's move. Never throws: a judge that cannot be reached is `failed`, which waits. -/
def judgeMoment (obs : LungSpec.CallProgress.Obs) (asked : Nat) (sess : LungSpec.CallProgress.Session) : IO LungSpec.CallProgress.Move := do
  let cfg ← Lung.Judge.config
  let st := LungSpec.CallProgress.stateOf obs (← latencies.get)
  let reply ← match cfg.deadline with
    | none => pure none
    | some b => match LungSpec.JudgeSteps.callOf b cfg.model cfg.key st LungSpec.CallProgress.questions with
      | none => pure none
      | some (b', body) => Lung.Judge.send cfg.url cfg.key b' (some body)
  let js := LungSpec.JudgeSteps.judgmentsOfReply (reply.map LungSpec.JsonBridge.ofLean) LungSpec.CallProgress.questions
  let t := LungSpec.Judge.Thresholds.default
  Lung.Judge.appendRecord (← Lung.Judge.trailPath) (LungSpec.JsonBridge.toLean (LungSpec.CallProgress.recordOf t obs asked js sess).toJson)
  pure (LungSpec.CallProgress.move sess (.judged (LungSpec.CallProgress.answerOf t js)))

/-- Wait for the call's task, asking the judge at the spec's moments. `some r`: the call finished with `r`; `none`: the judge said `stuck` and the attempt was abandoned (the caller sends the same request again). -/
partial def watch (task : Task (Except IO.Error String)) (cancel : UInt32) (hist : List LungSpec.CallProgress.Sample)
    (kind : LungSpec.CallProgress.Kind) (reqBytes : Nat) (sess : LungSpec.CallProgress.Session) (t0 asked : Nat) :
    IO (Option (Except IO.Error String)) := do
  match LungSpec.CallProgress.moment hist kind asked with
  | none => pure (some (← IO.wait task))             -- no similar call observed yet: wait for the first answer
  | some m =>
    let since := (← IO.monoMsNow) - t0
    if since < m then
      let timer ← Std.Internal.UV.Timer.mk (m - since).toUInt64 false
      let tick ← timer.next
      let done ← IO.waitAny [task.map (fun _ => true), tick.result?.map (fun _ => false)]
      if done then
        timer.stop
        pure (some (← IO.wait task))
      else watch task cancel hist kind reqBytes sess t0 asked
    else if ← IO.hasFinished task then pure (some (← IO.wait task))
    else
      match ← judgeMoment { sinceSendMs := since, reqBytes, kind } asked sess with
      | .resend _ =>
        if ← IO.hasFinished task then pure (some (← IO.wait task))
        else
          Lung.Cancel.fire cancel
          discard <| IO.wait task
          pure none
      | _ => watch task cancel hist kind reqBytes sess t0 (asked + 1)

/-- One watched call: send, watch, and on `stuck` send the same request again (the stuck count is the session's data, never a limit). -/
partial def chatRawWatched (cp : Option String) (base key body : String) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) (sess : LungSpec.CallProgress.Session) : IO String := do
  let hist ← latencies.get
  let cancel ← Lung.Cancel.new
  let t0 ← IO.monoMsNow
  let task ← IO.asTask (prio := .dedicated) (chatRaw cp base key body (LungSpec.CallProgress.bound true 0) agentInit cancel)
  let r ← watch task cancel hist kind body.utf8ByteSize sess t0 0
  Lung.Cancel.close cancel
  match r with
  | some (.ok text) =>
    latencies.modify (· ++ [⟨kind, (← IO.monoMsNow) - t0⟩])
    pure text
  | some (.error e) =>
    let (f, _) := Lung.classifyError (toString e)
    match LungSpec.CallProgress.move sess (.failed f.cls) with
    | .resend sess' =>
      Lung.Judge.appendRecord (← Lung.Judge.trailPath) (LungSpec.JsonBridge.toLean (LungSpec.CallProgress.transportRecord f.cls sess'))
      let ms := LungSpec.retryDelay (sess'.transportFailures - 1) f
      if ms > 0 then IO.sleep ms.toUInt32
      chatRawWatched cp base key body agentInit kind sess'
    | _ => throw e
  | none => chatRawWatched cp base key body agentInit kind (LungSpec.CallProgress.resume sess)

/-- One watched call, decoded: an HTTP 200 whose decoded reply is an `empty reply` is a transient `.output` failure (`CallProgress.isTransient`), so it resumes the same session with backoff instead of aborting. -/
partial def chatReplyWatched (cp : Option String) (base key body : String) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) (sess : LungSpec.CallProgress.Session) : IO (Except String LungSpec.WireReply.Reply) := do
  let text ← chatRawWatched cp base key body agentInit kind sess
  match Lung.Native.decodeReply text with
  | .ok rep => pure (.ok rep)
  | .error err =>
    if err == "empty reply" then
      let f : LungSpec.ProviderFailure := ⟨.output, none⟩
      match LungSpec.CallProgress.move sess (.failed f.cls) with
      | .resend sess' =>
        Lung.Judge.appendRecord (← Lung.Judge.trailPath) (LungSpec.JsonBridge.toLean (LungSpec.CallProgress.transportRecord f.cls sess'))
        let ms := LungSpec.retryDelay (sess'.transportFailures - 1) f
        if ms > 0 then IO.sleep ms.toUInt32
        chatReplyWatched cp base key body agentInit kind sess'
      | _ => pure (.error err)
    else pure (.error err)

/-- **The model call of the handler**: with `LUNG_CALL_PROGRESS=1` the watched call above, else exactly `chatReply` (today's deadline, byte for byte). -/
def chatReplyW (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) : IO (Except String LungSpec.WireReply.Reply) := do
  if LungSpec.CallProgress.enabledOf (← IO.getEnv "LUNG_CALL_PROGRESS") then
    chatReplyWatched cp base key body agentInit kind ⟨"", "", 0, 0, 0⟩
  else chatReply cp base key body (LungSpec.CallProgress.bound false timeoutMs) agentInit


/-! The three standing instructions are spec data now (`LungSpec.Preamble`): the text a role reads, and the names it quotes, are decided there and
this module only sends them. The bytes are pinned by `Lung.PreambleCheck` (the oracle is the text that lived here). -/

/-! ## The conformance suite -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[model-call conformance] FAILED: {what}"
    pure c
  let msgs : Array LungSpec.Stored.Msg := #[.text "system" "sys", .text "user" "hi", .tool "c1" "r"]
  let j (body : String) : Json := (Json.parse body).toOption.getD Json.null
  let get (x : Json) (k : String) : Option Json := (x.getObjVal? k).toOption
  let b := j (chatBody "m" none msgs)
  let arr := ((get b "messages").bind (·.getArr?.toOption)).getD #[]
  ok := (← chk "the model and the messages go in order, one message per block" ((get b "model") == some (Json.str "m") && arr.size == 3)) && ok
  ok := (← chk "a tool result is a whole provider message" ((arr[2]?.bind fun m => get m "role") == some (Json.str "tool"))) && ok
  ok := (← chk "no max_tokens unless one was asked for (lung does not limit what a model may produce)" ((get b "max_tokens").isNone)) && ok
  ok := (← chk "streaming is on by default, with usage included" ((get b "stream") == some (Json.bool true) && (get b "stream_options").isSome)) && ok
  ok := (← chk "no tools are declared unless given" ((get b "tools").isNone)) && ok
  let b2 := j (chatBody "m" (some 4000) msgs (LungSpec.WireRequest.toolList Lung.Native.parseData (some (Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "f")])]]))) true false)
  ok := (← chk "an asked-for max_tokens is sent" ((get b2 "max_tokens") == some (Json.num 4000))) && ok
  ok := (← chk "tools are declared, and tool_choice none on the final or a compaction call" ((get b2 "tools").isSome && (get b2 "tool_choice") == some (Json.str "none") && (get b2 "stream").isNone)) && ok
  let usage := "{\"choices\":[{\"message\":{\"content\":\"x\"}}],\"usage\":{\"prompt_tokens\":120,\"prompt_tokens_details\":{\"cached_tokens\":100}}}"
  let cache (t : String) : Option (Nat × Nat) := (Lung.Native.decodeReply t).toOption.bind (·.cache)
  ok := (← chk "the provider's prompt and cached tokens are read" (cache usage == some (120, 100))) && ok
  ok := (← chk "a reply without usage reports none" (cache "{\"choices\":[{\"message\":{\"content\":\"x\"}}]}" == none)) && ok
  -- the cache marker: off (no index) is today's body byte for byte; on (the index of the last markable message) is the one-part array on that ONE message, its text unchanged
  ok := (← chk "off, the body carries no cache marker (the marker is an argument, never a member)" ((chatBody "m" none msgs) == chatBody "m" none msgs [] false true none none &&
    (LungSpec.WireRequest.body "m" none msgs) == (LungSpec.WireRequest.body "m" none msgs [] false true none none))) && ok
  let marked := j (chatBody "m" none msgs [] false true none (some 1))
  let marr := ((get marked "messages").bind (·.getArr?.toOption)).getD #[]
  ok := (← chk "on, exactly one message carries the marker, and it is a one-part array" ((marr.size == 3) &&
    ((marr[1]?.bind fun m => get m "content")).isSome &&
    (((marr[1]?.bind fun m => get m "content") |>.bind (·.getArr?.toOption)).isSome) &&
    ((((marr[0]?.bind fun m => get m "content")).bind (·.getArr?.toOption)).isNone))) && ok
  ok := (← chk "the marker's text is the message's own text, unchanged" ((((marr[1]?.bind fun m => get m "content") |>.bind (·.getArr?.toOption)) |>.bind (fun a => a[0]?)) ==
    some (Json.mkObj [("type", "text"), ("text", "hi"), ("cache_control", Json.mkObj [("type", "ephemeral")])]))) && ok
  if ok then IO.println "model-call conformance: the request body (order, @json, no invented max_tokens, streaming, tools, the cache marker on one message with its text unchanged), and usage parsing keep the contract: ok"; return 0
  else return 1

end Lung.Llm
