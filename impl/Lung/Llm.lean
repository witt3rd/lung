import Lung.Breaker
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
import LungSpec.Actor
import LungSpec.Agent
import LungSpec.CallProgress
import LungSpec.Policy
import LungSpec.RetryPace
import LungSpec.ChatRequest
import Lung.Native
import LungSpec.Judge
import LungSpec.JudgeSteps
import LungSpec.LlmWatch
import LungSpec.Stored
import LungSpec.WireError
import LungSpec.WireReply
import LungSpec.WireRequest
import Lung.Judge
import Std.Internal.UV.Timer
/-! The model-call plumbing shared by every driver: the chat-completions request body, the call (with the Copilot bearer
and the machine-wide breaker), reply parsing, and the compaction prompts. Moved out of `Main.lean` (decision 0007: the
driver shrinks to handlers). -/
open LungSpec

namespace Lung.Llm

/-- The one size estimate (`LungSpec.Policy.estimateTokens`, in UTF-8 bytes). -/
def estimateTokens (text : String) : Nat := LungSpec.Policy.estimateTokens text.utf8ByteSize

/-- The request body for a context: each block is a message, in order; the library writes the bytes (`LungSpec.WireRequest.body`, the pinned `Request.encodeBytes`), with the cache marker
request `cacheAt` (the index of the one message to mark: `LungSpec.CacheMark.markIndex` over the HISTORY, `none` when route cache is unset; it is never a message the tail adds). -/
def chatBody (model : String) (maxTokens : Option Nat) (msgs : Array LungSpec.Stored.Msg)
    (tools : List VbmLlm.OpenAI.Tool := []) (toolsOff : Bool := false) (stream : Bool := true) (reasoning : Option String := none)
    (cacheAt : Option Nat := none) : String :=
  LungSpec.WireRequest.body model maxTokens msgs tools toolsOff stream reasoning cacheAt

/-- One raw chat-completions call (a server-sent-event stream when the provider streams). With a Copilot profile the
bearer and host are resolved *per request* (the credential is minted on demand), the editor headers are added, and a
401 forces one refresh and one retry (never a loop). A missing login or a refused exchange is an `auth` failure naming
the fix. -/
def chatRaw (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) (progress : Option Lung.HttpProgress := none) : IO String := do
  -- the machine-wide call breaker (Lung.Breaker): every model call from any lung process passes it first
  match ← Lung.Breaker.check with
  | .error why => throw (IO.userError (LungSpec.WireError.breakerRefusal why))     -- a quota failure: never retried
  | .ok () => pure ()
  match cp with
  | none =>
    match progress with
    | none => Lung.httpPost (LungSpec.ChatRequest.chatUrl base) key body timeoutMs cancel
    | some p => Lung.httpPostWatched (LungSpec.ChatRequest.chatUrl base) key body p timeoutMs cancel
  | some prof => do
    let go (force : Bool) : IO String := do
      let (tok, b) ← try Lung.Copilot.bearer prof force Lung.CopilotNet.mint
        catch e => throw (IO.userError (LungSpec.WireError.exchangeRefusal (toString e)))
      match progress with
      | none =>
        Lung.httpRequest "POST" (LungSpec.ChatRequest.chatUrl b) tok (Lung.Copilot.requestHeaders agentInit)
          "application/json" body timeoutMs cancel
      | some p =>
        Lung.httpRequestWatched "POST" (LungSpec.ChatRequest.chatUrl b) tok (Lung.Copilot.requestHeaders agentInit)
          "application/json" body p timeoutMs cancel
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

/-! ## A provider that has gone quiet is a progress decision (`LungSpec.CallProgress`, `LungSpec.LlmWatch`)

The orchestration of `judgeMoment`, `watch`, `chatRawWatched`, `chatReplyWatched`, and `chatReplyW` lives in
`LungSpec.LlmWatch`; this module only binds the OS/substrate I/O ports (`IO.Ref`, `UV.Timer`, `Task`, `Lung.Cancel`,
`Lung.Judge`, `IO.sleep`, `IO.getEnv`). -/

/-- The latencies of the calls this process has completed under the watch (the history `CallProgress.moment` reads). -/
initialize latencies : IO.Ref (List LungSpec.CallProgress.Sample) ← IO.mkRef []

/-- **One moment of a watched call**: read live `HttpProgress` counters, ask the judge the spec's question about the observation, write the one typed record, and return whether to resend (`CallProgress.isResend`). Never throws: a judge that cannot be reached is `failed`, which waits. -/
def judgeMoment (progress : Lung.HttpProgress) (since reqBytes : Nat) (kind : LungSpec.CallProgress.Kind)
    (asked : Nat) (sess : LungSpec.CallProgress.Session) : IO Bool :=
  LungSpec.LlmWatch.judgeMomentLiveM
    Lung.Judge.config
    latencies.get
    (fun url key b' body => Lung.Judge.send url key b' (some body))
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    (do
      let snap ← progress.read
      pure (snap.bytesReceived, snap.connected, snap.status))
    since reqBytes kind asked sess

/-- Wait for the call's task, asking the judge at the spec's moments (`CallProgress.dueWait`). `some r`: the call finished with `r`; `none`: the judge said `stuck` and the attempt was abandoned (the caller sends the same request again). -/
def watch (task : Task (Except IO.Error String)) (cancel : UInt32) (progress : Lung.HttpProgress)
    (hist : List LungSpec.CallProgress.Sample) (kind : LungSpec.CallProgress.Kind) (reqBytes : Nat)
    (sess : LungSpec.CallProgress.Session) (t0 asked : Nat) :
    IO (Option (Except IO.Error String)) :=
  LungSpec.LlmWatch.watchM
    IO.monoMsNow
    (IO.wait task)
    (fun dt => do
      let timer ← Std.Internal.UV.Timer.mk dt.toUInt64 false
      let tick ← timer.next
      let done ← IO.waitAny [task.map (fun _ => true), tick.result?.map (fun _ => false)]
      if done then timer.stop
      pure done)
    (IO.hasFinished task)
    (fun since asked' => judgeMoment progress since reqBytes kind asked' sess)
    (do Lung.Cancel.fire cancel; discard <| IO.wait task)
    hist kind t0 asked

/-- One watched call: send, watch, and on `stuck` or transient failure (`CallProgress.onFailure`) send the same request again (the stuck count is the session's data, never a limit). -/
def chatRawWatched (cp : Option String) (base key body : String) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) (sess : LungSpec.CallProgress.Session) : IO String :=
  LungSpec.LlmWatch.chatRawWatchedM
    latencies.get
    IO.monoMsNow
    (fun hist s t0 => do
      let cancel ← Lung.Cancel.new
      let progress ← Lung.HttpProgress.new
      let task ← IO.asTask (prio := .dedicated)
        (chatRaw cp base key body (LungSpec.CallProgress.bound true 0) agentInit cancel (some progress))
      let r ← watch task cancel progress hist kind body.utf8ByteSize s t0 0
      Lung.Cancel.close cancel
      pure r)
    (fun k dt => latencies.modify (fun h => LungSpec.CallProgress.appendSample h k dt))
    (fun e => (Lung.classifyError (toString e)).1)
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    (fun ms => IO.sleep ms.toUInt32)
    throw
    kind sess

/-- One watched call, decoded: an HTTP 200 whose decoded reply is an `empty reply` is a transient `.output` failure (`CallProgress.onDecodeError`), so it resumes the same session with backoff instead of aborting. -/
def chatReplyWatched (cp : Option String) (base key body : String) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) (sess : LungSpec.CallProgress.Session) : IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.chatReplyWatchedM
    (chatRawWatched cp base key body agentInit kind)
    Lung.Native.decodeReply
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    (fun ms => IO.sleep ms.toUInt32)
    sess

/-- Retry a model call unboundedly on transient failures using `LungSpec.RetryPace` (`LUNG_RETRY_UNBOUNDED=1`),
delegating all pacing and stop decisions to `LungSpec.RetryPace.chatReplyPacedM`. -/
def chatReplyPaced (action : IO (Except String LungSpec.WireReply.Reply)) :
    IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.RetryPace.chatReplyPacedM
    (try pure (Except.ok (← action)) catch e => pure (Except.error e))
    (fun e => (Lung.classifyError (toString e)).1)
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    (fun ms => IO.sleep ms.toUInt32)
    throw
    {}

/-- **The model call of the handler**: `CallProgress.dispatch` selects the watched call (`LUNG_CALL_PROGRESS=1`) or `chatReply` with the legacy deadline.
When `LUNG_RETRY_UNBOUNDED=1`, transient failures pace unboundedly via `LungSpec.RetryPace.chatReplyPacedDispatchM`. -/
def chatReplyW (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) : IO (Except String LungSpec.WireReply.Reply) :=
  let call := LungSpec.LlmWatch.chatReplyWM
    (fun n => (IO.getEnv n : IO (Option String)))
    (chatReplyWatched cp base key body agentInit kind)
    (fun deadline => chatReply cp base key body deadline agentInit)
    timeoutMs
  LungSpec.RetryPace.chatReplyPacedDispatchM
    (fun n => (IO.getEnv n : IO (Option String)))
    (chatReplyPaced call)
    call

/-! The three standing instructions are spec data now (`LungSpec.Preamble`): the text a role reads, and the names it quotes, are decided there and
this module only sends them. The bytes are pinned by `Lung.PreambleCheck` (the oracle is the text that lived here). -/

end Lung.Llm
