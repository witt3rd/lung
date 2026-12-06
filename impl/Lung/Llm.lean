import Lung.Breaker
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
import Lung.Native
import Lung.Judge
import LungSpec.LlmWatch
import LungSpec.Policy
import LungSpec.WireRequest
import Std.Internal.UV.Timer
/-! The model-call plumbing shared by every driver: the chat-completions request body, the call (with the Copilot bearer
and the machine-wide breaker), reply parsing, and the watch/retry hooks. All orchestration and hook-bundle wrappers live in
`LungSpec.LlmWatch`; this module only binds OS/substrate I/O ports (`IO.Ref`, `UV.Timer`, `Task`, `Lung.Cancel`,
`Lung.Judge`, `IO.sleep`, `IO.getEnv`). -/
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

/-- The latencies of the calls this process has completed under the watch (the history `CallProgress.moment` reads). -/
initialize latencies : IO.Ref (List LungSpec.CallProgress.Sample) ← IO.mkRef []

private def readProgressSnap (p : Lung.HttpProgress) : IO (Nat × Bool × Option Nat) := do
  let snap ← p.read
  pure (snap.bytesReceived, snap.connected, snap.status)

private def waitTaskOrTimer (task : Task (Except IO.Error String)) (dt : Nat) : IO Bool := do
  let timer ← Std.Internal.UV.Timer.mk dt.toUInt64 false
  let tick ← timer.next
  let done ← IO.waitAny [task.map (fun _ => true), tick.result?.map (fun _ => false)]
  if done then timer.stop
  pure done

private def hooks : LungSpec.LlmWatch.LlmHooks IO IO.Error Lung.HttpProgress UInt32 (Task (Except IO.Error String)) :=
  LungSpec.LlmWatch.mkLlmHooks
    Lung.Breaker.check
    @Lung.httpPost
    @Lung.httpPostWatched
    @Lung.httpRequest
    @Lung.httpRequestWatched
    @Lung.Copilot.bearer
    Lung.CopilotNet.mint
    IO.userError
    Lung.Native.decodeReply
    Lung.Judge.config
    latencies.get
    latencies.modify
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    readProgressSnap
    IO.monoMsNow
    IO.wait
    waitTaskOrTimer
    IO.hasFinished
    Lung.Cancel.new
    Lung.Cancel.fire
    Lung.Cancel.close
    Lung.Cancel.none
    Lung.HttpProgress.new
    (IO.asTask (prio := .dedicated))
    IO.sleep
    IO.getEnv

/-- One raw chat-completions call (a server-sent-event stream when the provider streams). With a Copilot profile the
bearer and host are resolved *per request* (the credential is minted on demand), the editor headers are added, and a
401 forces one refresh and one retry (never a loop). A missing login or a refused exchange is an `auth` failure naming
the fix. -/
def chatRaw (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) (progress : Option Lung.HttpProgress := none) : IO String :=
  LungSpec.LlmWatch.chatRawH hooks cp base key body timeoutMs agentInit cancel progress

/-- One chat-completions call, its answer read (`decodeReply`). The call's own failure is the IO error; a reply that cannot be read is the `Except`. -/
def chatReply (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) : IO (Except String LungSpec.WireReply.Reply) := do
  pure (Lung.Native.decodeReply (← chatRaw cp base key body timeoutMs agentInit cancel))

/-- **One moment of a watched call**: read live `HttpProgress` counters, ask the judge the spec's question about the observation, write the one typed record, and return whether to resend (`CallProgress.isResend`). Never throws: a judge that cannot be reached is `failed`, which waits. -/
def judgeMoment (progress : Lung.HttpProgress) (since reqBytes : Nat) (kind : LungSpec.CallProgress.Kind)
    (asked : Nat) (sess : LungSpec.CallProgress.Session) : IO Bool :=
  LungSpec.LlmWatch.judgeMomentH hooks progress since reqBytes kind asked sess

/-- Wait for the call's task, asking the judge at the spec's moments (`CallProgress.dueWait`). `some r`: the call finished with `r`; `none`: the judge said `stuck` and the attempt was abandoned (the caller sends the same request again). -/
def watch (task : Task (Except IO.Error String)) (cancel : UInt32) (progress : Lung.HttpProgress)
    (hist : List LungSpec.CallProgress.Sample) (kind : LungSpec.CallProgress.Kind) (reqBytes : Nat)
    (sess : LungSpec.CallProgress.Session) (t0 asked : Nat) :
    IO (Option (Except IO.Error String)) :=
  LungSpec.LlmWatch.watchH hooks task cancel progress hist kind reqBytes sess t0 asked

/-- One watched call: send, watch, and on `stuck` or transient failure (`CallProgress.onFailure`) send the same request again (the stuck count is the session's data, never a limit). -/
def chatRawWatched (cp : Option String) (base key body : String) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) (sess : LungSpec.CallProgress.Session) : IO String :=
  LungSpec.LlmWatch.chatRawWatchedH hooks cp base key body agentInit kind sess

/-- One watched call, decoded: an HTTP 200 whose decoded reply is an `empty reply` is a transient `.output` failure (`CallProgress.onDecodeError`), so it resumes the same session with backoff instead of aborting. -/
def chatReplyWatched (cp : Option String) (base key body : String) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) (sess : LungSpec.CallProgress.Session) : IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.chatReplyWatchedH hooks cp base key body agentInit kind sess

/-- Retry a model call unboundedly on transient failures using `LungSpec.RetryPace` (`LUNG_RETRY_UNBOUNDED=1`),
delegating all pacing and stop decisions to `LungSpec.RetryPace.chatReplyPacedM`. -/
def chatReplyPaced (action : IO (Except String LungSpec.WireReply.Reply)) :
    IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.chatReplyPacedH hooks action

/-- **The model call of the handler**: `CallProgress.dispatch` selects the watched call (`LUNG_CALL_PROGRESS=1`) or `chatReply` with the legacy deadline.
When `LUNG_RETRY_UNBOUNDED=1`, transient failures pace unboundedly via `LungSpec.RetryPace.chatReplyPacedDispatchM`. -/
def chatReplyW (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (kind : LungSpec.CallProgress.Kind) : IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.chatReplyWH hooks cp base key body timeoutMs agentInit kind

/-! The three standing instructions are spec data now (`LungSpec.Preamble`): the text a role reads, and the names it quotes, are decided there and
this module only sends them. The bytes are pinned by `Lung.PreambleCheck` (the oracle is the text that lived here). -/

end Lung.Llm
