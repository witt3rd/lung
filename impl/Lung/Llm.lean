import Lung.Breaker
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
import Lung.Native
import Lung.Judge
import LungSpec.LlmWatch
import LungSpec.OpenResponses
import LungSpec.ProviderConfig
/-! The model-call plumbing shared by every driver: the chat-completions request body, the call (with the Copilot bearer
and the machine-wide breaker), reply parsing, and the watch/retry hooks. All orchestration, `LlmHooks` assembly, and `IO`
wrappers live in `LungSpec.LlmWatch`; this module only binds OS/substrate I/O ports (`IO.Ref`, `Lung.Cancel`,
`Lung.HttpProgress`, `Lung.Judge`, `Lung.Breaker`, `Lung.Copilot`). -/
open LungSpec

namespace Lung.Llm

/-- The one size estimate (`LungSpec.Policy.estimateTokens`, in UTF-8 bytes). -/
abbrev estimateTokens : String → Nat := LungSpec.LlmWatch.ioEstimateTokens

/-- The request body for a context: each block is a message, in order; the library writes the bytes (`LungSpec.WireRequest.body`, the pinned `Request.encodeBytes`), with the cache marker
request `cacheAt` (the index of the one message to mark: `LungSpec.CacheMark.markIndex` over the HISTORY, `none` when route cache is unset; it is never a message the tail adds). -/
abbrev chatBody (model : String) (maxTokens : Option Nat) (msgs : Array LungSpec.Stored.Msg)
    (tools : List VbmLlm.OpenAI.Tool := []) (toolsOff : Bool := false) (stream : Bool := true) (reasoning : Option String := none)
    (cacheAt : Option Nat := none) : String :=
  LungSpec.LlmWatch.ioChatBody model maxTokens msgs tools toolsOff stream reasoning cacheAt

/-- The latencies of the calls this process has completed under the watch (the history `CallProgress.moment` reads). -/
initialize latencies : IO.Ref (List LungSpec.CallProgress.Sample) ← IO.mkRef []

private def postOpenResponsesAware (url bearer body : String) (timeoutMs cancel : UInt32) : IO String := do
  let style ← IO.getEnv "LUNG_API_STYLE"
  let (isResp, targetUrl) := LungSpec.OpenResponses.rewriteEndpointUrl url style
  let targetBody := if isResp then LungSpec.OpenResponses.fromChatCompletionBody body else body
  Lung.httpPost targetUrl bearer targetBody timeoutMs cancel

private def postWatchedOpenResponsesAware (url bearer body : String) (p : Lung.HttpProgress) (timeoutMs cancel : UInt32) : IO String := do
  let style ← IO.getEnv "LUNG_API_STYLE"
  let (isResp, targetUrl) := LungSpec.OpenResponses.rewriteEndpointUrl url style
  let targetBody := if isResp then LungSpec.OpenResponses.fromChatCompletionBody body else body
  Lung.httpPostWatched targetUrl bearer targetBody p timeoutMs cancel

private def requestOpenResponsesAware (method url bearer headers ctype body : String) (timeoutMs cancel : UInt32) : IO String := do
  let style ← IO.getEnv "LUNG_API_STYLE"
  let (isResp, targetUrl) := LungSpec.OpenResponses.rewriteEndpointUrl url style
  let targetBody := if isResp && method == "POST" then LungSpec.OpenResponses.fromChatCompletionBody body else body
  Lung.httpRequest method targetUrl bearer headers ctype targetBody timeoutMs cancel

private def requestWatchedOpenResponsesAware (method url bearer headers ctype body : String) (p : Lung.HttpProgress) (timeoutMs cancel : UInt32) : IO String := do
  let style ← IO.getEnv "LUNG_API_STYLE"
  let (isResp, targetUrl) := LungSpec.OpenResponses.rewriteEndpointUrl url style
  let targetBody := if isResp && method == "POST" then LungSpec.OpenResponses.fromChatCompletionBody body else body
  Lung.httpRequestWatched method targetUrl bearer headers ctype targetBody p timeoutMs cancel

private def decodeReplyOpenResponsesAware (raw : String) : Except String LungSpec.WireReply.Reply :=
  match LungSpec.OpenResponses.decodeIfOpenResponses raw with
  | some r => r
  | none => Lung.Native.decodeReply raw

structure Interrupt where
  send : UInt32 → (UInt32 → IO String) → IO String := fun fd run => run fd
  pause : UInt32 → IO Unit := fun ms => IO.sleep ms

def direct : Interrupt := {}

private abbrev guardedHooks (send : IO String → IO String) (interrupt : Interrupt := direct) : LungSpec.LlmWatch.LlmHooks IO IO.Error Lung.HttpProgress UInt32 (Task (Except IO.Error String)) :=
  let interrupt := interrupt.send
  LungSpec.LlmWatch.ioLlmHooks
    Lung.Breaker.check
    (fun u b d t c => send (interrupt c (postOpenResponsesAware u b d t)))
    (fun u b d p t c => send (interrupt c (postWatchedOpenResponsesAware u b d p t)))
    (fun m u b h k d t c => send (interrupt c (requestOpenResponsesAware m u b h k d t)))
    (fun m u b h k d p t c => send (interrupt c (requestWatchedOpenResponsesAware m u b h k d p t)))
    @Lung.Copilot.bearer
    Lung.CopilotNet.mint
    decodeReplyOpenResponsesAware
    Lung.Judge.config
    latencies
    Lung.Judge.send
    Lung.Judge.trailPath
    Lung.Judge.appendRecord
    Lung.HttpProgress.read
    Lung.Cancel.new
    Lung.Cancel.fire
    Lung.Cancel.close
    Lung.Cancel.none
    Lung.HttpProgress.new

private abbrev hooks := guardedHooks id

/-- The session guard wraps each HTTP attempt, including watched resends and bearer refresh. -/
abbrev checkedReply (send : IO String → IO String) (interrupt : Interrupt) :=
  LungSpec.LlmWatch.ioChatReplyW { guardedHooks send interrupt with sleepU32 := interrupt.pause }

/-- One raw chat-completions call (a server-sent-event stream when the provider streams). With a Copilot profile the
bearer and host are resolved *per request* (the credential is minted on demand), the editor headers are added, and a
401 forces one refresh and one retry (never a loop). A missing login or a refused exchange is an `auth` failure naming
the fix. -/
abbrev chatRaw (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) (progress : Option Lung.HttpProgress := none) : IO String :=
  LungSpec.LlmWatch.ioChatRaw hooks cp base key body timeoutMs agentInit cancel progress

/-- One chat-completions call, its answer read (`decodeReply`). The call's own failure is the IO error; a reply that cannot be read is the `Except`. -/
abbrev chatReply (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) : IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.ioChatReply hooks cp base key body timeoutMs agentInit cancel

/-- **One moment of a watched call**: read live `HttpProgress` counters, ask the judge the spec's question about the observation, write the one typed record, and return whether to resend (`CallProgress.isResend`). Never throws: a judge that cannot be reached is `failed`, which waits. -/
abbrev judgeMoment : Lung.HttpProgress → Nat → Nat → LungSpec.CallProgress.Kind →
    Nat → LungSpec.CallProgress.Session → IO Bool :=
  LungSpec.LlmWatch.ioJudgeMoment hooks

/-- Wait for the call's task, asking the judge at the spec's moments (`CallProgress.dueWait`). `some r`: the call finished with `r`; `none`: the judge said `stuck` and the attempt was abandoned (the caller sends the same request again). -/
abbrev watch : Task (Except IO.Error String) → UInt32 → Lung.HttpProgress →
    List LungSpec.CallProgress.Sample → LungSpec.CallProgress.Kind → Nat →
    LungSpec.CallProgress.Session → Nat → Nat → IO (Option (Except IO.Error String)) :=
  LungSpec.LlmWatch.ioWatch hooks

/-- One watched call: send, watch, and on `stuck` or transient failure (`CallProgress.onFailure`) send the same request again (the stuck count is the session's data, never a limit). -/
abbrev chatRawWatched : Option String → String → String → String → Bool →
    LungSpec.CallProgress.Kind → LungSpec.CallProgress.Session → IO String :=
  LungSpec.LlmWatch.ioChatRawWatched hooks

/-- One watched call, decoded: an HTTP 200 whose decoded reply is an `empty reply` is a transient `.output` failure (`CallProgress.onDecodeError`), so it resumes the same session with backoff instead of aborting. -/
abbrev chatReplyWatched : Option String → String → String → String → Bool →
    LungSpec.CallProgress.Kind → LungSpec.CallProgress.Session → IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.ioChatReplyWatched hooks

/-- Retry a model call unboundedly on transient failures using `LungSpec.RetryPace` (`LUNG_RETRY_UNBOUNDED=1`),
delegating all pacing and stop decisions to `LungSpec.RetryPace.chatReplyPacedM`. -/
abbrev chatReplyPaced : IO (Except String LungSpec.WireReply.Reply) →
    IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.ioChatReplyPaced hooks

/-- **The model call of the handler**: `CallProgress.dispatch` selects the watched call (`LUNG_CALL_PROGRESS=1`) or `chatReply` with the legacy deadline.
When `LUNG_RETRY_UNBOUNDED=1`, transient failures pace unboundedly via `LungSpec.RetryPace.chatReplyPacedDispatchM`. -/
abbrev chatReplyW : Option String → String → String → String → UInt32 → Bool →
    LungSpec.CallProgress.Kind → IO (Except String LungSpec.WireReply.Reply) :=
  LungSpec.LlmWatch.ioChatReplyW hooks

/-- Resolve the effective bearer token for a custom or cloud provider route, delegating all auth
decisions to `LungSpec.ProviderConfig.resolveRouteBearer` (0 deciding glue in `impl/`). -/
abbrev resolveRouteBearer : String → Option String → LungSpec.ProviderConfig.AuthMode → Option String → Except String String :=
  LungSpec.ProviderConfig.resolveRouteBearer

/-- Resolve `AuthMode` and effective bearer token for a `DbProviderRow`, delegating to
`LungSpec.ProviderConfig.resolveRowBearer` (0 deciding glue in `impl/`). -/
abbrev resolveRowBearer : LungSpec.ProviderConfig.DbProviderRow → Option String → Except String String :=
  LungSpec.ProviderConfig.resolveRowBearer

/-- Decode `AuthMode` (`bearer | none`) from adapter metadata, delegating to
`LungSpec.ProviderConfig.decodeAuthMode` (0 deciding glue in `impl/`). -/
abbrev decodeAuthMode : LungSpec.ProviderProfile.AdapterData → Except String LungSpec.ProviderConfig.AuthMode :=
  LungSpec.ProviderConfig.decodeAuthMode

/-- Model call for a configured provider route (`kind`, `baseUrl`, `authMode`, `bearerOpt`):
delegates auth resolution to `LungSpec.ProviderConfig.resolveRouteBearer` (so cloud providers fail
closed on missing bearer and custom local OpenAI-compatible routes with `auth = .none` and a custom
`base_url` send `key = ""` without a fake API key), then delegates the HTTP call to `chatReplyW`. -/
def chatReplyRouteW (kind base : String) (authMode : LungSpec.ProviderConfig.AuthMode)
    (bearerOpt : Option String) (body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (callKind : LungSpec.CallProgress.Kind) : IO (Except String LungSpec.WireReply.Reply) :=
  match LungSpec.ProviderConfig.resolveRouteBearer kind (some base) authMode bearerOpt with
  | .error msg => pure (.error msg)
  | .ok key => chatReplyW none base key body timeoutMs agentInit callKind

/-! The three standing instructions are spec data now (`LungSpec.Preamble`): the text a role reads, and the names it quotes, are decided there and
this module only sends them. The bytes are pinned by `Lung.PreambleCheck` (the oracle is the text that lived here). -/

end Lung.Llm
