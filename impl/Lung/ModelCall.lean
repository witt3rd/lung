import Lung.Env
/-! # The model-call handler (decision 0007): one call, answered by events

The `callLlm` port's handler: build the request from the context (rendered by `Lung.Native`, shaped by `LungSpec.Reply`), refuse a prompt that
cannot fit, count cache coherence and drift, call the provider (`Lung.Llm.chat`), classify a failure, parse the reply. What the request is
shown (no tools on the last call), which calls of the reply count, which carry arguments that may run, and what a cut-off reply becomes are
decided in the spec (`LungSpec.Reply`, with theorems); this performs the call and stores the texts. Suites: the scripts below (overflow,
streaming and the cut-off, drift, a tool turn) and `lung-check` (`Lung.ReplyCheck`: the decisions against the code they replaced). -/
open LungSpec LungSpec.System LungSpec.Reply Lean

namespace Lung.Interp

/-- The machine's calls for the calls the provider made: the spec decides which carry arguments that may run (`argsOk`: the tool exists, the
arguments parse and fit its schema) and numbers them (`replyCalls`); this stores the arguments that are to run, through `put`. -/
def storeCalls (put : String → IO Payload) (tools : Array Lung.Ports.ToolPort) (base : Nat) (native : Array Lung.Native.Call) : IO (List ToolCall) := do
  let names := tools.toList.map (·.name)
  let mut found : List (Nat × Bool × Option Nat) := []
  for c in native do
    let tool := toolNumber names c.name
    let parsed := (Json.parse c.args).toOption
    let fits := match parsed with | some j => tool != 0 && tools[tool - 1]!.valid j | none => false
    let ok := argsOk tool parsed.isSome fits
    let stored ← if ok then (match ← put c.args with | .ref h _ => pure (some h) | .failure _ => pure none) else pure none
    found := found ++ [(tool, ok, stored)]
  pure (replyCalls base found)

/-- One model call. A transport or provider failure is classified, never thrown. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) := do
  let st ← e.store.get
  -- cache coherence (decision 0002): each request must extend the previous one, or carry a higher epoch
  let sx ← e.stats.get
  let extends_ := sx.prevCtx.isPrefixOf req.context
  IO.eprintln s!"[core] request: {req.context.length} blocks, ~{ctxSize req.context} tokens (window {e.lim.window}), epoch {req.epoch}, extends previous: {extends_}"
  if !extends_ && !(req.epoch > sx.prevEpoch) && sx.prevCtx.length > 0 then
    IO.eprintln "[core] SPEC VIOLATION: silent cache break"
  e.stats.modify fun x => { x with prevCtx := req.context, prevEpoch := req.epoch, breaks := x.breaks + (if req.epoch > sx.prevEpoch then 1 else 0) }
  -- the spec's `issue_request_fits_or_stuck`: elision did all it could and it still does not fit: not sent
  if ctxSize req.context > e.lim.window then
    IO.eprintln "[core] request does not fit the prompt limit even after elision; not sent (overflow)"
    return [.llmFailed ⟨.overflow, none⟩]
  if req.delayMs > 0 then
    let j ← IO.rand 80 120
    IO.sleep (min (req.delayMs * j / 100) (max req.delayMs 120000)).toUInt32
  let msgs2 := #[("system", e.sysText)] ++ Lung.Native.render st req.context
  -- the closing message (the last-call instruction, the compaction prompt) and whether tools are offered are the spec's (`LungSpec.Reply`)
  let msgs := match requestTail req (Lung.Llm.summaryPrompt e.lim.window) (Lung.Llm.handoffPrompt e.lim.window) (Lung.Llm.handleIndex req.context) with
    | some t => msgs2.push ("user", t)
    | none => msgs2
  let body := Lung.Llm.chatBody e.model e.lim.maxTokens msgs (some (Json.arr (e.tools.map (·.schema)))) (toolsOff req) true
  IO.eprintln s!"[core] LLM call -> {e.model} ({req.context.length} blocks)"
  match ← (Lung.Llm.chat e.cp e.base e.key body e.lim.httpMs.toUInt32 (msgs.back?.map (·.1) != some "user")).toBaseIO with
  | .error err =>
    let (f, msg) := Lung.classifyError (toString err)
    IO.eprintln s!"[core] provider failure ({repr f.cls}): {msg}"
    pure [.llmFailed f]
  | .ok resp =>
    match Lung.Native.parseReply resp with
    | .error err => IO.eprintln s!"[core] bad reply: {err}"; pure [.llmFailed ⟨.output, none⟩]
    | .ok r =>
      if let some served := Lung.Native.servedModel resp then
        unless LungSpec.Policy.sameModel e.model served do
          e.stats.modify fun x => { x with drift := x.drift + 1 }
          IO.eprintln s!"[drift] configured {e.model}, the provider served {served}"
      if let some (pt, ct) := Lung.Llm.parseCache resp then
        IO.eprintln s!"[core] usage: prompt {pt} tokens, cached {ct}"
        e.stats.modify fun x => { x with calls := x.calls + 1, prompt := x.prompt + pt, cached := x.cached + ct }
      let text := replyText req e.lim.window r.content
      let cut := cutOff req (Lung.Native.finishReason resp)
      let native := admitCalls req r.calls
      -- the machine's calls: ids are its own; a call whose tool does not exist, or whose arguments do not parse or fit its schema, has args handle 0
      -- (refused as bad arguments)
      let base := (← e.calls.get).size
      e.calls.modify (· ++ native)
      let cs ← storeCalls (put e) e.tools base native
      let payload ← put e (storedText text native)
      let reply : SEvent := .llmReply payload r.cost cs cut
      -- a reply the provider cut off is never a finish: the agent is told, as a steer ahead of the reply (`replyEvents`), and carries on
      let note ← if cut then do
          IO.eprintln s!"[core] the provider cut the reply off (finish_reason length): {r.calls.size} tool call(s) in it are not run"
          some <$> put e cutOffNote
        else pure none
      pure (replyEvents reply cut note)

end Lung.Interp
