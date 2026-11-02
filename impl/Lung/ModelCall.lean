import Lung.Env
/-! # The model-call handler (decision 0007): one call, answered by events

The `callLlm` port's handler: build the request from the context (rendered by `Lung.Native`), refuse a prompt that cannot fit, count cache
coherence and drift, call the provider (`Lung.Llm.chat`), classify a failure, parse the reply and its tool calls, and turn a cut-off
reply into a steer. Suites: the scripts below (overflow, streaming and the cut-off, drift, a tool turn). -/
open LungSpec LungSpec.System Lean

namespace Lung.Interp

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
  let msgs1 := if req.final && !req.handoff then
      msgs2.push ("user", "This is your last call. Answer now in plain text from what you have; do not use a tool call.") else msgs2
  let msgs := if req.handoff then
      msgs2.push ("user", (if req.summary then Lung.Llm.summaryPrompt e.lim.window else Lung.Llm.handoffPrompt e.lim.window) ++ Lung.Llm.handleIndex req.context)
    else msgs1
  let body := Lung.Llm.chatBody e.model e.lim.maxTokens msgs (some (Json.arr (e.tools.map (·.schema)))) (req.final || req.handoff) true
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
      let text := if req.handoff then (r.content.take (3 * (e.lim.window / 8) - 3)).toString else r.content
      let cutOff := Lung.Native.finishReason resp == some "length" && !req.handoff && !req.final
      let native := if req.handoff || req.final then #[] else r.calls
      -- the machine's calls: ids are its own; a call whose arguments do not parse has args handle 0 (refused as bad arguments)
      let base := (← e.calls.get).size
      e.calls.modify (· ++ native)
      let mut cs : List ToolCall := []
      for i in [0:native.size] do
        let c := native[i]!
        -- the port's own name picks the tool; arguments that do not parse or fit its schema are marked with handle 0 (the machine refuses)
        let idx? := e.tools.findIdx? (·.name == c.name)
        let args ← match idx?, (Json.parse c.args).toOption with
          | some idx, some j =>
            if e.tools[idx]!.valid j then (match ← put e c.args with | .ref h _ => pure h | .failure _ => pure 0) else pure 0
          | _, _ => pure 0
        cs := cs ++ [⟨base + i, match idx? with | some idx => idx + 1 | none => 0, args⟩]
      let payload ← put e (if native.isEmpty then text else Lung.Native.encodeAssistant text native)
      let reply : SEvent := .llmReply payload r.cost cs cutOff
      if cutOff then
        -- a reply the provider cut off is never a finish: the agent is told, as a steer ahead of the reply, and carries on
        IO.eprintln s!"[core] the provider cut the reply off (finish_reason length): {r.calls.size} tool call(s) in it are not run"
        match ← put e "[your last reply was cut off by the provider's output limit, so no tool call in it was run. Continue in smaller steps.]" with
        | .ref h n => pure [.deliver .owner ⟨1, .ref h n⟩, reply]
        | .failure _ => pure [reply]
      else pure [reply]

end Lung.Interp
