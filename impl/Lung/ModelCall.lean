import LungSpec.ModelCallPlan
import Lung.Env
import Lung.Spend
import Lung.Instances
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `ioModelCallHooks`, `ioModelCallEnv`,
`ioStoreCalls`, and `ioCallModel` hold all orchestration, `IO` hook assembly, and environment
wiring; this file only binds `Env` (`Lung.Instances.offActive`, `Lung.Native`, `Lung.Llm`,
`Lung.classifyError`, `Lung.Reasoning.record`, `note`, `put`). -/
open LungSpec LungSpec.System LungSpec.Reply LungSpec.ModelPlan LungSpec.ModelCallPlan

namespace Lung.Interp

private abbrev ioHooks (e : Env) :
    ModelCallHooks IO IO.Ref Lung.Ports.ToolPort IO.Error Lung.Reasoning.Cfg Lung.Jnl.Journal :=
  ioModelCallHooks
    e.stats
    (fun sx => ⟨sx.prevCtx, sx.prevEpoch, sx.breaks, sx.lastEnd, sx.gateMs, sx.tools⟩)
    (fun prevCtx prevEpoch breaks x => { x with prevCtx, prevEpoch, breaks })
    (fun tEnd x => { x with lastEnd := tEnd, tools := .none, gateMs := 0 })
    (fun act x =>
      { x with
        lastUsage := act.lastUsage
        lastReported := act.lastReported
        drift := x.drift + act.driftDelta
        calls := x.calls + act.callsDelta
        prompt := x.prompt + act.promptDelta
        cached := x.cached + act.cachedDelta })
    Lung.Instances.offActive
    Lung.Native.render
    Lung.Llm.chatReplyW
    (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
      Lung.Llm.chatBody model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt)
    Lung.classifyError
    (note e)
    (put e)
    Lung.Reasoning.record
    (Lung.Native.weigh e.lim)

private abbrev envOf (e : Env) :
    ModelCallEnv IO.Ref Lung.Ports.ToolPort Lung.Reasoning.Cfg Lung.Jnl.Journal :=
  ioModelCallEnv
    e.store
    e.calls
    e.tools
    e.toolDecls
    e.model
    e.base
    e.key
    e.cp
    e.sysText
    e.lim.maxTokens
    e.lim.httpMs
    e.lim.reasoning
    e.lim.window
    e.lim.ctxLimit
    e.lim.cache
    e.lim.spend
    e.outcomes
    e.reasoning
    e.journal

/-- The machine's calls for the calls the provider made, delegating to
`LungSpec.ModelCallPlan.ioStoreCalls`. -/
abbrev storeCalls :
    (String → IO Payload) → Array Lung.Ports.ToolPort → Nat → Array Lung.Native.Call → IO (List ToolCall) :=
  ioStoreCalls

/-- One model call, delegating orchestration and hook wiring to
`LungSpec.ModelCallPlan.ioCallModel`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) :=
  ioCallModel (ioHooks e) (envOf e) req

end Lung.Interp
