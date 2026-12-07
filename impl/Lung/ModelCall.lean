import LungSpec.ModelCallPlan
import Lung.Env
import Lung.Instances
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `ioStoreCalls` and `ioCallModelOfLimits`
hold all orchestration, `IO` hook assembly, request-body encoding, error classification, context
rendering, and limits/environment wiring; this file only binds `Env` (`Lung.Instances.offActive`,
`Lung.Llm.chatReplyW`, `Lung.Reasoning.record`, `note`, `put`, and `Stats` accessors). -/
open LungSpec LungSpec.System LungSpec.ModelCallPlan

namespace Lung.Interp

/-- The machine's calls for the calls the provider made, delegating to
`LungSpec.ModelCallPlan.ioStoreCalls`. -/
abbrev storeCalls :
    (String → IO Payload) → Array Lung.Ports.ToolPort → Nat → Array Lung.Native.Call → IO (List ToolCall) :=
  ioStoreCalls

/-- One model call, delegating orchestration and hook/limits wiring to
`LungSpec.ModelCallPlan.ioCallModelOfLimits`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) :=
  ioCallModelOfLimits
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
    Lung.Llm.chatReplyW
    (note e)
    (put e)
    Lung.Reasoning.record
    e.store
    e.calls
    e.tools
    e.toolDecls
    e.model
    e.base
    e.key
    e.cp
    e.sysText
    e.lim
    e.outcomes
    e.reasoning
    e.journal
    req

end Lung.Interp
