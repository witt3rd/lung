import LungSpec.ModelCallPlan
import Lung.Env
import Lung.Instances
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `ioStoreCalls` and `ioCallModelWithStats`
hold all orchestration, `IO` hook assembly, request-body encoding, error classification, context
rendering, and limits/environment wiring; this file only binds `Env` (`Lung.Instances.offActive`,
`Lung.Llm.chatReplyW`, `Lung.Reasoning.record`, `note`, `put`, and `statsAdapter`). -/
open LungSpec LungSpec.System LungSpec.ModelCallPlan

namespace Lung.Interp

/-- `StatsAdapter` for `Lung.Interp.Stats`, delegating `StatsSnap` projection and intake,
post-call, and reply updates to `LungSpec.ModelCallPlan.StatsAdapter`. -/
def statsAdapter : StatsAdapter Stats where
  prevCtx := Stats.prevCtx
  prevEpoch := Stats.prevEpoch
  breaks := Stats.breaks
  lastEnd := Stats.lastEnd
  gateMs := Stats.gateMs
  tools := Stats.tools
  drift := Stats.drift
  calls := Stats.calls
  prompt := Stats.prompt
  cached := Stats.cached
  setIntake := fun x prevCtx prevEpoch breaks => { x with prevCtx, prevEpoch, breaks }
  setPostCall := fun x lastEnd tools gateMs => { x with lastEnd, tools, gateMs }
  applyReply := fun x lastUsage lastReported drift calls prompt cached =>
    { x with lastUsage, lastReported, drift, calls, prompt, cached }

/-- The machine's calls for the calls the provider made, delegating to
`LungSpec.ModelCallPlan.ioStoreCalls`. -/
abbrev storeCalls :
    (String → IO Payload) → Array Lung.Ports.ToolPort → Nat → Array Lung.Native.Call → IO (List ToolCall) :=
  ioStoreCalls

/-- One model call, delegating orchestration and hook/limits wiring to
`LungSpec.ModelCallPlan.ioCallModelWithStats`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) := do
  let modalities := WireRequest.parseModalities (← IO.getEnv "LUNG_MODALITIES")
  ioCallModelWithStats
    statsAdapter
    e.stats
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
    modalities

end Lung.Interp
