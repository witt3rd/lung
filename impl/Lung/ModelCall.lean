import LungSpec.ModelCallPlan
import Lung.Env
import Lung.Spend
import Lung.Instances
import Std.Time
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `mkModelCallHooks`, `mkModelCallEnv`,
`storeCallsH`, and `callModelH` hold all orchestration, hook assembly, and environment wiring;
this file only binds `Env` (`IO.Ref`, `IO.eprintln`, `IO.rand`, `IO.sleep`, `IO.monoNanosNow`,
`Std.Time.Timestamp.now`, `Lung.Instances.offActive`, `Lung.Native`, `Lung.Llm`,
`Lung.classifyError`, `Lung.Reasoning.record`). -/
open LungSpec LungSpec.System LungSpec.Reply LungSpec.ModelPlan LungSpec.ModelCallPlan Lean

namespace Lung.Interp

private abbrev ioHooks (e : Env) :
    ModelCallHooks IO IO.Ref Lung.Ports.ToolPort IO.Error Lung.Reasoning.Cfg Lung.Jnl.Journal :=
  mkModelCallHooks
    ST.Ref.get
    ST.Ref.modify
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
    IO.eprintln
    IO.rand
    IO.sleep
    Lung.Instances.offActive
    Lung.Native.render
    IO.monoNanosNow
    Std.Time.Timestamp.now
    LungSpec.ToolPorts.ToolPortM.name
    LungSpec.ToolPorts.ToolPortM.valid
    EIO.toBaseIO
    Lung.Llm.chatReplyW
    (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
      Lung.Llm.chatBody model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt)
    Lung.classifyError
    toString
    (note e)
    (put e)
    Lung.Reasoning.record
    (Lung.Native.weigh e.lim)

private abbrev envOf (e : Env) :
    ModelCallEnv IO.Ref Lung.Ports.ToolPort Lung.Reasoning.Cfg Lung.Jnl.Journal :=
  mkModelCallEnv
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
`LungSpec.ModelCallPlan.storeCallsH`. -/
abbrev storeCalls :
    (String → IO Payload) → Array Lung.Ports.ToolPort → Nat → Array Lung.Native.Call → IO (List ToolCall) :=
  storeCallsH LungSpec.ToolPorts.ToolPortM.name LungSpec.ToolPorts.ToolPortM.valid

/-- One model call, delegating orchestration and hook wiring to
`LungSpec.ModelCallPlan.callModelH`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) :=
  callModelH (ioHooks e) (envOf e) req

end Lung.Interp
