import LungSpec.ModelCallPlan
import Lung.Env
import Lung.Spend
import Lung.Instances
import Std.Time
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `storeCallsM` and `callModelM` hold all
orchestration and decisions; this file only binds `Env` (`IO.Ref`, `IO.eprintln`, `IO.rand`,
`IO.sleep`, `IO.monoNanosNow`, `Std.Time.Timestamp.now`, `Lung.Instances.offActive`,
`Lung.Native`, `Lung.Llm`, `Lung.classifyError`, `Lung.Reasoning.record`). -/
open LungSpec LungSpec.System LungSpec.Reply LungSpec.ModelPlan LungSpec.ModelCallPlan Lean

namespace Lung.Interp

/-- The machine's calls for the calls the provider made, delegating orchestration to
`LungSpec.ModelCallPlan.storeCallsM`. -/
def storeCalls (put : String → IO Payload) (tools : Array Lung.Ports.ToolPort) (base : Nat)
    (native : Array Lung.Native.Call) : IO (List ToolCall) :=
  storeCallsM put (tools.toList.map (·.name))
    (fun slot j => (tools[slot]?.map (·.valid j)).getD false)
    base native.toList

/-- One model call, delegating orchestration to `LungSpec.ModelCallPlan.callModelM`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) :=
  callModelM
    e.store.get
    (do
      let sx ← e.stats.get
      pure ⟨sx.prevCtx, sx.prevEpoch, sx.breaks, sx.lastEnd, sx.gateMs, sx.tools⟩)
    IO.eprintln
    (fun prevCtx prevEpoch breaks =>
      e.stats.modify fun x => { x with prevCtx, prevEpoch, breaks })
    (fun lo hi => IO.rand lo hi)
    (fun ms => IO.sleep ms.toUInt32)
    Lung.Instances.offActive
    Lung.Native.render
    (fun msgs toolsOff cacheAt _closing =>
      let body := Lung.Llm.chatBody e.model e.lim.maxTokens msgs e.toolDecls toolsOff true e.lim.reasoning cacheAt
      (do
        let result ← (Lung.Llm.chatReplyW e.cp e.base e.key body e.lim.httpMs.toUInt32
          (agentInitiated msgs) (progressKind (closingK e.outcomes e.lim.ctxLimit req))).toBaseIO
        pure (result.mapError fun err => Lung.classifyError (toString err))))
    IO.monoNanosNow
    (do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat)
    (fun tEnd => e.stats.modify fun x => { x with lastEnd := tEnd, tools := .none, gateMs := 0 })
    (note e)
    (fun act =>
      e.stats.modify fun x =>
        { x with
          lastUsage := act.lastUsage
          lastReported := act.lastReported
          drift := x.drift + act.driftDelta
          calls := x.calls + act.callsDelta
          prompt := x.prompt + act.promptDelta
          cached := x.cached + act.cachedDelta })
    (fun native => do
      let base := (← e.calls.get).size
      e.calls.modify (· ++ native)
      pure base)
    (storeCalls (put e) e.tools)
    (put e)
    (fun text tokens =>
      if let (some rc, some j) := (e.reasoning, e.journal) then
        Lung.Reasoning.record rc j text tokens
      else pure ())
    ⟨e.lim.window, e.lim.ctxLimit, e.outcomes, e.sysText, e.lim.cache, e.model, e.lim.spend, Lung.Native.weigh e.lim⟩
    req

end Lung.Interp
