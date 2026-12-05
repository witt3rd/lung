import LungSpec.ModelCallPlan
import Lung.Env
import Lung.Spend
import Lung.Instances
import Std.Time
/-! # The model-call handler (decision 0007): one call, answered by events

Thin I/O port binding over `LungSpec.ModelCallPlan`: `storeCallsFromToolsM` and
`callModelWithHooksM` hold all orchestration and hook wiring; this file only binds `Env`
(`IO.Ref`, `IO.eprintln`, `IO.rand`, `IO.sleep`, `IO.monoNanosNow`, `Std.Time.Timestamp.now`,
`Lung.Instances.offActive`, `Lung.Native`, `Lung.Llm`, `Lung.classifyError`, `Lung.Reasoning.record`). -/
open LungSpec LungSpec.System LungSpec.Reply LungSpec.ModelPlan LungSpec.ModelCallPlan Lean

namespace Lung.Interp

private def ioHooks (e : Env) :
    ModelCallHooks IO IO.Ref Lung.Ports.ToolPort IO.Error Lung.Reasoning.Cfg Lung.Jnl.Journal where
  getRef := fun r => r.get
  modifyRef := fun r f => r.modify f
  getStatsSnap := do
    let sx ← e.stats.get
    pure ⟨sx.prevCtx, sx.prevEpoch, sx.breaks, sx.lastEnd, sx.gateMs, sx.tools⟩
  setIntakeStats := fun prevCtx prevEpoch breaks =>
    e.stats.modify fun x => { x with prevCtx, prevEpoch, breaks }
  setPostCallStats := fun tEnd =>
    e.stats.modify fun x => { x with lastEnd := tEnd, tools := .none, gateMs := 0 }
  applyReplyStats := fun act =>
    e.stats.modify fun x =>
      { x with
        lastUsage := act.lastUsage
        lastReported := act.lastReported
        drift := x.drift + act.driftDelta
        calls := x.calls + act.callsDelta
        prompt := x.prompt + act.promptDelta
        cached := x.cached + act.cachedDelta }
  log := IO.eprintln
  rand := fun lo hi => IO.rand lo hi
  sleep := fun ms => IO.sleep ms
  offActive := Lung.Instances.offActive
  renderCtx := Lung.Native.render
  monoNanosNow := IO.monoNanosNow
  nowTimestamp := Std.Time.Timestamp.now
  toolName := (·.name)
  toolValid := fun t j => t.valid j
  chatReplyW := fun cp base key body timeoutMs agentInit kind =>
    (Lung.Llm.chatReplyW cp base key body timeoutMs agentInit kind).toBaseIO
  chatBody := fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
    Lung.Llm.chatBody model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt
  classifyError := Lung.classifyError
  errToString := toString
  noteRec := note e
  putText := put e
  recordReasoning := Lung.Reasoning.record
  weigh := Lung.Native.weigh e.lim

private def envOf (e : Env) :
    ModelCallEnv IO.Ref Lung.Ports.ToolPort Lung.Reasoning.Cfg Lung.Jnl.Journal where
  storeRef := e.store
  callsRef := e.calls
  tools := e.tools
  toolDecls := e.toolDecls
  model := e.model
  base := e.base
  key := e.key
  cp := e.cp
  sysText := e.sysText
  maxTokens := e.lim.maxTokens
  httpMs := e.lim.httpMs
  reasoningOpt := e.lim.reasoning
  window := e.lim.window
  ctxLimit := e.lim.ctxLimit
  cache := e.lim.cache
  spend := e.lim.spend
  outcomes := e.outcomes
  reasoningCfg := e.reasoning
  journal := e.journal

/-- The machine's calls for the calls the provider made, delegating to
`LungSpec.ModelCallPlan.storeCallsWithM`. -/
def storeCalls (put : String → IO Payload) (tools : Array Lung.Ports.ToolPort) (base : Nat)
    (native : Array Lung.Native.Call) : IO (List ToolCall) :=
  storeCallsWithM (·.name) (fun t j => t.valid j) put tools base native

/-- One model call, delegating orchestration and hook wiring to
`LungSpec.ModelCallPlan.callModelWithHooksM`. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) :=
  callModelWithHooksM (ioHooks e) (envOf e) req

end Lung.Interp
