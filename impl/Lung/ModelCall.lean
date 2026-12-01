import LungSpec.Reply
import Lung.Env
import Lung.Spend
import Lung.Instances
import Std.Time
/-! # The model-call handler (decision 0007): one call, answered by events

The `callLlm` port's handler: build the request from the context (rendered by `Lung.Native`, shaped by `LungSpec.Reply`), refuse a prompt that
cannot fit, count cache coherence and drift, call the provider (`Lung.Llm.chatReply`), classify a failure, read the reply (`LungSpec.WireReply`). What the request is
shown (no tools on the last call), which calls of the reply count, which carry arguments that may run, and what a cut-off reply becomes are
decided in the spec (`LungSpec.Reply`, with theorems); this performs the call and stores the texts. Suites: the scripts below (overflow,
streaming and the cut-off, drift, a tool turn) and `lung-check` (`Lung.ReplyCheck`: the decisions against the code they replaced). -/
open LungSpec LungSpec.System LungSpec.Reply LungSpec.ModelPlan Lean

namespace Lung.Interp

/-- The machine's calls for the calls the provider made: `callCheck` (the spec) finds each one's tool number, whether its arguments may run and the text to store, from the
tool list's names and each tool's own schema verdict; `replyCalls` numbers them; this asks the ports and stores the arguments that are to run, through `put`. -/
def storeCalls (put : String → IO Payload) (tools : Array Lung.Ports.ToolPort) (base : Nat) (native : Array Lung.Native.Call) : IO (List ToolCall) := do
  let names := tools.toList.map (·.name)
  let valid (slot : Nat) (j : LeanJson.Compat.Json) : Bool := (tools[slot]?.map (·.valid j)).getD false
  let mut found : List (Nat × Bool × Option Nat) := []
  for c in native do
    let (tool, ok, text) := callCheck names valid c
    let stored ← text.mapM put
    found := found ++ [(tool, ok, stored.bind storedHandle)]
  pure (replyCalls base found)

/-- One model call. A transport or provider failure is classified, never thrown. What the request is against the previous one and the window, what is said and what each
outcome becomes are `LungSpec.ModelPlan`; this reads the world, calls the provider and performs what comes back. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) := do
  let st ← e.store.get
  let sx ← e.stats.get
  let plan := intake e.lim.window sx.prevCtx sx.prevEpoch sx.breaks req
  IO.eprintln plan.say
  plan.warn.forM IO.eprintln
  e.stats.modify fun x => { x with prevCtx := plan.prevCtx, prevEpoch := plan.prevEpoch, breaks := plan.breaks }
  if let some (line, ev) := plan.refused then
    IO.eprintln line
    return [ev]
  let waitMs ← match plan.delay with
    | some d => do
      let j ← IO.rand jitterLo jitterHi
      IO.sleep (sleepMs d j).toUInt32
      pure (sleepMs d j)
    | none => pure 0
  -- the owner's off switch, read at every call boundary, last thing before the request is built (after any retry wait) (`LungSpec.Off.callGate`): refused typed, not sent, and the agent ends (`off_ends_turn`)
  if let some (line, ev) := LungSpec.Off.callGate (← Lung.Instances.offActive) then
    IO.eprintln line
    return [ev]
  let closing := closingK e.outcomes e.lim.ctxLimit req
  let rendered := Lung.Native.render st req.context
  -- THE HISTORY: the system text and the rendered context, and nothing else (`LungSpec.CacheMark.history`) — the tail messages below come after it
  let hist := requestMsgs e.sysText rendered none
  let msgs := requestMsgs e.sysText rendered closing
  -- THE CACHE MARKER (decision 0002, `LungSpec.CacheMark`): the index of the last message of the HISTORY that can carry it, computed over `hist` alone, so no tail message (the closing
  -- message, the ephemeral notice) is ever marked (`CacheMark.no_tail_marked`). Off (`LUNG_CACHE` unset, the default), `cacheAt` is `none` and the bytes are today's (`CacheMark.encode_off`).
  let cacheAt := LungSpec.CacheMark.cacheAt (LungSpec.CacheMark.settingOf e.lim.cache) hist.toList
  let body := Lung.Llm.chatBody e.model e.lim.maxTokens msgs e.toolDecls (toolsOffK e.outcomes req) true e.lim.reasoning cacheAt
  IO.eprintln (callLine e.model req.context.length)
  -- the per-call numbers (`LungSpec.CallNumbers`): the clock before the request and after the response; the arithmetic and the record are the spec's (`callRec`)
  let tSend ← IO.monoNanosNow
  let result ← (Lung.Llm.chatReplyW e.cp e.base e.key body e.lim.httpMs.toUInt32 (agentInitiated msgs) (if closing.isSome then .closing else .turn)).toBaseIO
  let tEnd ← IO.monoNanosNow
  let wall := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  e.stats.modify fun x => { x with lastEnd := tEnd, tools := .none, gateMs := 0 }
  let classified := result.mapError fun err => Lung.classifyError (toString err)
  match planOutcome (Lung.Native.weigh e.lim) e.lim.spend e.model e.outcomes e.lim.ctxLimit req sx.lastEnd tSend tEnd waitMs sx.gateMs wall sx.tools classified with
  | .failed callRecord say evs =>
    note e callRecord
    IO.eprintln say
    pure evs
  | .ok act =>
    note e act.record
    e.stats.modify fun x =>
      { x with
        lastUsage := act.lastUsage
        lastReported := act.lastReported
        drift := x.drift + if act.driftLine.isSome then 1 else 0
        calls := x.calls + if act.cacheHit.isSome then 1 else 0
        prompt := x.prompt + (act.cacheHit.map (·.1)).getD 0
        cached := x.cached + (act.cacheHit.map (·.2)).getD 0 }
    act.driftLine.forM IO.eprintln
    act.usageLog.forM IO.eprintln
    let base := (← e.calls.get).size
    e.calls.modify (· ++ act.native)
    let cs ← storeCalls (put e) e.tools base act.native
    let payload ← put e act.storedText
    let note ← act.cutNote.mapM fun (line, text) => do IO.eprintln line; put e text
    if let (some rc, some j) := (e.reasoning, e.journal) then Lung.Reasoning.record rc j act.reasoning act.reasoningTokens
    pure (finish payload act.weight cs act.cut note)

end Lung.Interp
