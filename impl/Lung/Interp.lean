import Lung.Env
import Lung.ModelCall
import LungSpec.InterpStep
/-! # The interpreter (decision 0007)

Thin I/O port binding over `LungSpec.InterpStep`: `InterpStatsAdapter`, `ioDie`, `ioRebuild`,
`ioInterpHooksWithStats`, `ioDriveWithStats`, `onlyIfM`, and `runGateH`/`moneyStepH`/`drivePortsH`
hold all `Stats` update helpers, `IO` wrappers, hook-bundle assembly, and step orchestration; this
module only binds `Env` fields and `Stats` accessors. -/
open LungSpec LungSpec.System

namespace Lung.Interp

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read here and not made. -/
abbrev onlyIf {α : Type} : Bool → IO α → α → IO α :=
  LungSpec.InterpStep.onlyIfM

/-- The simulated process death after the `n`th recorded event (`crashAfter`: the test hook). -/
abbrev die : Nat → IO Unit :=
  LungSpec.InterpStep.ioDie

private abbrev interpStatsAdapter :
    LungSpec.InterpStep.InterpStatsAdapter Stats VbmLlm.OpenAI.Usage VbmLlm.Amount where
  tools := Stats.tools
  setTools := fun s t => { s with tools := t }
  gateMs := Stats.gateMs
  setGateMs := fun s ms => { s with gateMs := ms }
  lastUsage := Stats.lastUsage
  lastReported := Stats.lastReported

private abbrev hooks (e : Env) :
    LungSpec.InterpStep.InterpHooks IO
      Lung.Py.Sandbox Lung.Verifier.Cfg Lung.Ports.ToolPort Lung.InboxPort.Backend
      VbmLlm.OpenAI.Usage VbmLlm.Amount Lung.Spend.Ctx (IO.Ref (Option String)) :=
  LungSpec.InterpStep.ioInterpHooksWithStats
    interpStatsAdapter
    e.sandbox
    e.gate
    e.inbox
    e.lim.spend
    e.lim.admitCap
    e.intent
    e.replyEnds
    e.session
    e.outcomes
    e.crashAfter
    e.journal
    Lung.Jnl.Journal.append
    Lung.Py.Sandbox.strike
    e.store
    (put e)
    (excerpt e)
    e.calls
    e.tools
    e.stats
    e.pump
    e.seen
    e.reminders
    e.reported
    Lung.Native.render
    Lung.Spend.recentText
    e.money
    Lung.Spend.afterReply
    Lung.Spend.usageOf
    e.persisted
    e.stop
    (callModel e)
    (note e)

/-- Perform a run's end as the spec decided it (`LungSpec.InterpStep.applyEndH`). -/
abbrev applyEnd (e : Env) (report : IO.Ref (Option String)) (r : Option (Option LungSpec.Entry × String)) : IO Unit :=
  LungSpec.InterpStep.applyEndH (hooks e) report r

/-- The verifier handler (`LungSpec.InterpStep.runGateH`). -/
abbrev runGate (e : Env) (reply : Payload) : IO SEvent :=
  LungSpec.InterpStep.runGateH (hooks e) reply

/-- One tool call (`LungSpec.InterpStep.runCallH`). -/
abbrev runCall (e : Env) (c : ToolCall) : IO (SEvent × String × Nat) :=
  LungSpec.InterpStep.runCallH (hooks e) c

/-- A batch (`LungSpec.InterpStep.runBatchH`). -/
abbrev runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) :=
  LungSpec.InterpStep.runBatchH (hooks e) batch

/-- The inbox, polled at every boundary (`LungSpec.InterpStep.pollH`). -/
abbrev poll (e : Env) : IO (List (SEvent × Option String)) :=
  LungSpec.InterpStep.pollH (hooks e)

/-- The reminder the harness may give, once (`LungSpec.InterpStep.remindH`). -/
abbrev remind (e : Env) (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : IO (Option Payload) :=
  LungSpec.InterpStep.remindH (hooks e) req calls truncated

/-- **The run's money, after one model call** (`LungSpec.InterpStep.moneyStepH`). -/
abbrev moneyStep (e : Env) (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) : IO Bool :=
  LungSpec.InterpStep.moneyStepH (hooks e) h report evs

/-- The rest of one model call that was not stopped by its money (`LungSpec.InterpStep.afterCallH`). -/
abbrev afterCall (e : Env) (h' : Host) (req : LlmReq) (evs : List SEvent) : IO (List (SEvent × Option String)) :=
  LungSpec.InterpStep.afterCallH (hooks e) h' req evs

/-- Run the host loop to quiescence (`LungSpec.InterpStep.ioDriveWithStats`). -/
abbrev drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn :=
  LungSpec.InterpStep.ioDriveWithStats
    interpStatsAdapter
    e.sandbox
    e.gate
    e.inbox
    e.lim.spend
    e.lim.admitCap
    e.intent
    e.replyEnds
    e.session
    e.outcomes
    e.crashAfter
    e.journal
    Lung.Jnl.Journal.append
    Lung.Py.Sandbox.strike
    e.store
    (put e)
    (excerpt e)
    e.calls
    e.tools
    e.stats
    e.pump
    e.seen
    e.reminders
    e.reported
    Lung.Native.render
    Lung.Spend.recentText
    e.money
    Lung.Spend.afterReply
    Lung.Spend.usageOf
    e.persisted
    e.stop
    (callModel e)
    (note e)
    p h report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. -/
abbrev rebuild : Array Lung.Jnl.Entry → Except String (Lung.Limits × Array String × List SEvent × List String) :=
  LungSpec.InterpStep.ioRebuild Lung.Limits.ofJson

end Lung.Interp
