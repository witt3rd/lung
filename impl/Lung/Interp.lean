import Lung.Env
import Lung.ModelCall
import LungSpec.InterpStep
/-! # The interpreter (decision 0007)

Thin I/O port binding over `LungSpec.InterpStep`: `mkInterpHooks`, `onlyIfM`, `dieM`,
`rebuildWith`, and `runGateH`/`moneyStepH`/`drivePortsH`/`driveH` hold all hook-bundle assembly,
wrappers, and step orchestration; this module only binds `Env` and OS/process primitives. -/
open LungSpec LungSpec.System

namespace Lung.Interp

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read here and not made. -/
abbrev onlyIf {α : Type} : Bool → IO α → α → IO α :=
  LungSpec.InterpStep.onlyIfM

/-- The simulated process death after the `n`th recorded event (`crashAfter`: the test hook). -/
abbrev die : Nat → IO Unit :=
  LungSpec.InterpStep.dieM IO.eprintln IO.Process.exit

private def runGitStatus (wd : String) : IO String := do
  let o ← IO.Process.output { cmd := "git", args := #["-C", wd, "status", "--porcelain"] }
  pure o.stdout

private abbrev hooks (e : Env) :
    LungSpec.InterpStep.InterpHooks IO
      Lung.Py.Sandbox Lung.Verifier.Cfg Lung.Ports.ToolPort Lung.InboxPort.Backend
      VbmLlm.OpenAI.Usage VbmLlm.Amount Lung.Spend.Ctx (IO.Ref (Option String)) :=
  LungSpec.InterpStep.mkInterpHooks
    ST.Ref.get
    ST.Ref.modify
    ST.Ref.modifyGet
    ST.Ref.set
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
    e.journal.isSome
    (fun k => (IO.getEnv k : IO (Option String)))
    (fun sb c => do let r ← sb.strike c; pure (r.ok, r.render))
    (fun g => g.workdir)
    runGitStatus
    Lung.Verifier.check
    e.store
    IO.eprintln
    (put e)
    (excerpt e)
    e.calls
    e.tools
    (·.name)
    (·.run)
    IO.monoNanosNow
    e.stats
    (fun t x => { x with tools := x.tools.merge t })
    e.pump
    pumpId
    (fun ib id text => ib.send id text)
    (fun ib => ib.list)
    LungSpec.InboxFiles.Item.id
    LungSpec.InboxFiles.Item.text
    e.seen
    (fun ib id => ib.ack id)
    e.reminders
    e.reported
    (fun en => do if let some j := e.journal then j.append en)
    (·.lastUsage)
    (·.lastReported)
    Lung.Native.render
    Lung.Spend.recentText
    e.money
    Lung.Spend.afterReply
    Lung.Spend.usageOf
    e.persisted
    IO.Process.exit
    e.stop
    ST.Ref.get
    ST.Ref.set
    (callModel e)
    (note e)
    (fun ms x => { x with gateMs := x.gateMs + ms })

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

/-- Run the host loop to quiescence (`LungSpec.InterpStep.driveH`). -/
abbrev drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn :=
  LungSpec.InterpStep.driveH (hooks e) p h report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. -/
abbrev rebuild : Array Lung.Jnl.Entry → Except String (Lung.Limits × Array String × List SEvent × List String) :=
  LungSpec.InterpStep.rebuildWith Lung.Limits.ofJson

end Lung.Interp
