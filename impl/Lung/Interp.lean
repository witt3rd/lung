import Lung.Env
import Lung.ModelCall
import LungSpec.InterpStep
/-! # The interpreter (decision 0007)

Thin I/O port binding over `LungSpec.InterpStep`: `InterpHooks` + `runGateH`/`moneyStepH`/`drivePortsH`/`driveH`
hold all step orchestration and hook wiring; this module only binds `Env` and OS/process primitives. -/
open LungSpec LungSpec.System

namespace Lung.Interp

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read here and not made. -/
def onlyIf {α : Type} (flag : Bool) (act : IO α) (dflt : α) : IO α := if flag then act else pure dflt

/-- The simulated process death after the `n`th recorded event (`crashAfter`: the test hook). -/
def die (n : Nat) : IO Unit := do
  IO.eprintln s!"[crash] simulated process death after recording event {n}, before its effects"
  IO.Process.exit 9

private def hooks (e : Env) :
    LungSpec.InterpStep.InterpHooks IO
      Lung.Py.Sandbox Lung.Verifier.Cfg Lung.Ports.ToolPort Lung.InboxPort.Backend
      VbmLlm.OpenAI.Usage VbmLlm.Amount Lung.Spend.Ctx (IO.Ref (Option String)) where
  sandbox := e.sandbox
  gate := e.gate
  inbox := e.inbox
  spend := e.lim.spend
  admitCap := e.lim.admitCap
  intent := e.intent
  replyEnds := e.replyEnds
  session := e.session
  outcomes := e.outcomes
  crashAfter := e.crashAfter
  hasJournal := e.journal.isSome
  getEnv := fun k => (IO.getEnv k : IO (Option String))
  strike := fun sb c => do let r ← sb.strike c; pure (r.ok, r.render)
  gateWorkdir := fun g => g.workdir
  runGitStatus := fun wd => do
    let o ← IO.Process.output { cmd := "git", args := #["-C", wd, "status", "--porcelain"] }
    pure o.stdout
  verifierCheck := fun g text strike changed excerpt => Lung.Verifier.check g text strike changed excerpt
  getStore := e.store.get
  eprintln := IO.eprintln
  putText := put e
  excerpt := excerpt e
  getCall := fun id => do pure (← e.calls.get)[id]!
  getPort := fun slot => e.tools[slot]!
  portName := (·.name)
  portRun := fun p args => p.run args
  monoNanosNow := IO.monoNanosNow
  recordTools := fun t => e.stats.modify fun x => { x with tools := x.tools.merge t }
  pump := e.pump
  pumpId := pumpId
  sendInbox := fun ib id text => do let _ ← ib.send id text
  listInbox := fun ib => do pure ((← ib.list).toList.map fun it => (it.id, it.text))
  getSeen := e.seen.get
  ackInbox := fun ib id => ib.ack id
  addSeen := fun ids => e.seen.modify (ids ++ ·)
  getReminders := e.reminders.get
  getReported := e.reported.get
  setReminders := e.reminders.set
  setReported := e.reported.set
  appendJournal := fun en => do if let some j := e.journal then j.append en
  getMoneyStats := do let st ← e.stats.get; pure (st.lastUsage, st.lastReported)
  getRecentText := fun ctx => do pure (Lung.Spend.recentText (Lung.Native.render (← e.store.get) ctx))
  getMoney := e.money.get
  afterReply := Lung.Spend.afterReply
  usageOf := Lung.Spend.usageOf
  setMoney := e.money.set
  incPersisted := e.persisted.modifyGet fun n => (n + 1, n + 1)
  die := die
  getStop := e.stop.get
  getReport := ST.Ref.get
  setReport := ST.Ref.set
  callModel := callModel e
  noteGate := note e
  addGateMs := fun ms => e.stats.modify fun x => { x with gateMs := x.gateMs + ms }

/-- Perform a run's end as the spec decided it (`LungSpec.InterpStep.applyEndH`). -/
def applyEnd (e : Env) (report : IO.Ref (Option String)) (r : Option (Option LungSpec.Entry × String)) : IO Unit :=
  LungSpec.InterpStep.applyEndH (hooks e) report r

/-- The verifier handler (`LungSpec.InterpStep.runGateH`). -/
def runGate (e : Env) (reply : Payload) : IO SEvent :=
  LungSpec.InterpStep.runGateH (hooks e) reply

/-- One tool call (`LungSpec.InterpStep.runCallH`). -/
def runCall (e : Env) (c : ToolCall) : IO (SEvent × String × Nat) :=
  LungSpec.InterpStep.runCallH (hooks e) c

/-- A batch (`LungSpec.InterpStep.runBatchH`). -/
def runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) :=
  LungSpec.InterpStep.runBatchH (hooks e) batch

/-- The inbox, polled at every boundary (`LungSpec.InterpStep.pollH`). -/
def poll (e : Env) : IO (List (SEvent × Option String)) :=
  LungSpec.InterpStep.pollH (hooks e)

/-- The reminder the harness may give, once (`LungSpec.InterpStep.remindH`). -/
def remind (e : Env) (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : IO (Option Payload) :=
  LungSpec.InterpStep.remindH (hooks e) req calls truncated

/-- **The run's money, after one model call** (`LungSpec.InterpStep.moneyStepH`). -/
def moneyStep (e : Env) (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) : IO Bool :=
  LungSpec.InterpStep.moneyStepH (hooks e) h report evs

/-- The rest of one model call that was not stopped by its money (`LungSpec.InterpStep.afterCallH`). -/
def afterCall (e : Env) (h' : Host) (req : LlmReq) (evs : List SEvent) : IO (List (SEvent × Option String)) :=
  LungSpec.InterpStep.afterCallH (hooks e) h' req evs

/-- Run the host loop to quiescence (`LungSpec.InterpStep.driveH`). -/
def drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn :=
  LungSpec.InterpStep.driveH (hooks e) p h report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) :=
  LungSpec.rebuild (LungSpec.InterpPlan.limitsOfHeader Lung.Limits.ofJson) entries

end Lung.Interp
