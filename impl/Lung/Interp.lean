import Lung.Env
import Lung.ModelCall
import LungSpec.SessionRound
import LungSpec.InterpRun
import LungSpec.InterpStep
/-! # The interpreter (decision 0007)

Run the proved machine and answer its actions. All ordering is `hostStep` (proved); this module performs the list in order: the verifier
and tool handlers' connections, the inbox poll, the loop, and the rebuild of a state from a journal. -/
open LungSpec LungSpec.System

namespace Lung.Interp

/-- Perform a run's end as the spec decided it (`LungSpec.System.endReport`, or `LungSpec.SessionRound.endReportR` under the session switch;
orchestration in `LungSpec.InterpStep.applyEndM`). -/
def applyEnd (e : Env) (report : IO.Ref (Option String)) (r : Option (Option LungSpec.Entry × String)) : IO Unit :=
  LungSpec.InterpStep.applyEndM (fun en => do for j in e.journal do j.append en) (fun t => report.set t) r

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read here and not made. -/
def onlyIf {α : Type} (flag : Bool) (act : IO α) (dflt : α) : IO α := if flag then act else pure dflt

/-- The verifier handler: ask the port whether this finish may stand; a refusal's feedback is stored for the agent to read. What a verdict says, stores and
becomes as an event is `LungSpec.InterpPlan.gatePlan` and `gateDone`; orchestration lives in `LungSpec.InterpStep.runGateM`. -/
def runGate (e : Env) (reply : Payload) : IO SEvent := do
  let watched := LungSpec.ProcProgress.enabledOf (← IO.getEnv "LUNG_PROC_PROGRESS")
  let strike (cmd : String) : IO (Bool × String) :=
    if watched then
      LungSpec.InterpStep.strikeWatchedM e.sandbox (fun sb c => do let r ← sb.strike c; pure (r.ok, r.render)) cmd
    else
      LungSpec.InterpStep.strikeM e.sandbox (fun sb c => do let r ← sb.strike c; pure (r.ok, r.render)) cmd
  let check (g : Lung.Verifier.Cfg) (text : String) : IO (Option String) :=
    let changed : IO Bool := do
      let o ← IO.Process.output { cmd := "git", args := #["-C", g.workdir, "status", "--porcelain"] }
      pure (LungSpec.InterpPlan.changedOf o.stdout)
    Lung.Verifier.check g text strike changed pure
  LungSpec.InterpStep.runGateM e.gate e.store.get check IO.eprintln (fun msg => do put e (← excerpt e "verify" msg)) reply

/-- One tool call, run by its port and answered with the (excerpted) result, paired by the machine's call id (`LungSpec.InterpPlan.callDone`; orchestration in `LungSpec.InterpStep.runCallM`). -/
def runCall (e : Env) (c : ToolCall) : IO (SEvent × String × Nat) :=
  LungSpec.InterpStep.runCallM (fun id => do pure (← e.calls.get)[id]!) (fun slot => e.tools[slot]!)
    (·.name) (fun p args => p.run args) IO.monoNanosNow (excerpt e) IO.eprintln (put e) c

/-- A batch. Python's guest is one process with shared variables, so this handler runs its calls one after another (`LungSpec.InterpStep.runBatchM`). -/
def runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) :=
  LungSpec.InterpStep.runBatchM (runCall e) IO.monoNanosNow
    (fun t => e.stats.modify fun x => { x with tools := x.tools.merge t }) batch

/-- The inbox, polled at every boundary (`LungSpec.InterpStep.pollM`). -/
def poll (e : Env) : IO (List (SEvent × Option String)) :=
  LungSpec.InterpStep.pollM e.inbox e.pump IO.monoNanosNow pumpId (fun ib id text => do let _ ← ib.send id text)
    (fun ib => do pure ((← ib.list).toList.map fun it => (it.id, it.text))) e.seen.get (fun ib id => ib.ack id)
    (excerpt e "inbox") IO.eprintln (put e) e.lim.admitCap (fun ids => e.seen.modify (ids ++ ·))

/-- The reminder the harness may give, once (`LungSpec.Outcome.reminderDecision`; orchestration in `LungSpec.InterpStep.remindM`). -/
def remind (e : Env) (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : IO (Option Payload) :=
  LungSpec.InterpStep.remindM e.outcomes e.replyEnds e.reminders.get e.reported.get e.reminders.set
    (fun en => do if let some j := e.journal then j.append en) IO.eprintln
    (fun msg => do put e (← excerpt e "harness" msg)) req calls truncated

/-- **The run's money, after one model call** (decision 0032, `LUNG_SPEND=1`; orchestration in `LungSpec.InterpStep.moneyStepM`). -/
def moneyStep (e : Env) (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) : IO Bool :=
  LungSpec.InterpStep.moneyStepM e.lim.spend
    (do let st ← e.stats.get; pure (st.lastUsage, st.lastReported))
    (do pure (Lung.Spend.recentText (Lung.Native.render (← e.store.get) h.turn.agent.req.context)))
    e.money.get Lung.Spend.afterReply Lung.Spend.usageOf e.money.set IO.eprintln report.get (applyEnd e report) e.intent evs

/-- The rest of one model call that was not stopped by its money (`LungSpec.InterpStep.afterCallM`). -/
def afterCall (e : Env) (h' : Host) (req : LlmReq) (evs : List SEvent) : IO (List (SEvent × Option String)) :=
  LungSpec.InterpStep.afterCallM (remind e) h'.turn.agent.parent req evs

/-- The simulated process death after the `n`th recorded event (`crashAfter`: the test hook). -/
def die (n : Nat) : IO Unit := do
  IO.eprintln s!"[crash] simulated process death after recording event {n}, before its effects"
  IO.Process.exit 9

private def drivePorts (e : Env) (report : IO.Ref (Option String)) : LungSpec.InterpStep.DrivePorts IO where
  poll := poll e
  appendJournal := fun en => do if let some j := e.journal then j.append en
  incPersisted := e.persisted.modifyGet fun n => (n + 1, n + 1)
  crashAfter := e.crashAfter
  die := die
  ackInbox := fun id => do if let some ib := e.inbox then ib.ack id
  getStop := e.stop.get
  getReport := report.get
  applyEnd := applyEnd e report
  callModel := callModel e
  moneyStep := fun h' evs => moneyStep e h' report evs
  afterCall := afterCall e
  runBatch := runBatch e
  monoNanosNow := IO.monoNanosNow
  runGate := runGate e
  noteGate := note e
  addGateMs := fun ms => e.stats.modify fun x => { x with gateMs := x.gateMs + ms }
  getStore := e.store.get
  setReported := e.reported.set
  replyEnds := e.replyEnds
  session := e.session
  outcomes := e.outcomes

/-- Run the host loop to quiescence. All ordering is `hostStep` and step orchestration is `LungSpec.InterpStep.driveStepM`. -/
partial def drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn := do
  match ← LungSpec.InterpStep.driveStepM (drivePorts e report) p h with
  | none => pure h.turn
  | some h' => drive p e h' report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. What a journal holds, and when it is
refused, is `LungSpec.rebuild` (with `rebuild_of_write`); this only reads the header's text as the driver's `Limits`. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) :=
  LungSpec.rebuild (LungSpec.InterpPlan.limitsOfHeader Lung.Limits.ofJson) entries

end Lung.Interp
