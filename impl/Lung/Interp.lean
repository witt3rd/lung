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

/-- Perform a run's end as the spec decided it (`LungSpec.System.endReport`, or `LungSpec.SessionRound.endReportR` under the session switch): the
record, if any, goes to the journal and the words become the report; nothing when the run (or, under the switch, this round) already ended. -/
def applyEnd (e : Env) (report : IO.Ref (Option String)) (r : Option (Option LungSpec.Entry × String)) : IO Unit := do
  for (entry, text) in r do
    for en in entry do for j in e.journal do j.append en
    report.set (some text)

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read here and not made. -/
def onlyIf {α : Type} (flag : Bool) (act : IO α) (dflt : α) : IO α := if flag then act else pure dflt

/-- The verifier handler: ask the port whether this finish may stand; a refusal's feedback is stored for the agent to read. What a verdict says, stores and
becomes as an event is `LungSpec.InterpPlan.gatePlan` and `gateDone`; orchestration lives in `LungSpec.InterpStep.runGateM`. -/
def runGate (e : Env) (reply : Payload) : IO SEvent :=
  let strike (cmd : String) : IO (Bool × String) :=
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

/-- The reminder the harness may give, once (`LungSpec.Outcome.reminderDecision` decides from typed facts only: the contract's switch, the reminder
state, and the reply's own facts — its call list is empty or not, whether the provider cut it off, whether it was the final call). The message is the
spec's own (`Outcome.reminderMessage`), stored as a text and delivered **ahead of the reply** (`Outcome.reminderEvents`), exactly as the cut-off note is:
the machine's own step buffers it as a steer before the reply is applied, so the reply ends a turn with a steer waiting and the agent's own rule issues
the next call. The state moves from `none` to `one` and never back, and the journal gets one `reminder` record. -/
def remind (e : Env) (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : IO (Option Payload) := do
  match LungSpec.SessionRound.reminderStep e.outcomes e.replyEnds (← e.reminders.get) req calls truncated (← e.reported.get) with
  | none => pure none
  | some r' =>
    e.reminders.set r'
    if let some j := e.journal then j.append LungSpec.Outcome.reminderRecord
    IO.eprintln LungSpec.Outcome.reminderSay
    -- excerpted like every text bound for the context, so admission can never refuse it (it is small; the fold only ever shortens a long one)
    pure (some (← put e (← excerpt e "harness" LungSpec.Outcome.reminderMessage)))

/-- **The run's money, after one model call** (decision 0032, `LUNG_SPEND=1`; orchestration in `LungSpec.InterpStep.moneyStepM`). -/
def moneyStep (e : Env) (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) : IO Bool :=
  LungSpec.InterpStep.moneyStepM e.lim.spend
    (do let st ← e.stats.get; pure (st.lastUsage, st.lastReported))
    (do pure (Lung.Spend.recentText (Lung.Native.render (← e.store.get) h.turn.agent.req.context)))
    e.money.get Lung.Spend.afterReply Lung.Spend.usageOf e.money.set IO.eprintln report.get (applyEnd e report) e.intent evs

/-- The rest of one model call that was not stopped by its money: a reply that ended its turn with no tool call: the contract's one reminder, delivered ahead of the reply
(`LungSpec.Outcome.reminderEvents`), so the machine's own step buffers it as a steer and the run goes on; the second such end gives none and the run ends (`noFinishStep`).
Answers the events the call becomes (`LungSpec.InterpRun.callProduced`). Whether this runs at all is `LungSpec.InterpStep.goesOn`. -/
def afterCall (e : Env) (h' : Host) (req : LlmReq) (evs : List SEvent) : IO (List (SEvent × Option String)) := do
  let rem ← match LungSpec.InterpRun.reminderAsk evs with
    | some (_, calls, cut) => remind e req calls cut
    | none => pure none
  pure (LungSpec.InterpRun.callProduced h'.turn.agent.parent rem evs)

/-- The simulated process death after the `n`th recorded event (`crashAfter`: the test hook). -/
def die (n : Nat) : IO Unit := do
  IO.eprintln s!"[crash] simulated process death after recording event {n}, before its effects"
  IO.Process.exit 9

/-- Run the host loop to quiescence. All ordering is `hostStep` (proved: the record comes first, the inbox item is acknowledged right
after it, a steer goes ahead of what is queued); this function performs the actions it returns, in order, and nothing else. -/
partial def drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn := do
  -- an agent not yet commissioned has nothing to be steered about: its first event is the commission (`HostDrive.polls`)
  let fresh ← onlyIf (LungSpec.HostDrive.polls h) (poll e) []
  match hostStep p h fresh with
  | none => pure h.turn
  | some (h', acts) =>
    let mut produced : List (SEvent × Option String) := []
    for a in acts do
      match a with
      | .record ev src =>
        if let some j := e.journal then j.append (LungSpec.HostDrive.recordEntry ev src)
        let n ← e.persisted.modifyGet fun n => (n + 1, n + 1)
        onlyIf (LungSpec.HostDrive.crashesAt e.crashAfter n) (die n) ()
      | .ack id => if let some ib := e.inbox then ib.ack id
      | .callLlm req =>
        -- a run ended at its first write to a read-only path makes no further model call: its end is the typed `blocked(readOnlyPath)`, recorded in the journal
        match ← e.stop.get with
        | some o => applyEnd e report (LungSpec.System.endOutcome o (← report.get))
        | none =>
          let evs ← callModel e req
          -- THE RUN'S MONEY (decision 0032, `LUNG_SPEND=1`): after the reply the account records what the call cost (the
          -- provider's own number, or the route's prices, or an error) and `Spend.plan` is consulted; at a checkpoint the two
          -- questions go to the decision model and `Spend.resolve` decides. A stop is the run's typed end, recorded like any
          -- other. Off (`spend = none`) this is one `pure` and nothing changes.
          let stopped ← moneyStep e h' report evs
          produced := produced ++ (← onlyIf (LungSpec.InterpStep.goesOn stopped) (afterCall e h' req evs) [])
      | .runTools b => produced := produced ++ (← runBatch e b).map (·, none)
      | .gate reply =>
        let t0 ← IO.monoNanosNow
        produced := produced ++ [(← runGate e reply, none)]
        let ms := LungSpec.CallNumbers.ms t0 (← IO.monoNanosNow)
        note e (LungSpec.CallNumbers.gateRec ms)
        e.stats.modify fun x => { x with gateMs := x.gateMs + ms }
      | .report p =>
        -- the end: under the contract the one typed outcome (the `finish` the reply carries, else a block that says why), else the reply's own words, as always
        -- (`LungSpec.System.endReport`); under the session switch this process's ROUND ends, and the run's end stays the harness's (`LungSpec.SessionRound.endReportR`)
        applyEnd e report (LungSpec.SessionRound.endReportV e.replyEnds e.session e.outcomes (← e.store.get) h'.turn.agent.req.final p (← report.get))
    -- the run has ended if it has reported (`HostDrive.firstReport`): a run that ended reminds nobody, and the flag is the spec's typed fact
    e.reported.set (LungSpec.InterpStep.reportedOf (← report.get))
    drive p e (h'.enqueue produced) report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. What a journal holds, and when it is
refused, is `LungSpec.rebuild` (with `rebuild_of_write`); this only reads the header's text as the driver's `Limits`. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) :=
  LungSpec.rebuild (LungSpec.InterpPlan.limitsOfHeader Lung.Limits.ofJson) entries

end Lung.Interp
