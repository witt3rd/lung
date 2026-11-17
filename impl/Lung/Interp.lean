import Lung.Env
import Lung.ModelCall
import LungSpec.SessionRound
import LungSpec.InterpRun
import LungSpec.InterpStep
/-! # The interpreter (decision 0007)

Run the proved machine and answer its actions. All ordering is `hostStep` (proved); this module performs the list in order: the verifier
and tool handlers' connections, the inbox poll, the loop, and the rebuild of a state from a journal. -/
open LungSpec LungSpec.System Lean

namespace Lung.Interp

/-- The verifier handler: ask the port whether this finish may stand; a refusal's feedback is stored for the agent to read. What a verdict says, stores and
becomes as an event is `LungSpec.InterpPlan.gatePlan` and `gateDone`; this asks the questions and performs the plan. -/
def runGate (e : Env) (reply : Payload) : IO SEvent := do
  let some g := e.gate | return LungSpec.InterpPlan.gateDone none none
  let text := LungSpec.InterpPlan.replyText (← e.store.get) reply
  let strike (cmd : String) : IO (Bool × String) := do
    let some sb := e.sandbox | pure LungSpec.InterpPlan.noJail
    let r ← sb.strike (LungSpec.InterpPlan.gateCommand cmd)
    pure (r.ok, r.render)
  let changed : IO Bool := do
    let o ← IO.Process.output { cmd := "git", args := #["-C", g.workdir, "status", "--porcelain"] }
    pure (LungSpec.InterpPlan.changedOf o.stdout)
  let verdict ← Lung.Verifier.check g text strike changed pure
  let plan := LungSpec.InterpPlan.gatePlan verdict
  IO.eprintln plan.say
  let stored ← plan.store.mapM fun msg => do put e (← excerpt e "verify" msg)
  pure (LungSpec.InterpPlan.gateDone verdict stored)

/-- One tool call, run by its port and answered with the (excerpted) result, paired by the machine's call id (`LungSpec.InterpPlan.callDone`). -/
def runCall (e : Env) (c : ToolCall) : IO (SEvent × String × Nat) := do
  let call := (← e.calls.get)[c.id]!
  let port := e.tools[LungSpec.InterpPlan.toolSlot c.tool]!
  let t0 ← IO.monoNanosNow
  let (ran, text) ← port.run call.args
  let ms := LungSpec.CallNumbers.ms t0 (← IO.monoNanosNow)
  let msg ← excerpt e port.name text
  IO.eprintln (LungSpec.InterpPlan.callLine port.name c.id msg.length)
  pure (LungSpec.InterpPlan.callDone c ran (← put e (Lung.Native.encodeToolResult call.id msg)), port.name, ms)

/-- A batch. Python's guest is one process with shared variables, so this handler runs its calls one after another; a handler
for a parallel-safe tool would run them concurrently, and the machine accepts the answers in any order. -/
def runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) := do
  let mut out : List SEvent := []
  let mut per : List (String × Nat) := []
  let t0 ← IO.monoNanosNow
  for c in batch do
    let (ev, name, ms) ← runCall e c
    out := out ++ [ev]
    per := per ++ [(name, ms)]
  let wall := LungSpec.CallNumbers.ms t0 (← IO.monoNanosNow)
  -- the calls ran one after another: `conc` is false; the next model call's record carries them
  e.stats.modify fun x => { x with tools := x.tools.merge (.batch wall per) }
  pure out

/-- The inbox, polled at every boundary: what `intake` (the proved decision) accepts becomes input events, before whatever is already
queued, so a steer is buffered ahead of the reply being applied. Items already recorded in the journal are only acknowledged. Which items those are, what
each is told and what it becomes is `LungSpec.InterpPlan` (`ackIds`, `pollEvent`) and `LungSpec.Provenance` (`admitsE`, `admitIdsE`: each file read by its stamp, a bare file exactly as before: `admitsE_legacy`); this reads the inbox and performs it. -/
def poll (e : Env) : IO (List (SEvent × Option String)) := do
  let some ib := e.inbox | return []
  -- messages from outside (members that finished) arrive in the inbox like any other: one door in
  for m in ← e.pump do
    let _ ← ib.send (pumpId (← IO.monoNanosNow) (hash m)) (LungSpec.Provenance.memberText m)
  let items := (← ib.list).toList.map fun it => (it.id, it.text)
  let seen ← e.seen.get
  for id in LungSpec.InterpPlan.ackIds seen (items.map (·.1)) do ib.ack id        -- recorded before a crash took the acknowledgement
  let mut out : List (SEvent × Option String) := []
  for a in LungSpec.Provenance.admitsE seen items do
    let text ← excerpt e "inbox" a.note
    IO.eprintln a.log
    out := out ++ (LungSpec.InterpPlan.pollEvent e.lim.admitCap a.toAdmit (← put e text)).toList
  e.seen.modify (LungSpec.Provenance.admitIdsE seen items ++ ·)
  pure out

/-- Perform a run's end as the spec decided it (`LungSpec.System.endReport`, or `LungSpec.SessionRound.endReportR` under the session switch): the
record, if any, goes to the journal and the words become the report; nothing when the run (or, under the switch, this round) already ended. -/
def applyEnd (e : Env) (report : IO.Ref (Option String)) (r : Option (Option LungSpec.Entry × String)) : IO Unit := do
  for (entry, text) in r do
    for en in entry do for j in e.journal do j.append en
    report.set (some text)

/-- What `git status --porcelain` printed in the jail's work tree (`none`: no jail, not a repository, or the command failed). -/
def readTree (e : Env) : IO (Option String) := do
  let some sb := e.sandbox | return none
  let o ← IO.Process.output { cmd := "git", args := #["-C", sb.cfg.workdir.toString, "status", "--porcelain"] }
  return LungSpec.InterpRun.treeOf o.exitCode o.stdout

/-- Perform `act` when the flag says so, else answer `dflt`: the flag is the spec's decision, read here and not made. -/
def onlyIf {α : Type} (flag : Bool) (act : IO α) (dflt : α) : IO α := if flag then act else pure dflt

/-- The edit-milestone notice for the next call (`LungSpec.EditSteer.note` decides; this reads the tree only when the experiment is on, records the audit line and counts). -/
def editNote (e : Env) (left : Nat) : IO (Option String) := do
  let tree ← onlyIf e.editSteer (readTree e) none
  match LungSpec.EditSteer.note e.editSteer tree e.lim.budget left (← e.stats.get).steered with
  | none => pure none
  | some (n, text) =>
    e.stats.modify fun x => { x with steered := n }
    if let some j := e.journal then j.append (.record "notice" text)
    IO.eprintln s!"[core] edit notice {n} shown on this call only"
    pure (some text)

/-- The reminder the harness may give, once (`LungSpec.Outcome.reminderDecision` decides from typed facts only: the contract's switch, the reminder
state, and the reply's own facts — its call list is empty or not, whether the provider cut it off, whether it was the final call). The message is the
spec's own (`Outcome.reminderMessage`), stored as a text and delivered **ahead of the reply** (`Outcome.reminderEvents`), exactly as the cut-off note is:
the machine's own step buffers it as a steer before the reply is applied, so the reply ends a turn with a steer waiting and the agent's own rule issues
the next call. The state moves from `none` to `one` and never back, and the journal gets one `reminder` record. -/
def remind (e : Env) (req : LlmReq) (calls : List ToolCall) (truncated : Bool) : IO (Option Payload) := do
  let r ← e.reminders.get
  let facts : LungSpec.Outcome.EndFacts :=
    { own := !LungSpec.Reply.toolsOffK e.outcomes req, noCall := LungSpec.Outcome.noCall calls, truncated, final := req.final, ended := ← e.reported.get }
  match LungSpec.Outcome.reminderDecision e.outcomes r facts with
  | none => pure none
  | some r' =>
    e.reminders.set r'
    if let some j := e.journal then j.append LungSpec.Outcome.reminderRecord
    IO.eprintln LungSpec.Outcome.reminderSay
    -- excerpted like every text bound for the context, so admission can never refuse it (it is small; the fold only ever shortens a long one)
    pure (some (← put e (← excerpt e "harness" LungSpec.Outcome.reminderMessage)))

/-- **The run's money, after one model call** (decision 0032, `LUNG_SPEND=1`): the reply's reported cost and its usage are
recorded in the run's account, `LungSpec.Spend.plan` is consulted, and at a checkpoint the two questions go to the decision
model (`Lung.Spend.afterReply`). `true` when the run stopped — the stop is then the run's typed end, appended to the journal
and reported (`LungSpec.System.endOutcome`), exactly as the read-only-path stop is — and `false` when it goes on. With the
feature off (`e.lim.spend = none`) it does nothing and answers `false`: the run is the run it always was. -/
def moneyStep (e : Env) (h : Host) (report : IO.Ref (Option String)) (evs : List SEvent) : IO Bool := do
  match e.lim.spend with
  | none => return false
  | some _ =>
    -- the reply's own numbers: what the provider said the call used, and the cost it reported (`Stats`, set by `callModel`)
    let st ← e.stats.get
    -- a call that got NO REPLY (a typed provider failure) spends nothing new (`LungSpec.System`: a failure completes the call without a charge), so there is nothing to price: no cost is recorded and nothing is stopped.
    -- Pricing it as a reply with no usage made one provider timeout end a whole task `unpriced`.
    let some (usage, reported) := LungSpec.InterpRun.priced evs st.lastUsage st.lastReported | return false
    let msgs := Lung.Native.render (← e.store.get) h.turn.agent.req.context
    let (ctx, step) ← Lung.Spend.afterReply e.lim.spend (← e.money.get) e.intent (Lung.Spend.recentText msgs)
      (Lung.Spend.usageOf usage) reported
    e.money.set ctx
    let some r := LungSpec.InterpRun.stopOf step | return false
    IO.eprintln (Lung.Spend.stopSay r)
    applyEnd e report (LungSpec.System.endOutcome (Lung.Spend.stopOutcome r) (← report.get))
    return true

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
          let evs ← callModel e req (← editNote e h'.turn.agent.budget)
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
        applyEnd e report (LungSpec.SessionRound.endReportR e.session e.outcomes (← e.store.get) h'.turn.agent.req.final p (← report.get))
    -- the run has ended if it has reported (`HostDrive.firstReport`): a run that ended reminds nobody, and the flag is the spec's typed fact
    e.reported.set (LungSpec.InterpStep.reportedOf (← report.get))
    drive p e (h'.enqueue produced) report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. What a journal holds, and when it is
refused, is `LungSpec.rebuild` (with `rebuild_of_write`); this only reads the header's text as the driver's `Limits`. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) :=
  LungSpec.rebuild (LungSpec.InterpPlan.limitsOfHeader Lung.Limits.ofJson) entries

end Lung.Interp
