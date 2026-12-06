import Lung.Vars
import LungSpec.MeshPlan
import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Roles
import Lung.CopilotNet
import Lung.Instances
import Lung.Judge
import Lung.Route
import Lung.Memory
import LungSpec.System
import LungSpec.Actor
import LungSpec.Turn
import LungSpec.Host
import LungSpec.Codec
import LungSpec.Policy
import LungSpec.Outcome
import LungSpec.CacheMark
import LungSpec.Cli
import LungSpec.CliPlan
import LungSpec.RoleSetup
import LungSpec.Instances
import LungSpec.HostDrive
import LungSpec.MemoryPlan
import LungSpec.MemoryTools
import LungSpec.MemoryWiring
import LungSpec.MemoryRetain
import LungSpec.RecoverPlan
import LungSpec.SessionRound
import LungSpec.CoreMainRead
import LungSpec.CallTotals
import LungSpec.ChatTrace
/-! `lung-agent`: the interpreter over the proved machine, as an executable (decision 0007). One agent core; a role is a profile: a
list of tool ports, a system text and a gate, chosen by `LUNG_ROLE` (`chief`, `steward`, or a solo coder). The machine is the same
for all of them. Journal, recovery, steering, the finish gate: all in the machine. This file is the command line: the subcommands and the run. -/
open LungSpec LungSpec.System Lean

/-- What a command printed and the exit code it ends with (the spec's words: `LungSpec.CliPlan`). -/
def emit (o : LungSpec.CliPlan.Output) : IO UInt32 := do
  o.err.forM IO.eprintln
  o.out.forM IO.println
  pure o.exit.toUInt32

/-- The provider key of this process: `LUNG_API_KEY`, else `OPENROUTER_API_KEY`. EVERY path that calls the provider takes it from here: a resumed run (`--continue`) passed a hard-coded EMPTY key, so its
first call was a 401 on the real provider (the one repair round the orchestrated pool ever ran died with `No cookie auth credentials found`; an offline test with a provider that ignores credentials
could not see it: `scripts/mock_llm.py` now can require one). -/
def apiKey : IO String := do
  let k := LungSpec.CoreMainRead.keyOf (← IO.getEnv "LUNG_API_KEY") (← IO.getEnv "OPENROUTER_API_KEY")
  let fileText ← match ← IO.getEnv "LUNG_CREDENTIAL_FILE" with
    | some p => try pure (some (← IO.FS.readFile p)) catch _ => pure none
    | none => pure none
  pure (LungSpec.CoreMainRead.keyOrFile k fileText)

/-- The memory switch and profile of this process (`LungSpec.MemoryWiring.ofEnv`): off is `none`; a switch that is on with a profile that cannot be read is the spec's one refusal line. -/
def memoryWiring : IO (Except String (Option LungSpec.MemoryWiring.Wiring)) := do
  pure (LungSpec.MemoryWiring.ofEnv (← IO.getEnv LungSpec.MemoryWiring.var) (← IO.getEnv LungSpec.MemoryWiring.profileVar))

/-- Append a record of the agent's own to the journal, when there is one (a failed recall's typed reason, `MemoryWiring.failureRec`; a retain's records, `MemoryRetain`). -/
def journalNote (j : Option Lung.Jnl.Journal) (e : Lung.Jnl.Entry) : IO Unit := do
  for jr in j do jr.append e

/-- **The recall of a commission or a round** (`LungSpec.MemoryWiring.recallBlock`, slice 7; `LUNG_MEMORY=1`): the spec's program over three effects this supplies: the connection (`Lung.Memory.connect`: the bearer read from the variable the profile names, the one POST), the store
(`Lung.Interp.put`: the block the plan renders, journaled before anything else) and the line said on standard error. The answer is the one event that delivers the block, to be put ahead of the delivery of the message itself (`startQueueOf`, `contQueueOf`); with the switch off, or no bank attached, nothing
is due: nothing is asked, stored or journaled, and the answer is no event (`recallBlock_off`, `startQueueOf_none`). A provider that cannot answer is `unavailable`, one fixed line, never an exception: the turn goes on. Never called by a replay or `--recover`. -/
def recallFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring) (m : LungSpec.MemoryPlan.Moment) (msg : String) (key : Nat) : IO (Option (SEvent × Option String)) :=
  LungSpec.MemoryWiring.recallBlock (Lung.Memory.connect Lung.Memory.http) (Lung.Interp.put env) IO.eprintln (journalNote env.journal) env.lim.admitCap w m msg key

/-- Run a memory effect that must never fail the run: any exception is one line on standard error and the run's report, outcome and exit code are as they were. -/
def unfailing (act : IO Unit) : IO Unit := do
  try act catch e => IO.eprintln s!"[memory] retain failed: {e} (the run is unaffected)"

/-- **The retain of a finished run, given the journal as it is** (`LungSpec.MemoryRetain.retainEnd`, slice 8; `LUNG_MEMORY=1` with a write bank in the profile): the spec's program over the effects the caller supplies (the store of a note's text, the journal's records, the simulated
death after an intent) and the two this adds: the connection with the one POST per note (`Lung.Memory.connect`, the bearer read from the variable the profile names) and the line said on standard error. The run's id is `LUNG_RUN_ID` or a fresh one (`runIdOf`, `freshId`). -/
def retainWith (w : Option LungSpec.MemoryWiring.Wiring) (ctx : Option (String × String)) (es : List Lung.Jnl.Entry)
    (store : String → IO Payload) (append : Lung.Jnl.Entry → IO Unit) (hook : IO Unit) : IO Unit := do
  let id := LungSpec.MemoryRetain.runIdOf (← IO.getEnv LungSpec.MemoryRetain.runIdVar) (LungSpec.MemoryRetain.freshId ((← IO.getRandomBytes 8).toList.map (·.toNat)))
  LungSpec.MemoryRetain.retainEnd (Lung.Memory.connect Lung.Memory.http) store append hook IO.eprintln w id ctx es

/-- **The retain at the end of a run**: the journal is read as it is NOW (read-only, as `chat-events` does a live one) for the outcome and any intent, the texts are stored and the records appended through the run's own environment, and the test hook's simulated death fires after an intent
(the same `--test-crash-after` count as an event). With the switch off, or no write bank, nothing is read, stored, journaled or sent (`owesRetain_off`, `retainDue_off`): the guard is the spec's value. **A failure never blocks or fails the run**: it runs after the run's end, under `unfailing`. -/
def retainFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring) (jpath : String) (ctx : Option (String × String)) (requireSig : Bool := true) : IO Unit :=
  Lung.Interp.onlyIf (LungSpec.MemoryRetain.owesRetain w) (unfailing do
    let (_, es) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog jpath) (some jpath) (writer := false) (requireSig := requireSig)
    retainWith w ctx es.toList (Lung.Interp.put env) (journalNote env.journal) do
      let n ← env.persisted.modifyGet fun n => (n + 1, n + 1)
      Lung.Interp.onlyIf (LungSpec.HostDrive.crashesAt env.crashAfter n) (Lung.Interp.die n) ()) ()

/-- **The resend of a recovery of a finished run**: the intents of its journal that have no terminal record, posted again (the key makes a repeat harmless) and settled; nothing is made fresh (`planOf_resend_only`), nothing is stored. The journal is opened as its writer only when the spec says there is something to resend (`resendOwed`). -/
def resendEnded (path : String) (w : Option LungSpec.MemoryWiring.Wiring) (es : List Lung.Jnl.Entry) (requireSig : Bool := true) : IO Unit :=
  Lung.Interp.onlyIf (LungSpec.MemoryRetain.resendOwed w es) (unfailing do
    let (jr, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (requireSig := requireSig)
    retainWith w none es (fun _ => throw (IO.userError "no store: a recovery makes no fresh note")) jr.append (pure ())
    jr.release) ()


/-- `verify-journal`: check a journal's hash chain and its signature (fails closed); never run on a live run's journal. -/
def verifyJournal (path : String) : IO UInt32 := do
  let (entries, verdict) ← Lung.Jnl.inspect path
  emit (LungSpec.CliPlan.verifySay path entries.size verdict)

/-- A read-only command over a journal: open it without a writer's place, give its records to the spec's reading of them (`f`), and print what the spec worded. -/
def readJournal (path : String) (f : List Entry → LungSpec.CliPlan.Output) (requireSig : Bool := true) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) (some path) (writer := false) (requireSig := requireSig)
  emit (f entries.toList)

/-- `usage JOURNAL`: what each model call took (tokens, cache, model latency) and what the harness spent around it, read from the journal's per-call records
(`LungSpec.CallNumbers`: the reading, the totals and the table are the spec's). Read-only; never run on a live run's journal. -/
def usageJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  readJournal path (fun es => { out := LungSpec.CallNumbers.render (LungSpec.CallNumbers.rows (LungSpec.CallNumbers.recsOf es)) }) requireSig

/-- `outcome JOURNAL`: the typed outcome the run ended with, as ONE JSON line, read from the journal's own record by the spec's reader (`LungSpec.Outcome.outcomeOf`, the function `--recover` decides from);
a journal with no outcome record prints `{"outcome":"none"}` (a crash or a wall kill: a defined state, not a guess). Read-only; never run on a live run's journal. -/
def outcomeJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  readJournal path (fun es => LungSpec.CliPlan.outcomeSay (LungSpec.Outcome.outcomeOf es)) requireSig

/-- `round-end JOURNAL`: the typed payload of the journal's LAST round end, as ONE JSON line — the outcome the round ended with
under the session switch (`LungSpec.SessionRound.endReportR` writes it), read here by the spec's reader for it
(`LungSpec.SessionRound.roundOutcomeOf`, one fold, `Outcome.decode`) and worded by `LungSpec.CliPlan.roundSay`; a journal with no
round end prints `{"outcome":"none"}`. Read-only, never on a live run's journal: a harness reads an item's LAST ROUND from it
(`pool/claim`'s `sessions` key, decision 0030). The reading is `LungSpec.SessionRound.roundOutcomeOf`'s (`LungSpec.CoreMainRead.roundEndOut`); `scripts/test_session.sh` runs the real binary. -/
def roundEndJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  -- the last round end that decodes, worded by the spec (`roundEndOut`: `SessionRound.roundOutcomeOf` and `CliPlan.roundSay`)
  readJournal path LungSpec.CoreMainRead.roundEndOut requireSig

/-- `close JOURNAL OUTCOME-JSON`: the HARNESS appends the run's end (`LungSpec.Outcome.record`) to a journal at a round end
(`LungSpec.SessionRound.closeVerdict` decides; this opens the journal as its writer and appends the record it names). A run that already
ended, a journal not at a round end and an outcome JSON that does not decode are refused, and nothing is written. -/
def closeJournal (path json : String) (requireSig : Bool := true) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) (some path) (writer := false) (requireSig := requireSig)
  let log := entries.toList
  -- the record to append is the spec's decision (`closeRecord`: `some` exactly when it decided `closed`), and so are the words and the exit code
  if let some en := LungSpec.SessionRound.closeRecord log (some json) then
    let (jr, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (requireSig := requireSig)
    jr.append en
    jr.release
  emit (LungSpec.SessionRound.closeOut path log (some json))

/-- The whole text of a file a command takes as its argument (`--message-file`, `--outcome-file`): `none` when it cannot be read, and
the caller refuses. Nothing is cut: the text is the file's every byte, which is what a failure's complete output is. -/
def readWhole (file : String) : IO (Option String) := do
  try
    let t ← IO.FS.readFile file
    return some t
  catch _ => return none

/-- `close JOURNAL --outcome-file PATH`: `closeJournal` with the JSON read WHOLE from a file (`LungSpec.Cli.closeOf`), so a failure's
text that a command line cannot hold is given exactly. An unreadable file is refused with one line and exit 2, and nothing is written. -/
def closeFile (path file : String) (requireSig : Bool := true) : IO UInt32 := do
  match ← readWhole file with
  | some json => closeJournal path json requireSig
  | none =>
    return ← emit (LungSpec.CoreMainRead.closeUnreadable file)



/-- `review JOURNAL`: the reviewer run's typed result as ONE JSON line, read from the journal's own records by the spec's reader (`LungSpec.ReviewTool.verdictOfJournal`
and the review it decoded, `LungSpec.ReviewTool.verdictLine`): `{"verdict":"clean|notes|blocked|unreviewed","findings":[...]}`. A run that never made a valid report is
`unreviewed` — never an approval. Read-only; never run on a live run's journal. -/
def reviewJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  readJournal path LungSpec.CliPlan.reviewSay requireSig

/-- `chat-events JOURNAL [--after N]`: the typed events of a session (`LungSpec.ChatTrace.events`, the page's event stream) as JSON lines, one compact object per line
(`ChatEvent.toJson`, keys in the contract's order), those after the `N`th (`LungSpec.ChatTrace.after`; the flag absent means the WHOLE list, `after 0`), exit 0.
A journal that cannot be read, or whose hash chain is broken (`Journal.open` verifies the whole chain and throws), prints NOTHING on standard output, its error on standard error and
exits 1 (fail closed: the lines are printed only after the whole journal has been read and decoded).
UNLIKE the other readers this one MAY run on a LIVE run's journal: it opens read-only (`writer := false`, no lock, nothing written) and the library's reader keeps only COMPLETE
records (a trailing partial line, a write in flight, is dropped, never an error). That is sound because the journal is append-only (`LungSpec.ChatTrace.events_append`, `events_prefix`):
the events of the records read are a PREFIX of the events of any later reading, and `resume` says a reader that has seen `n` events and reads again with `--after n` gets exactly the new ones.
The events are priced with the operator's route prices (`LUNG_PRICE_IN`, `LUNG_PRICE_CACHED`, `LUNG_PRICE_OUT`, as `SpendRun` reads them; accounted, not limited: the chat runs without the fuse): `spentPico` is the call's cost in exact picodollars, `null` with no prices.
The harness's reminder is a `notice`, not a `user` event. The contract is the spec's (`ChatTrace`); its gaps (thinking text, tool-result pointers, refused calls' results) are listed there and arrive here as `null`/absent. -/
def chatEventsJournal (path : String) (after : Nat) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.chatEventsM
    (fun p => System.FilePath.pathExists p)
    (fun msg => throw (IO.userError msg))
    (fun k => (IO.getEnv k : IO (Option String)))
    (fun d => do
      let entries ← try System.FilePath.readDir d catch _ => pure #[]
      pure (entries.toList.map fun e => (e.fileName, e.path.toString)))
    readWhole
    (fun f => readJournal path f requireSig)
    path after

/-- `watch`: a read-only view of a journal (no lock, never written), by instance id or path. -/
def watch (arg : String) (from_ : Nat) (requireSig : Bool := true) : IO UInt32 := do
  let path := LungSpec.Instances.journalOf (← Lung.Instances.list (← Lung.Instances.home)).toList arg
  readJournal path (LungSpec.CliPlan.watchSay from_) requireSig

private def hooks :
    LungSpec.CoreMainRead.CoreMainHooks IO
      LungSpec.MemoryWiring.Wiring Lung.Jnl.Journal Lung.Vars Setup Lung.Interp.Env (IO.Ref (Option String)) where
  println := IO.println
  eprintln := IO.eprintln
  getEnv := fun k => (IO.getEnv k : IO (Option String))
  readWhole := readWhole
  memoryWiring := memoryWiring
  apiKey := apiKey
  moneyRefusal := Lung.moneyRefusal (fun k => (IO.getEnv k : IO (Option String)))
  openReadOnly := fun path req => do pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) (some path) (writer := false) (requireSig := req)).2
  openFenced := fun path req => do Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (requireSig := req)
  openFreshFenced := fun path req => do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (fresh := true) (requireSig := req)).1
  appendJournal := fun jr e => jr.append e
  jrCount := fun jr => jr.count
  startBeat := Lung.Instances.startBeat
  rebuild := Lung.Interp.rebuild
  loadVars := Lung.Vars.load
  getVar := fun v k => v.get k
  resolveThisRoute := fun varsOpt cacheArg => do
    let k ← Lung.Models.thisKind
    match varsOpt with
    | some v => Lung.Models.resolve k v.get cacheArg
    | none => Lung.Models.resolve k (cache := cacheArg)
  resolveKindRoute := fun k => Lung.Models.resolve k
  resolveLimits := fun base key route varsOpt =>
    match varsOpt with
    | some v => Lung.resolveLimits base key route.model route.copilot v.get route.cache
    | none => Lung.resolveLimits base key route.model route.copilot (cache := route.cache)
  setupFor := @setupFor
  cleanNamespace := fun setup => do
    if let some sb := setup.sandbox then
      try IO.FS.removeFile (LungSpec.RoleSetup.staleNamespace sb.cfg.store.toString) catch _ => pure ()
  setupSysText := fun s => s.sysText
  buildEnv := fun lim route base key setup texts jr jpath seen crashAfter intent vars mem priorNotes sessionFlag chatFlag =>
    buildEnv lim route base key setup texts jr jpath seen crashAfter intent vars.get mem priorNotes sessionFlag chatFlag
  envSession := fun env => env.session
  setReminders := fun env r => env.reminders.set r
  putEnv := Lung.Interp.put
  newReportRef := IO.mkRef none
  getReport := ST.Ref.get
  drive := Lung.Interp.drive
  printMetrics := printMetrics
  recallCommission := fun env w msg key => recallFront env w .commission msg key
  recallRound := fun env w msg key => recallFront env w .round msg key
  startQueueOf := LungSpec.MemoryWiring.startQueueOf
  contQueueOf := LungSpec.MemoryWiring.contQueueOf
  noteCount := LungSpec.MemoryTools.noteCount
  retainFront := @retainFront
  resendEnded := @resendEnded
  registerInstance := fun instOpt jpath inboxOpt => do
    let _ ← Lung.Instances.register (← Lung.Instances.home) (LungSpec.Mesh.indexName instOpt (← Lung.Models.thisKind).name) jpath (LungSpec.Instances.inboxOf inboxOpt jpath)
  runVerify := verifyJournal
  runUsage := @usageJournal
  runOutcome := @outcomeJournal
  runRoundEnd := @roundEndJournal
  runChatEvents := @chatEventsJournal
  runReview := @reviewJournal
  runClose := @closeJournal
  runJudge := Lung.Judge.run
  runRoute := Lung.Route.run
  runLs := do Lung.Instances.lsRows (← Lung.Instances.home)
  runRetire := fun id => do Lung.Instances.retire (← Lung.Instances.home) id
  runStop := fun id why => do Lung.Instances.stop (← Lung.Instances.home) id why
  runStopAll := fun d => do
    let below := LungSpec.CoreMainRead.stopAllBelow d (← Lung.Instances.home).toString
    Lung.Instances.stopAll (← Lung.Instances.home) below
  runWatch := @watch
  runLogin := Lung.CopilotNet.login
  runImportPi := Lung.Copilot.importFromPi
  runAuthStatus := fun prof => do pure ((← Lung.Copilot.load prof).map toString)

/-- `lung-agent --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. What is settled, and every line said, is the spec's
(`LungSpec.RecoverPlan.plan`); this reads the journal and performs the plan. -/
def recover (path : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  LungSpec.CoreMainRead.recoverH hooks path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- The run (the default command): one prompt, to the machine, to its report. -/
def runPrompt (prompt : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (crashAfter : Option Nat := none) (reviewerFlag : Bool := false) (cacheArg : Option String := none) : IO UInt32 :=
  LungSpec.CoreMainRead.runPromptH hooks prompt requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg

/-- `--continue JOURNAL --message TEXT`: wake the session by replaying its journal (`LungSpec.Session.wake`), put the replayed turn back to `idle` (`LungSpec.SessionRound.resume`), append the message as
ONE follow-up event from the commissioner with its intake id in the same journal record (`LungSpec.SessionRound.continueQueue`), and run the machine on to the next round end or run end. -/
def continueSession (path message : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  LungSpec.CoreMainRead.continueSessionH hooks path message requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- `--continue JOURNAL --message-file PATH`: `continueSession` with the message read WHOLE from a file (`LungSpec.Cli.contFile`). -/
def continueFile (path file : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 := do
  match ← readWhole file with
  | some msg => continueSession path msg requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag
  | none => return ← emit (LungSpec.CoreMainRead.contUnreadable file)

/-- `lung-agent ARGS`: the grammar is the spec's (`LungSpec.Cli.parse`) and so is the plan of the command (`LungSpec.CliPlan.plan`);
this delegates to `LungSpec.CoreMainRead.runH` over `hooks`. -/
def run (args : List String) : IO UInt32 :=
  LungSpec.CoreMainRead.runH hooks args

/-- Whatever road `run` leaves by, the heartbeat sidecar is told to end (a clean end has already written its final `ended` beat; a failure has not, and is dead). -/
def main (args : List String) : IO UInt32 := do
  try run args finally Lung.Instances.leaving.set true
