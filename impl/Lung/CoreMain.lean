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
def emit (o : LungSpec.CliPlan.Output) : IO UInt32 :=
  LungSpec.CoreMainRead.emitM IO.println IO.eprintln o

/-- The whole text of a file a command takes as its argument (`--message-file`, `--outcome-file`): `none` when it cannot be read, and
the caller refuses. Nothing is cut: the text is the file's every byte, which is what a failure's complete output is. -/
def readWhole (file : String) : IO (Option String) := do
  try
    let t ← IO.FS.readFile file
    return some t
  catch _ => return none

/-- The provider key of this process: `LUNG_API_KEY`, else `OPENROUTER_API_KEY`, else `LUNG_CREDENTIAL_FILE`. -/
def apiKey : IO String :=
  LungSpec.CoreMainRead.apiKeyM (fun k => (IO.getEnv k : IO (Option String))) readWhole

/-- The memory switch and profile of this process (`LungSpec.MemoryWiring.ofEnv`). -/
def memoryWiring : IO (Except String (Option LungSpec.MemoryWiring.Wiring)) :=
  LungSpec.CoreMainRead.memoryWiringM (fun k => (IO.getEnv k : IO (Option String)))
    LungSpec.MemoryWiring.var LungSpec.MemoryWiring.profileVar LungSpec.MemoryWiring.ofEnv

/-- Append a record of the agent's own to the journal, when there is one. -/
def journalNote (j : Option Lung.Jnl.Journal) (e : Lung.Jnl.Entry) : IO Unit :=
  LungSpec.CoreMainRead.journalNoteM Lung.Jnl.Journal.append j e

/-- **The recall of a commission or a round** (`LungSpec.MemoryWiring.recallBlock`, slice 7; `LUNG_MEMORY=1`). -/
def recallFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring) (m : LungSpec.MemoryPlan.Moment) (msg : String) (key : Nat) : IO (Option (SEvent × Option String)) :=
  LungSpec.MemoryWiring.recallBlock (Lung.Memory.connect Lung.Memory.http) (Lung.Interp.put env) IO.eprintln (journalNote env.journal) env.lim.admitCap w m msg key

/-- Run a memory effect that must never fail the run: any exception is one line on standard error. -/
def unfailing (act : IO Unit) : IO Unit :=
  LungSpec.CoreMainRead.unfailingM (ε := IO.Error) IO.eprintln act

/-- **The retain of a finished run, given the journal as it is** (`LungSpec.MemoryRetain.retainEnd`, slice 8; `LUNG_MEMORY=1`). -/
def retainWith (w : Option LungSpec.MemoryWiring.Wiring) (ctx : Option (String × String)) (es : List Lung.Jnl.Entry)
    (store : String → IO Payload) (append : Lung.Jnl.Entry → IO Unit) (hook : IO Unit) : IO Unit :=
  LungSpec.CoreMainRead.retainWithM
    (fun k => (IO.getEnv k : IO (Option String)))
    (fun n => do pure ((← IO.getRandomBytes n.toUSize).toList.map (·.toNat)))
    LungSpec.MemoryRetain.runIdVar LungSpec.MemoryRetain.runIdOf LungSpec.MemoryRetain.freshId
    (fun w' id ctx' es' => LungSpec.MemoryRetain.retainEnd (Lung.Memory.connect Lung.Memory.http) store append hook IO.eprintln w' id ctx' es')
    w ctx es

/-- **The retain at the end of a run**: guarded by `owesRetain`, under `unfailing`. -/
def retainFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring) (jpath : String) (ctx : Option (String × String)) (requireSig : Bool := true) : IO Unit :=
  LungSpec.CoreMainRead.retainFrontM Lung.Interp.onlyIf unfailing (LungSpec.MemoryRetain.owesRetain w)
    (do pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog jpath) (some jpath) (writer := false) (requireSig := requireSig)).2)
    (fun es hook => retainWith w ctx es (Lung.Interp.put env) (journalNote env.journal) hook)
    (env.persisted.modifyGet fun n => (n + 1, n + 1))
    env.crashAfter Lung.Interp.die

/-- **The resend of a recovery of a finished run**: guarded by `resendOwed`, under `unfailing`. -/
def resendEnded (path : String) (w : Option LungSpec.MemoryWiring.Wiring) (es : List Lung.Jnl.Entry) (requireSig : Bool := true) : IO Unit :=
  LungSpec.CoreMainRead.resendEndedM Lung.Interp.onlyIf unfailing (LungSpec.MemoryRetain.resendOwed w es)
    (do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (requireSig := requireSig)).1)
    (fun jr => retainWith w none es (fun _ => throw (IO.userError "no store: a recovery makes no fresh note")) jr.append (pure ()))
    Lung.Jnl.Journal.release

/-- `verify-journal`: check a journal's hash chain and its signature (fails closed); never run on a live run's journal. -/
def verifyJournal (path : String) : IO UInt32 :=
  LungSpec.CoreMainRead.verifyJournalM (fun p => do let (es, v) ← Lung.Jnl.inspect p; pure (es.size, v)) emit path

/-- A read-only command over a journal: open it without a writer's place, give its records to `f`, and emit. -/
def readJournal (path : String) (f : List Entry → LungSpec.CliPlan.Output) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.readJournalM
    (fun p req => do pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog p) (some p) (writer := false) (requireSig := req)).2)
    emit path f requireSig

/-- `usage JOURNAL`: per-call numbers table. -/
def usageJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.usageJournalM @readJournal path requireSig

/-- `outcome JOURNAL`: typed outcome JSON line. -/
def outcomeJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.outcomeJournalM @readJournal path requireSig

/-- `round-end JOURNAL`: last round end JSON line. -/
def roundEndJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.roundEndJournalM @readJournal path requireSig

/-- `close JOURNAL OUTCOME-JSON`: append `Outcome.record` at a round end and emit `closeOut`. -/
def closeJournal (path json : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.closeJournalM
    (fun p req => do pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog p) (some p) (writer := false) (requireSig := req)).2)
    (fun p req => do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced p) (some p) (requireSig := req)).1)
    Lung.Jnl.Journal.append Lung.Jnl.Journal.release emit path json requireSig

/-- `close JOURNAL --outcome-file PATH`: `closeJournal` with the JSON read WHOLE from a file (`LungSpec.Cli.closeOf`), so a failure's
text that a command line cannot hold is given exactly. An unreadable file is refused with one line and exit 2, and nothing is written. -/
def closeFile (path file : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.closeFileM readWhole @closeJournal emit path file requireSig

/-- `review JOURNAL`: the reviewer run's typed result as ONE JSON line, read from the journal's own records by the spec's reader (`LungSpec.ReviewTool.verdictOfJournal`
and the review it decoded, `LungSpec.ReviewTool.verdictLine`): `{"verdict":"clean|notes|blocked|unreviewed","findings":[...]}`. A run that never made a valid report is
`unreviewed` — never an approval. Read-only; never run on a live run's journal. -/
def reviewJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.reviewJournalM @readJournal path requireSig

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
def watch (arg : String) (from_ : Nat) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.watchM (do Lung.Instances.list (← Lung.Instances.home)) @readJournal arg from_ requireSig

private abbrev hooks :
    LungSpec.CoreMainRead.CoreMainHooks IO
      LungSpec.MemoryWiring.Wiring Lung.Jnl.Journal Lung.Vars Setup Lung.Interp.Env (IO.Ref (Option String)) :=
  LungSpec.CoreMainRead.mkCoreMainHooks
    IO.println
    IO.eprintln
    (fun k => (IO.getEnv k : IO (Option String)))
    readWhole
    memoryWiring
    apiKey
    Lung.moneyRefusal
    (fun path req => do pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) (some path) (writer := false) (requireSig := req)).2)
    (fun path req => do Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (requireSig := req))
    (fun path req => do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (fresh := true) (requireSig := req)).1)
    Lung.Jnl.Journal.append
    Lung.Jnl.Journal.count
    Lung.Instances.startBeat
    Lung.Interp.rebuild
    Lung.Vars.load
    Lung.Vars.get
    Lung.Models.thisKind
    @Lung.Models.resolve
    @Lung.resolveLimits
    @setupFor
    (fun s => s.sandbox.map (·.cfg.store.toString))
    (fun p => try IO.FS.removeFile p catch _ => pure ())
    Setup.sysText
    @buildEnv
    Lung.Interp.Env.session
    (fun env r => env.reminders.set r)
    Lung.Interp.put
    (IO.mkRef none)
    ST.Ref.get
    Lung.Interp.drive
    printMetrics
    recallFront
    LungSpec.MemoryWiring.startQueueOf
    LungSpec.MemoryWiring.contQueueOf
    LungSpec.MemoryTools.noteCount
    @retainFront
    @resendEnded
    Lung.Instances.home
    System.FilePath.toString
    (fun dir role journal inbox => do let _ ← Lung.Instances.register dir role journal inbox)
    verifyJournal
    @usageJournal
    @outcomeJournal
    @roundEndJournal
    @chatEventsJournal
    @reviewJournal
    @closeJournal
    Lung.Judge.run
    Lung.Route.run
    Lung.Instances.lsRows
    Lung.Instances.retire
    (fun dir id why => Lung.Instances.stop dir id why)
    (fun dir below => Lung.Instances.stopAll dir below)
    @watch
    Lung.CopilotNet.login
    Lung.Copilot.importFromPi
    (fun prof => Lung.Copilot.load prof)
    toString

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
def continueFile (path file : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  LungSpec.CoreMainRead.continueFileM readWhole @continueSession emit path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- `lung-agent ARGS`: the grammar is the spec's (`LungSpec.Cli.parse`) and so is the plan of the command (`LungSpec.CliPlan.plan`);
this delegates to `LungSpec.CoreMainRead.runH` over `hooks`. -/
def run (args : List String) : IO UInt32 :=
  LungSpec.CoreMainRead.runH hooks args

/-- Whatever road `run` leaves by, the heartbeat sidecar is told to end (a clean end has already written its final `ended` beat; a failure has not, and is dead). -/
def main (args : List String) : IO UInt32 := do
  try run args finally Lung.Instances.leaving.set true
