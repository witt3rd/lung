import Lean.Data.Json
import LungSpec.Delegation
import LungSpec.Provenance
import LungSpec.Chief
import LungSpec.Refusal
import Lung.Instances
import LungSpec.OffGate
import LungSpec.RoleGuard
import LungSpec.Records
import LungSpec.Reading
import LungSpec.ChiefSettle
import LungSpec.ChiefCalls
import LungSpec.ChiefPlan
import LungSpec.ChiefSay
import LungSpec.ChiefShow
import LungSpec.ChiefLanded
import LungSpec.ChiefEntry
import LungSpec.Projection
import LungSpec.Away
import Lung.Ledger
import Lung.Fleet
import Lung.Inbox
import Lung.Members
/-! The chief: the principal's chief-of-staff (rung-fleet props 2.1, 7, 8).

It does no project work. It takes asks from the ledger into **its own record** (`items.jsonl`, append-only, the queue),
hands each to a steward (a separate `lung-agent` process, one level down), has the result verified by a validator that is
not the steward, and closes the ask. A decision only the principal can make is a *held item with a key*; only a resolution
carrying that key closes it (`lung-agent resolve KEY "answer"`, the principal's channel). Every state change goes through
the spec's `Task.step`, so an incomplete ask, an unverified "done" or an unlanded retirement is refused by the proved
function. Unverified glue: process handling and parsing of members' output. -/
open Lean LungSpec LungSpec.Records

namespace Lung.Chief

-- The ask record (`Item`), its JSON and the stage names are the spec's: `LungSpec.Records`.

structure Chief where
  dir     : System.FilePath
  repo    : System.FilePath
  project : Nat
  ledger  : Ledger.Backend
  maxItems : Nat
  items   : IO.Ref (Array Item)
  sp      : Members.Spawner
  startup : IO.Ref (Array String)    -- what the record says that this fresh process cannot see: asks left in flight by an earlier one
  nextKey : IO.Ref Nat               -- the next hold key (`LungSpec.Chief.State.nextKey`): above every hold key the queue journal ever recorded
  away    : IO.Ref Bool              -- is the principal away: the last `away` record of the queue journal (`LungSpec.awayOf`)
  recordAway : String → IO Unit
  record  : String → IO Unit        -- an item record, written to the agent's own journal (signed, fenced, replayed)
  seen    : IO.Ref (List String)

def Chief.open (dir repo : System.FilePath) (project maxItems : Nat) (ledger : Ledger.Backend) (record : String → IO Unit)
    (past : Array String) (recordAway : String → IO Unit) (away0 : Bool) : IO Chief := do
  IO.FS.createDirAll dir
  -- the chief's queue is a projection of its journal (`LungSpec.ChiefEntry.queueOf`: the last record for an ask wins; the key counter passes every record's key)
  let q := LungSpec.ChiefEntry.queueOf past.toList
  -- reconcile the record with the world: this process has started no steward, so an ask in flight in the record is an orphan
  let orphans := (LungSpec.Projection.chiefOrphans maxItems q.nextKey q.items).toArray
  pure { dir, repo, project, ledger, maxItems, items := ← IO.mkRef q.items.toArray, sp := ← Members.processSpawner, seen := ← IO.mkRef [], startup := ← IO.mkRef orphans, nextKey := ← IO.mkRef q.nextKey, away := ← IO.mkRef away0, recordAway, record }

def Chief.save (c : Chief) (i : Item) : IO Unit := do
  c.items.modify fun a => (a.filter (·.issue != i.issue)).push i
  c.record i.toJson.compress

def Chief.get (c : Chief) (issue : Nat) : IO (Option Item) := do pure ((← c.items.get).find? (·.issue == issue))

def stepItem (i : Item) (ev : Ev) (what : String) : Except String Item :=
  match i.task.step ev with
  | some t => .ok { i with stage := t.stage, steward := (t.author.getD i.steward), holdKey := (t.key.getD 0) }
  | none => .error s!"refused: {what} is not a legal transition from '{Fleet.stageToString i.stage}'"

/-- The chief's state as the spec sees it (`LungSpec.Chief`): the record and the processes alive. -/
def Chief.state (c : Chief) : IO LungSpec.Chief.State := do
  pure (LungSpec.Projection.chiefState c.maxItems (← c.nextKey.get) (← c.items.get).toList (← c.sp.running).toList)

/-- Write back what a spec step changed on the existing records (`LungSpec.Projection.chiefSync`: only the records a step changed). -/
def Chief.sync (c : Chief) (st : LungSpec.Chief.State) : IO Unit := do
  c.nextKey.modify (max · st.nextKey)
  for i in LungSpec.Projection.chiefSync (← c.items.get).toList st do c.save i

/-- Write a status note to the ledger unless the principal is away and it is not urgent (`LungSpec.ChiefEntry.noteIf`). The record keeps everything. -/
def Chief.notify (c : Chief) (n : LungSpec.Notice) (issue : Nat) (text : String) : IO Unit := do
  if let some (i, t) := LungSpec.ChiefEntry.noteIf (← c.away.get) n issue text then c.ledger.note i t

/-- A finished member: what it printed is read by `LungSpec.ChiefSettle.settle` (proved: the event is the reading, the message is a bracketed statement that names its ask,
the restart advice is a verb `Chief.verb` accepts); this writes the log and performs what the spec returns. -/
def Chief.settle (c : Chief) (issue : Nat) (kind : String) (rc : UInt32) (out err : String) : IO String := do
  (IO.FS.writeFile (c.dir / s!"{kind}-{issue}.log") (out ++ "\n--- stderr ---\n" ++ err)) |>.catchExceptions fun _ => pure ()
  let r := LungSpec.ChiefSettle.settle (← c.state) { issue, kind := LungSpec.ChiefSettle.memberOfKind kind, rc, out, err }
  c.sync r.state
  if let some rep := r.report then if let some i ← c.get issue then c.save { i with report := rep }
  if let some v := r.verdict then if let some i ← c.get issue then c.save { i with verdict := v }
  if let some (n, text) := r.note then c.notify n issue text
  pure r.message

/-- A file's text, when it exists. -/
def readOpt (f : System.FilePath) : IO (Option String) := do
  if ← f.pathExists then pure (some (← IO.FS.readFile f)) else pure none

/-- The principal's resolutions: `resolutions/KEY.txt`, written by `lung-agent resolve KEY "answer"`, and `away.txt`. `LungSpec.ChiefEntry.resolutions` decides what they change (only a
resolution carrying a held item's key closes that hold; a later report that merely answers it does not); this reads the files, then performs the presence's change and each resolution's step. -/
def Chief.resolutions (c : Chief) : IO (Array String) := do
  let items := (← c.items.get).toList
  let awayFile ← readOpt (c.dir / "away.txt")
  let answers ← (LungSpec.ChiefEntry.wanted items).filterMapM fun (n, f) => do pure ((← readOpt (c.dir / "resolutions" / f)).map (n, ·))
  let p := LungSpec.ChiefEntry.resolutions c.maxItems (← c.nextKey.get) items (← c.sp.running).toList (← c.away.get) awayFile answers
  if let some (b, w) := p.away then
    c.away.set b
    c.recordAway w
  for s in p.steps do
    c.sync s.state
    if let some i := s.save then c.save i
    c.notify s.note.1 s.note.2.1 s.note.2.2
  pure p.messages.toArray

/-- A finished member: read what it printed and tell the chief. -/
def Chief.report (c : Chief) (d : Members.Done) : IO String :=
  match d.result with
  | .ok (rc, out, err) => c.settle d.id d.kind rc out err
  | .error e => pure (LungSpec.ChiefSettle.failedToRun d.id d.kind e)

def Chief.poll (c : Chief) : IO (Array String) := do
  let mut msgs := #[]
  for d in ← c.sp.poll do msgs := msgs.push (← c.report d)
  let orphans ← c.startup.modifyGet fun a => (a, #[])
  pure (orphans ++ msgs ++ (← c.resolutions))

def Chief.awaitAll (c : Chief) : IO (Array String) := do
  let mut msgs := #[]
  for d in ← c.sp.awaitAll do msgs := msgs.push (← c.report d)
  pure (msgs ++ (← c.resolutions))

/-- Items the chief may not finish past: assigned or active (held for the principal and done are settled enough to report). -/
def Chief.unsettled (c : Chief) : IO (Array Item) := do
  pure (LungSpec.Projection.unsettledItems (← c.items.get).toList).toArray

def Chief.pending (c : Chief) : IO Nat := do pure (← c.sp.running).size

/-- The command that starts a member (`LungSpec.ChiefEntry.stewardCmdOf`: the environment's, else this binary). -/
def stewardCmd : IO String := do
  pure (LungSpec.ChiefEntry.stewardCmdOf (← IO.getEnv "LUNG_STEWARD_CMD") (← IO.appPath).toString)

/-- The words for a spec reply that refused: `LungSpec.Refusal.chiefWording` decides them (proved: always bracketed, and each refusal
names what it is about); this reads from the world what the wording needs and prints it. -/
def renderRefusal (c : Chief) (verbName : String) (r : LungSpec.Chief.Reply) (issue : Option Nat := none) : IO String := do
  let procs ← c.sp.running
  let items ← c.items.get
  let ctx : LungSpec.Refusal.ChiefCtx :=
    { verb := verbName, issue := issue, maxItems := c.maxItems,
      running := fun n => procs.any fun (x, k) => x == n && k == "steward",
      refOf := fun n => ((items.find? (·.issue == n)).map (·.ref)).getD "" }
  pure (LungSpec.Refusal.chiefWording ctx r)

/-- Perform a verb's plan (`LungSpec.ChiefPlan`: the machine's reply and the effects it asks for, as fields): write back the state, save the record, queue the message, start the
process, post the decision, write the note, then say the reply (or show the listing). It takes no reply apart: a plan that did not work asks for nothing and is worded as a refusal. -/
def Chief.perform (c : Chief) (name : String) (issue : Option Nat) (p : LungSpec.ChiefPlan.Plan) : IO String := do
  if let some st := p.sync then c.sync st
  if let some i := p.save then c.save i
  let mut fresh := true
  if let some (n, m) := p.inbox then
    let inbox := c.dir / "inbox" / toString n
    let k ← Lung.Inbox.count inbox
    fresh ← Lung.Inbox.send inbox (LungSpec.Provenance.chiefCorr n k) (LungSpec.Provenance.chiefText n k m)
  if let some q := p.start then c.sp.start q.issue q.kind q.cmd q.args.toArray c.repo q.env.toArray
  if let some (n, k, text) := p.decision then c.ledger.decision n k text
  if let some (k, n, text) := p.note then c.notify k n text
  match p.refusal with
  | some r => renderRefusal c name r issue
  | none => pure (p.shown.getD (LungSpec.ChiefSay.sayOk fresh p.reply))

/-- The proof that the work landed (`LungSpec.ChiefLanded`: the spec says what to ask `gh` and what its answer means); this runs `git fetch` and `gh` when it is asked to. -/
def Chief.landed (c : Chief) (item : Option Item) : IO Bool := do
  let gh ← if let some pr := LungSpec.ChiefPlan.ghTarget item then do
      let _ ← IO.Process.output { cmd := "git", args := #["-C", c.repo.toString, "fetch", "--quiet"] }
      let out ← IO.Process.output { cmd := "gh", args := #["pr", "view", pr, "--json", "state", "--jq", ".state"] }
      pure (some ({ rc := out.exitCode, out := out.stdout } : LungSpec.ChiefLanded.GhRead))
    else pure none
  pure (LungSpec.ChiefLanded.landedOf (LungSpec.ChiefPlan.landedNeed item) gh)

/-- Do a read the spec asked for (`LungSpec.ChiefEntry.reads`); when it did not, nothing is read and the default stands. -/
def readIf {α : Type} (asked : Bool) (read : IO α) (dflt : α) : IO α := if asked then read else pure dflt

/-- A verb call. `LungSpec.ChiefEntry.callOf` (the guard over the one verb table) decides whether it is admitted (the guard over the one verb table: bad arguments, the doom loop, a missing `issue`,
an unknown name) and what it asks; `LungSpec.Chief.verb` decides what happens (proved: the cap, an ask taken only with Intent and Done when, closed only with proof it
landed, a fresh hold key, bounded restarts). This reads the world, performs the acts and writes the words. -/
def Chief.call (c : Chief) (name args : String) : IO String := do
  -- every call is recorded, also one with arguments that are not JSON: its key can only meet a call that is refused the same way
  let times := LungSpec.CallGuard.timesSeen (← c.seen.get) name args
  c.seen.modify (LungSpec.CallGuard.key name args :: ·)
  match LungSpec.ChiefEntry.callOf name args times with
  | .error r => pure r.text
  | .ok call =>
    let item := (← call.issue.mapM c.get).getD none
    let need := LungSpec.ChiefEntry.reads call
    let asks ← readIf need.asks c.ledger.list #[]
    let ctx : LungSpec.ChiefPlan.Ctx :=
      { dir := c.dir.toString, repo := c.repo.toString, project := c.project, stewardCmd := ← stewardCmd, validateCmd := ← (do match ← IO.getEnv "LUNG_VALIDATE_CMD" with | some s => pure s | none => throw (IO.userError "chief: LUNG_VALIDATE_CMD is not set: the project names its validator command")), item,
        asks := asks.toList.map fun a => { issue := a.issue, title := a.title, intent := a.intent, doneWhen := a.doneWhen : LungSpec.ChiefShow.AskLine },
        items := (← c.items.get).toList, landed := ← readIf need.landed (c.landed item) false }
    match LungSpec.ChiefPlan.plan (← c.state) (LungSpec.ChiefEntry.withAsk ctx call.issue) call with
    -- the owner's off switch, read at every spawn: a verb that would start a member is only its refusal (`LungSpec.Off.chiefGate`)
    | some p => c.perform name call.issue (LungSpec.Off.chiefGate (← Lung.Instances.offActive) name p)
    | none => pure (LungSpec.ChiefSay.sayOk true .listed)   -- every verb has a plan (`LungSpec.ChiefPlan.plan_isSome`)

/-- The model's tool list, one function per verb of the table (`LungSpec.ChiefCalls.table`: the same table the guard admits calls by). -/
private def tool (v : LungSpec.CallGuard.VerbSpec) : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", v.name), ("description", v.desc),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj (v.props.map fun (k, d) => (k, Json.mkObj [("type", "string"), ("description", d)]))),
      ("required", Json.arr (v.required.toArray.map Json.str))])])]

def tools : Json := Json.arr (LungSpec.ChiefCalls.table.toArray.map tool)

/-- The principal's presence: `away.txt` in the chief's directory (`lung-agent away on|off`). -/
def setAway (dir : System.FilePath) (on : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "away.txt") (if on then "on" else "off")

/-- The principal's channel: record a resolution for a held decision (never run by an agent). -/
def resolve (dir : System.FilePath) (key : Nat) (answer : String) : IO Unit := do
  let d := dir / "resolutions"
  IO.FS.createDirAll d
  IO.FS.writeFile (d / LungSpec.ChiefSettle.resolutionFile key) answer

end Lung.Chief
