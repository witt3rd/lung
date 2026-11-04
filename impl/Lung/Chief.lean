import Lean.Data.Json
import LungSpec.Delegation
import LungSpec.Chief
import LungSpec.Refusal
import LungSpec.RoleGuard
import LungSpec.Records
import LungSpec.Reading
import LungSpec.ChiefSettle
import LungSpec.ChiefCalls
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
  -- the chief's queue is a projection of its journal: the last record for an ask wins
  let mut items : Array Item := #[]
  let mut nextKey := 1
  for l in past do
    if let .ok j := Json.parse l then
      if let some i := Item.ofJson j then
        items := (items.filter (·.issue != i.issue)).push i
        nextKey := max nextKey (i.holdKey + 1)   -- over every record, not just the last of each ask: a resolved hold's key is never given again
  -- reconcile the record with the world: this process has started no steward, so an ask in flight in the record is an orphan
  let orphans := items.filter (fun i => i.stage == .assigned || i.stage == .active || i.stage == .stalled) |>.map fun i =>
    s!"[recovered: ask #{i.issue} ({i.title}) is {Fleet.stageToString i.stage} in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward {i.issue}, or ask the principal.]"
  pure { dir, repo, project, ledger, maxItems, items := ← IO.mkRef items, sp := ← Members.processSpawner, seen := ← IO.mkRef [], startup := ← IO.mkRef orphans, nextKey := ← IO.mkRef nextKey, away := ← IO.mkRef away0, recordAway, record }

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
  let items ← c.items.get
  let procs ← c.sp.running
  pure { maxItems := c.maxItems,
         items := items.toList.map fun i => { issue := i.issue, task := i.task, hasReport := i.report != "", restarts := i.restarts },
         running := procs.toList.map fun (n, kind) => (n, if kind == "steward" then LungSpec.Chief.Member.steward else .validator),
         nextKey := ← c.nextKey.get }

/-- Write back what a spec step changed on the existing records. -/
def Chief.sync (c : Chief) (st : LungSpec.Chief.State) : IO Unit := do
  c.nextKey.modify (max · st.nextKey)
  for it in st.items do
    if let some i ← c.get it.issue then
      let key := it.task.key.getD 0
      let steward := it.task.author.getD i.steward
      if i.stage != it.task.stage || i.holdKey != key || i.steward != steward || i.restarts != it.restarts then
        c.save { i with stage := it.task.stage, holdKey := key, steward := steward, restarts := it.restarts }

def Chief.start (c : Chief) (issue : Nat) (kind cmd : String) (args : Array String) (env : Array (String × Option String)) : IO Unit := do
  let unset : Array (String × Option String) := #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none), ("LUNG_DEPTH", none)]
  c.sp.start issue kind cmd args c.repo (unset ++ env)

/-- Write a status note to the ledger unless the principal is away and it is not urgent (`LungSpec.surfaced`). The record keeps everything. -/
def Chief.notify (c : Chief) (n : LungSpec.Notice) (issue : Nat) (text : String) : IO Unit := do
  if LungSpec.surfaced (← c.away.get) n then c.ledger.note issue text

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

/-- The principal's resolutions: `resolutions/KEY.txt`, written by `lung-agent resolve KEY "answer"`. Only a resolution
carrying a held item's key closes that hold (a later report that merely answers it does not). -/
def Chief.resolutions (c : Chief) : IO (Array String) := do
  let d := c.dir / "resolutions"
  let mut msgs := #[]
  -- the principal's presence, from their channel; a change is recorded in the journal, so it survives a restart
  let af := c.dir / "away.txt"
  if ← af.pathExists then
    if let some want := LungSpec.ChiefSettle.awayChange (← c.away.get) (← IO.FS.readFile af) then
      c.away.set want
      c.recordAway (LungSpec.ChiefSettle.awayRecord want)
      msgs := msgs.push (LungSpec.ChiefSettle.awayWording want)
  if !(← d.pathExists) then return msgs
  for i in (← c.items.get) do
    if LungSpec.ChiefSettle.awaiting i.stage i.holdKey then
      let f := d / LungSpec.ChiefSettle.resolutionFile i.holdKey
      if ← f.pathExists then
        let answer := (← IO.FS.readFile f).trimAscii.toString
        -- what the answer changes is `LungSpec.Chief.resolve` (a held ask goes back to active; a done ask loses its decision)
        c.sync (LungSpec.Chief.resolve (← c.state) i.issue)
        if let some i' ← c.get i.issue then c.save { i' with holdText := "" }
        c.notify .progress i.issue (LungSpec.ChiefSettle.resolvedNote i.holdKey answer)
        msgs := msgs.push (LungSpec.ChiefSettle.resolvedMessage i.holdKey i.issue answer)
  pure msgs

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
  pure ((← c.items.get).filter fun i => i.stage == .assigned || i.stage == .active || i.stage == .stalled)

def Chief.pending (c : Chief) : IO Nat := do pure (← c.sp.running).size

def stewardCmd : IO String := do
  match ← IO.getEnv "LUNG_STEWARD_CMD" with
  | some c => pure c
  | none =>
    -- the binary may have been rebuilt while this chief runs (the path then reads "... (deleted)"): the running image is
    -- still reachable as /proc/self/exe, so a steward always starts from the same build as its chief
    let p := (← IO.appPath).toString
    pure (if p.endsWith " (deleted)" then "/proc/self/exe" else p)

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

/-- What a call's JSON says of one argument: its shape and nothing else (what it means is `LungSpec.CallGuard`'s). -/
def argView (j : Json) (k : String) : LungSpec.CallGuard.ArgVal :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => .num n.toString
  | some (.str s) => .str s
  | some _ => .other
  | none => .missing

/-- A verb call. `LungSpec.ChiefCalls.parse` decides whether it is admitted (the guard over the one verb table: bad arguments, the doom loop, a missing `issue`,
an unknown name) and what it asks; `LungSpec.Chief.verb` decides what happens (proved: the cap, an ask taken only with Intent and Done when, closed only with proof it
landed, a fresh hold key, bounded restarts). This reads the world, performs the acts and writes the words. -/
def Chief.call (c : Chief) (name args : String) : IO String := do
  -- every call is recorded, also one with arguments that are not JSON: its key can only meet a call that is refused the same way
  let times := LungSpec.CallGuard.timesSeen (← c.seen.get) name args
  c.seen.modify (LungSpec.CallGuard.key name args :: ·)
  let call ← match LungSpec.ChiefCalls.parse name ((Json.parse args).toOption.map fun j k => argView j k) times with
    | .error r => return r.text
    | .ok call => pure call
  let st ← c.state
  let verbOf (w : LungSpec.ChiefCalls.World) := call.verb w
  match call with
  | .listAsks =>
    let asks ← c.ledger.list
    let items ← c.items.get
    if asks.isEmpty then return "(the ledger has no open asks)"
    return "\n".intercalate (asks.toList.map fun a =>
      let st := match items.find? (·.issue == a.issue) with | some i => Fleet.stageToString i.stage | none => "not taken"
      s!"#{a.issue} [{st}] {a.title}\n   Intent: {a.intent}\n   Done when: {a.doneWhen}")
  | .take n =>
    let ask := (← c.ledger.list).find? (·.issue == n)
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (verbOf { ask := ask.map fun a => (a.intent, a.doneWhen), landed := false })
    match reply, ask with
    | .taken _, some a =>
      let stage := ((st'.find n).map (·.task.stage)).getD .assigned
      c.save { issue := n, title := a.title, intent := a.intent, doneWhen := a.doneWhen, stage := stage }
      return s!"[#{n} taken into the record (assigned). Next: start_steward {n}.]"
    | other, _ => renderRefusal c name other (some n)
  | .startSteward n =>
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (verbOf ⟨none, false⟩)
    match reply with
    | .started _ sid =>
      let some i ← c.get n | return ← renderRefusal c name (.notInRecord n)
      c.sync st'
      let cmd ← stewardCmd
      let commission := s!"Work item #{n}: {i.title}\nIntent: {i.intent}\nDone when: {i.doneWhen}\nDelegate this to crew, have it validated, and report the outcome."
      c.start n "steward" cmd #[commission] #[("LUNG_ROLE", some "steward"), ("LUNG_DEPTH", some (toString LungSpec.RoleGuard.chiefChildDepth)), ("LUNG_PROJECT", some (toString c.project)),
        ("LUNG_REQUEST", some (toString n)), ("LUNG_FLEET_DIR", some ((c.dir / "stewards" / toString n).toString)),
        ("LUNG_JOURNAL", some ((c.dir / s!"steward-{n}.journal").toString)),
        ("LUNG_INBOX", some ((c.dir / "inbox" / toString n).toString))]
      return s!"[steward #{sid} started for #{n} (one level down). Its report arrives as a message.]"
    | other => renderRefusal c name other
  | .steer n msg =>
    let ⟨_, reply, _⟩ := LungSpec.Chief.verb st (verbOf ⟨none, false⟩)
    match reply with
    | .steerQueued _ =>
      let inbox := c.dir / "inbox" / toString n
      let k ← Lung.Inbox.count inbox
      let fresh ← Lung.Inbox.send inbox s!"{n}-{k + 1}" msg
      return s!"[steer queued for #{n}'s steward{if fresh then "" else " (already queued)"}; it reads it at its next turn boundary.]"
    | other => renderRefusal c name other
  | .verify n ref pr =>
    let ⟨_, reply, _⟩ := LungSpec.Chief.verb st (verbOf ⟨none, false⟩)
    match reply with
    | .validating _ =>
      let some i ← c.get n | return ← renderRefusal c name (.notInRecord n)
      let vcmd := (← IO.getEnv "LUNG_VALIDATE_CMD").getD (c.repo / "scripts" / "validate_repo").toString
      -- delivered but not landed work lives on a branch, not on main: the validator must judge that ref
      c.save { i with ref, pr }
      c.start n "validator" vcmd (if ref.isEmpty then #[i.doneWhen] else #[i.doneWhen, ref]) #[]
      return s!"[a validator, not the steward, is judging #{n} against its Done when. Its verdict arrives as a message.]"
    | other => renderRefusal c name other
  | .askPrincipal n q opts rec_ =>
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (verbOf ⟨none, false⟩)
    match reply with
    | .held _ k =>
      c.sync st'
      let some i ← c.get n | return ← renderRefusal c name (.notInRecord n)
      let text := s!"{q}\n\nOptions: {opts}\n\nRecommendation: {rec_}\n\nStays stopped until answered: #{n}.{if i.pr.isEmpty then "" else s!" Pull request: {i.pr}"}"
      c.save { i with holdKey := k, holdText := text }
      c.ledger.decision n k text
      return s!"[#{n} is held for the principal (key {k}). Only a resolution carrying key {k} closes it: they answer with `lung-agent resolve {k} \"...\"`.]"
    | other => renderRefusal c name other
  | .close n =>
    -- the handler's part of the proof that the work landed: the delivered pull request is MERGED on GitHub (a squash merge leaves the branch
    -- unreachable from main, so no ancestor guess); work with no pull request is landed only if it was judged on main itself
    let landed ← match ← c.get n with
      | some i =>
        if i.stage != .done then pure true
        else if i.pr.isEmpty then pure (i.ref.isEmpty || i.ref == "main")
        else do
          let _ ← IO.Process.output { cmd := "git", args := #["-C", c.repo.toString, "fetch", "--quiet"] }
          let out ← IO.Process.output { cmd := "gh", args := #["pr", "view", i.pr, "--json", "state", "--jq", ".state"] }
          pure (out.exitCode == 0 && out.stdout.trimAscii == "MERGED")
      | none => pure true
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (verbOf ⟨none, landed⟩)
    match reply with
    | .closed _ =>
      let verdict := ((← c.get n).map (·.verdict)).getD ""
      c.sync st'
      c.notify .review n s!"done and verified: {verdict}"
      return s!"[#{n} closed (verified by a validator, noted on the ledger).]"
    | other => renderRefusal c name other
  | .listItems =>
    let items ← c.items.get
    if items.isEmpty then return "(the record is empty)"
    return "\n".intercalate (items.toList.map fun i => s!"#{i.issue} {Fleet.stageToString i.stage} {i.title.take 60}{if i.stage == .held then s!"  (held: key {i.holdKey})" else ""}")
  | .read n =>
    let some i ← c.get n | return ← renderRefusal c name (.notInRecord n)
    return s!"#{i.issue} {i.title} ({Fleet.stageToString i.stage})\nIntent: {i.intent}\nDone when: {i.doneWhen}\nverdict: {i.verdict}\nsteward report:\n{i.report}{if i.holdText != "" then s!"\nheld decision (key {i.holdKey}):\n{i.holdText}" else ""}"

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
