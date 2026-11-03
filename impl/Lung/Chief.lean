import Lean.Data.Json
import LungSpec.Delegation
import LungSpec.Chief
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
open Lean LungSpec

namespace Lung.Chief

structure Item where
  issue    : Nat
  title    : String
  intent   : String
  doneWhen : String
  stage    : Stage
  steward  : Nat := 0
  holdKey  : Nat := 0
  holdText : String := ""
  report   : String := ""
  verdict  : String := ""
  restarts : Nat := 0        -- times the steward process was started again after it died
  ref      : String := ""   -- the branch that holds the delivered work (set when it is verified)

def Item.toJson (i : Item) : Json :=
  Json.mkObj [("issue", i.issue), ("title", i.title), ("intent", i.intent), ("done_when", i.doneWhen),
    ("stage", Fleet.stageToString i.stage), ("steward", i.steward), ("hold_key", i.holdKey), ("hold_text", i.holdText),
    ("report", i.report), ("verdict", i.verdict), ("restarts", i.restarts), ("ref", i.ref)]

def Item.ofJson (j : Json) : Option Item := do
  let s (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
  let n (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0
  pure { issue := ← (j.getObjVal? "issue").toOption.bind (·.getNat?.toOption), title := s "title", intent := s "intent",
         doneWhen := s "done_when", stage := Fleet.stageOfString (s "stage"), steward := n "steward", holdKey := n "hold_key",
         holdText := s "hold_text", report := s "report", verdict := s "verdict", restarts := n "restarts", ref := s "ref" }

def Item.task (i : Item) : Task :=
  { stage := i.stage, key := if i.holdKey == 0 then none else some i.holdKey, author := if i.steward == 0 then none else some i.steward }

structure Chief where
  dir     : System.FilePath
  repo    : System.FilePath
  project : Nat
  ledger  : Ledger.Backend
  maxItems : Nat
  items   : IO.Ref (Array Item)
  sp      : Members.Spawner
  startup : IO.Ref (Array String)    -- what the record says that this fresh process cannot see: asks left in flight by an earlier one
  away    : IO.Ref Bool              -- is the principal away: the last `away` record of the queue journal (`LungSpec.awayOf`)
  recordAway : String → IO Unit
  record  : String → IO Unit        -- an item record, written to the agent's own journal (signed, fenced, replayed)
  seen    : IO.Ref (List String)

def Chief.open (dir repo : System.FilePath) (project maxItems : Nat) (ledger : Ledger.Backend) (record : String → IO Unit)
    (past : Array String) (recordAway : String → IO Unit) (away0 : Bool) : IO Chief := do
  IO.FS.createDirAll dir
  -- the chief's queue is a projection of its journal: the last record for an ask wins
  let mut items : Array Item := #[]
  for l in past do
    if let .ok j := Json.parse l then
      if let some i := Item.ofJson j then items := (items.filter (·.issue != i.issue)).push i
  -- reconcile the record with the world: this process has started no steward, so an ask in flight in the record is an orphan
  let orphans := items.filter (fun i => i.stage == .assigned || i.stage == .active || i.stage == .stalled) |>.map fun i =>
    s!"[recovered: ask #{i.issue} ({i.title}) is {Fleet.stageToString i.stage} in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward {i.issue}, or ask the principal.]"
  pure { dir, repo, project, ledger, maxItems, items := ← IO.mkRef items, sp := ← Members.processSpawner, seen := ← IO.mkRef [], startup := ← IO.mkRef orphans, away := ← IO.mkRef away0, recordAway, record }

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
         running := procs.toList.map fun (n, kind) => (n, if kind == "steward" then LungSpec.Chief.Member.steward else .validator) }

/-- Write back what a spec step changed on the existing records. -/
def Chief.sync (c : Chief) (st : LungSpec.Chief.State) : IO Unit := do
  for it in st.items do
    if let some i ← c.get it.issue then
      let key := it.task.key.getD 0
      let steward := it.task.author.getD i.steward
      if i.stage != it.task.stage || i.holdKey != key || i.steward != steward || i.restarts != it.restarts then
        c.save { i with stage := it.task.stage, holdKey := key, steward := steward, restarts := it.restarts }

private def lastLines (s : String) (n : Nat) : String :=
  let ls := (s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  "\n".intercalate (ls.drop (ls.length - n))

def Chief.start (c : Chief) (issue : Nat) (kind cmd : String) (args : Array String) (env : Array (String × Option String)) : IO Unit := do
  let unset : Array (String × Option String) := #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none), ("LUNG_DEPTH", none)]
  c.sp.start issue kind cmd args c.repo (unset ++ env)

/-- Write a status note to the ledger unless the principal is away and it is not urgent (`LungSpec.surfaced`). The record keeps everything. -/
def Chief.notify (c : Chief) (n : LungSpec.Notice) (issue : Nat) (text : String) : IO Unit := do
  if LungSpec.surfaced (← c.away.get) n then c.ledger.note issue text

def Chief.settle (c : Chief) (issue : Nat) (kind : String) (rc : UInt32) (out err : String) : IO String := do
  (IO.FS.writeFile (c.dir / s!"{kind}-{issue}.log") (out ++ "\n--- stderr ---\n" ++ err)) |>.catchExceptions fun _ => pure ()
  let some i ← c.get issue | pure s!"[#{issue}: a member finished, but the chief has no such item]"
  let st ← c.state
  match kind with
  | "steward" =>
    let rep := lastLines out 12
    let died := rc != 0 && rep.isEmpty
    c.sync (LungSpec.Chief.memberDone st (.stewardDone issue died))
    if died then
      -- the steward process died without reporting: it can be started again (bounded, `LungSpec.Chief.restart_guard`)
      c.notify .failure issue s!"steward died (exit {rc}) without a report: {lastLines err 3}"
      pure s!"[the steward for #{issue} DIED (exit {rc}) without a report: {lastLines err 3}. Restarts used: {i.restarts} of 2. Start it again with start_steward {issue}, or ask_principal.]"
    else
      if let some i1 ← c.get issue then c.save { i1 with report := rep }
      c.notify .progress issue s!"steward finished (exit {rc}). Report:\n{rep}"
      pure s!"[steward for #{issue} finished (exit {rc}). Its report:\n{rep}\nNext: verify_ask {issue}, or ask_principal if a decision is needed.]"
  | _ =>   -- "validator"
    let (pass, line) := Members.verdict out
    c.sync (LungSpec.Chief.memberDone st (.validatorDone issue pass))
    let some i1 ← c.get issue | pure s!"[#{issue}: a member finished, but the chief has no such item]"
    if pass then
      c.save { i1 with verdict := line }
      pure s!"[#{issue}: a validator (#{LungSpec.Chief.validatorOf issue}, not the steward) PASSED it. Next: close_ask {issue}.]"
    else
      let said := if line.isEmpty then s!"no VERDICT line: {lastLines out 3}" else line
      c.save { i1 with verdict := said }
      pure s!"[#{issue}: the validator did NOT pass it: {said}. Send it back (start_steward again with what is missing) or ask_principal.]"

/-- A hold key is taken once its resolution file exists, waiting in `resolutions/` or consumed into `resolutions/done/`. -/
def Chief.keyTaken (c : Chief) (k : Nat) : IO Bool := do
  let d := c.dir / "resolutions"
  pure ((← (d / s!"{k}.txt").pathExists) || (← (d / "done" / s!"{k}.txt").pathExists))

/-- The key a new hold gets. The spec's `hold_key_fresh` numbers it past the *live* holds only, so a resolved hold frees its number and
the next hold would meet the old answer's file. The handler therefore never issues a key whose file exists (the smallest free key at or above
the spec's). Still above every live key, so uniqueness among live holds is kept. Containment, not the spec fix (a counter over all holds). -/
def Chief.freshKey (c : Chief) (k : Nat) : IO Nat := do
  let mut k := k
  for _ in [0:100000] do
    if !(← c.keyTaken k) then return k
    k := k + 1
  throw (IO.userError "no free hold key")

/-- The principal's resolutions: `resolutions/KEY.txt`, written by `lung-agent resolve KEY "answer"`. Only a resolution
carrying a held item's key closes that hold (a later report that merely answers it does not). A consumed resolution is moved
to `resolutions/done/KEY.txt` (an atomic rename, after the journal write), so an answer is used once. -/
def Chief.resolutions (c : Chief) : IO (Array String) := do
  let d := c.dir / "resolutions"
  let mut msgs := #[]
  -- the principal's presence, from their channel; a change is recorded in the journal, so it survives a restart
  let af := c.dir / "away.txt"
  if ← af.pathExists then
    let want := (← IO.FS.readFile af).trimAscii.toString == "on"
    if want != (← c.away.get) then
      c.away.set want
      c.recordAway (if want then "on" else "off")
      msgs := msgs.push (if want then "[the principal is now away: tell them only what needs them (a decision, work ready for review, a failure, a missing credential); progress is kept in the record, not pushed]"
                         else "[the principal is back: report what happened while they were away]")
  if !(← d.pathExists) then return msgs
  for i in (← c.items.get) do
    if i.holdKey != 0 && (i.stage == .done || i.stage == .held) then
      let f := d / s!"{i.holdKey}.txt"
      if ← f.pathExists then
        let answer := (← IO.FS.readFile f).trimAscii.toString
        -- what the answer changes is `LungSpec.Chief.resolve` (a held ask goes back to active; a done ask loses its decision)
        c.sync (LungSpec.Chief.resolve (← c.state) i.issue)
        if let some i' ← c.get i.issue then c.save { i' with holdText := "" }
        c.notify .progress i.issue s!"decision {i.holdKey} resolved by the principal: {answer}"
        msgs := msgs.push s!"[decision {i.holdKey} for #{i.issue} was resolved by the principal: {answer}]"
        -- consumed: out of the way. If this fails or the process dies first, the file still blocks its key (`freshKey`), so it cannot release a later hold.
        (do IO.FS.createDirAll (d / "done"); IO.FS.rename f (d / "done" / s!"{i.holdKey}.txt")) |>.catchExceptions fun _ => pure ()
  pure msgs

/-- A finished member: read what it printed and tell the chief. -/
def Chief.report (c : Chief) (d : Members.Done) : IO String :=
  match d.result with
  | .ok (rc, out, err) => c.settle d.id d.kind rc out err
  | .error e => pure s!"[#{d.id}: the {d.kind} process failed to run: {e}]"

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

/-- The words for a spec reply that refused. -/
def renderRefusal (c : Chief) (verbName : String) (r : LungSpec.Chief.Reply) : IO String := do
  let procs ← c.sp.running
  let running (n : Nat) : Bool := procs.any fun (x, k) => x == n && k == "steward"
  match r with
  | .alreadyTaken n => pure s!"[#{n} is already in the record]"
  | .refusedCap => pure s!"[refused: the record already holds {c.maxItems} items (the cap)]"
  | .noSuchAsk n => pure s!"[no open ask #{n} in the ledger]"
  | .refusedIncomplete intentMissing =>
    pure s!"[refused: ask has no {if intentMissing then "Intent" else "Done when"}. I will not guess it: ask the principal to complete the ask.]"
  | .notInRecord n => pure (if verbName == "start_steward" then s!"[#{n} is not in the record; take_ask {n} first]" else s!"[#{n} is not in the record]")
  | .refusedRunning n => pure s!"[refused: the steward for #{n} is still running; steer it with steer_steward, or wait for its report]"
  | .refusedStage n st =>
    pure (if verbName == "close_ask" then s!"[refused: closing the ask is not a legal transition from '{Fleet.stageToString st}' (only an ask a validator has passed can be closed)]"
          else if verbName == "ask_principal" then s!"[refused: holding the ask for the principal is not a legal transition from '{Fleet.stageToString st}']"
          else s!"[refused: #{n} is '{Fleet.stageToString st}']")
  | .refusedRestarts n k => pure s!"[refused: the steward for #{n} was already restarted {k} times; ask_principal instead]"
  | .refusedNotRunning n st =>
    pure s!"[refused: #{n} is '{Fleet.stageToString st}'{if running n then "" else " and its steward is not running"}; only a running steward can be steered]"
  | .needsMessage => pure "[tool error: steer_steward needs a `message`]"
  | .refusedVerify n st reportMissing =>
    pure s!"[refused: #{n} is '{Fleet.stageToString st}'{if reportMissing then " and its steward has not reported" else ""}]"
  | .needsQuestion => pure "[refused: a decision needs a question; it must stand alone and lead with the evidence]"
  | .refusedNotLanded n =>
    let refOf := ((← c.get n).map (·.ref)).getD ""
    pure s!"[refused: the work on {refOf} has not landed on main, and retiring an ask needs proof that it landed. It is verified and done; the principal's authority is needed to merge it: use ask_principal (merge authority), and close_ask once it has landed.]"
  | _ => pure "[tool error: unexpected reply]"

def Chief.call (c : Chief) (name args : String) : IO String := do
  let some j := (Json.parse args).toOption | return "[tool error: the arguments are not valid JSON]"
  let key := name ++ "|" ++ args
  let times := (← c.seen.get).count key
  c.seen.modify (key :: ·)
  if times ≥ 2 && (name == "list_asks" || name == "list_items" || name == "read_item") then
    return "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"
  let issueArg := Fleet.argNat j "issue"
  let st ← c.state
  -- every decision below is `LungSpec.Chief.verb` (proved: the cap, an ask taken only with Intent and Done when, closed only with proof
  -- it landed, a fresh hold key, bounded restarts); this function parses arguments, performs the acts and writes the words
  match name with
  | "list_asks" =>
    let asks ← c.ledger.list
    let items ← c.items.get
    if asks.isEmpty then return "(the ledger has no open asks)"
    return "\n".intercalate (asks.toList.map fun a =>
      let st := match items.find? (·.issue == a.issue) with | some i => Fleet.stageToString i.stage | none => "not taken"
      s!"#{a.issue} [{st}] {a.title}\n   Intent: {a.intent}\n   Done when: {a.doneWhen}")
  | "take_ask" =>
    let some n := issueArg | return "[tool error: take_ask needs `issue`]"
    let ask := (← c.ledger.list).find? (·.issue == n)
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (.take n ask.isSome ((ask.map (·.intent)).getD "" != "") ((ask.map (·.doneWhen)).getD "" != ""))
    match reply, ask with
    | .taken _, some a =>
      let stage := ((st'.find n).map (·.task.stage)).getD .assigned
      c.save { issue := n, title := a.title, intent := a.intent, doneWhen := a.doneWhen, stage := stage }
      return s!"[#{n} taken into the record (assigned). Next: start_steward {n}.]"
    | .refusedIncomplete m, _ => return s!"[refused: ask #{n} has no {if m then "Intent" else "Done when"}. I will not guess it: ask the principal to complete the ask.]"
    | other, _ => renderRefusal c name other
  | "start_steward" =>
    let some n := issueArg | return "[tool error: start_steward needs `issue`]"
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (.startSteward n)
    match reply with
    | .started _ sid =>
      let some i ← c.get n | return s!"[#{n} is not in the record; take_ask {n} first]"
      c.sync st'
      let cmd ← stewardCmd
      let commission := s!"Work item #{n}: {i.title}\nIntent: {i.intent}\nDone when: {i.doneWhen}\nDelegate this to crew, have it validated, and report the outcome."
      c.start n "steward" cmd #[commission] #[("LUNG_ROLE", some "steward"), ("LUNG_DEPTH", some "1"), ("LUNG_PROJECT", some (toString c.project)),
        ("LUNG_REQUEST", some (toString n)), ("LUNG_FLEET_DIR", some ((c.dir / "stewards" / toString n).toString)),
        ("LUNG_JOURNAL", some ((c.dir / s!"steward-{n}.journal").toString)),
        ("LUNG_INBOX", some ((c.dir / "inbox" / toString n).toString))]
      return s!"[steward #{sid} started for #{n} (one level down). Its report arrives as a message.]"
    | other => renderRefusal c name other
  | "steer_steward" =>
    let some n := issueArg | return "[tool error: steer_steward needs `issue`]"
    let msg := Fleet.argStr j "message"
    let ⟨_, reply, _⟩ := LungSpec.Chief.verb st (.steer n (msg != ""))
    match reply with
    | .steerQueued _ =>
      let inbox := c.dir / "inbox" / toString n
      let k ← Lung.Inbox.count inbox
      let fresh ← Lung.Inbox.send inbox s!"{n}-{k + 1}" msg
      return s!"[steer queued for #{n}'s steward{if fresh then "" else " (already queued)"}; it reads it at its next turn boundary.]"
    | other => renderRefusal c name other
  | "verify_ask" =>
    let some n := issueArg | return "[tool error: verify_ask needs `issue`]"
    let ⟨_, reply, _⟩ := LungSpec.Chief.verb st (.verify n)
    match reply with
    | .validating _ =>
      let some i ← c.get n | return s!"[#{n} is not in the record]"
      let vcmd := (← IO.getEnv "LUNG_VALIDATE_CMD").getD (c.repo / "scripts" / "validate_repo").toString
      -- delivered but not landed work lives on a branch, not on main: the validator must judge that ref
      let ref := Fleet.argStr j "ref"
      c.save { i with ref := ref }
      c.start n "validator" vcmd (if ref.isEmpty then #[i.doneWhen] else #[i.doneWhen, ref]) #[]
      return s!"[a validator, not the steward, is judging #{n} against its Done when. Its verdict arrives as a message.]"
    | other => renderRefusal c name other
  | "ask_principal" =>
    let some n := issueArg | return "[tool error: ask_principal needs `issue`]"
    let q := Fleet.argStr j "question"; let opts := Fleet.argStr j "options"; let rec_ := Fleet.argStr j "recommendation"
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (.askPrincipal n (q != ""))
    match reply with
    | .held _ k0 =>
      let k ← c.freshKey k0
      -- the record gets the handler's key from the first write (no moment in which the journal holds the spec's, possibly reused, one)
      let st' := { st' with items := st'.items.map fun it => if it.issue == n then { it with task := { it.task with key := some k } } else it }
      c.sync st'
      let text := s!"{q}\n\nOptions: {opts}\n\nRecommendation: {rec_}\n\nStays stopped until answered: #{n}."
      if let some i ← c.get n then c.save { i with holdKey := k, holdText := text }
      c.ledger.decision n k text
      return s!"[#{n} is held for the principal (key {k}). Only a resolution carrying key {k} closes it: they answer with `lung-agent resolve {k} \"...\"`.]"
    | other => renderRefusal c name other
  | "close_ask" =>
    let some n := issueArg | return "[tool error: close_ask needs `issue`]"
    -- the handler's part of the proof that the work landed: the delivered ref is reachable from main (no ref: verified on main itself)
    let landed ← match ← c.get n with
      | some i =>
        if i.stage == .done && !i.ref.isEmpty then do
          let out ← IO.Process.output { cmd := "git", args := #["-C", c.repo.toString, "merge-base", "--is-ancestor", i.ref, "main"] }
          pure (out.exitCode == 0)
        else pure true
      | none => pure true
    let ⟨st', reply, _⟩ := LungSpec.Chief.verb st (.close n landed)
    match reply with
    | .closed _ =>
      let verdict := ((← c.get n).map (·.verdict)).getD ""
      c.sync st'
      c.notify .review n s!"done and verified: {verdict}"
      return s!"[#{n} closed (verified by a validator, noted on the ledger).]"
    | other => renderRefusal c name other
  | "list_items" =>
    let items ← c.items.get
    if items.isEmpty then return "(the record is empty)"
    return "\n".intercalate (items.toList.map fun i => s!"#{i.issue} {Fleet.stageToString i.stage} {i.title.take 60}{if i.stage == .held then s!"  (held: key {i.holdKey})" else ""}")
  | "read_item" =>
    let some n := issueArg | return "[tool error: read_item needs `issue`]"
    let some i ← c.get n | return s!"[#{n} is not in the record]"
    return s!"#{i.issue} {i.title} ({Fleet.stageToString i.stage})\nIntent: {i.intent}\nDone when: {i.doneWhen}\nverdict: {i.verdict}\nsteward report:\n{i.report}{if i.holdText != "" then s!"\nheld decision (key {i.holdKey}):\n{i.holdText}" else ""}"
  | _ => return s!"[tool error: unknown verb {name}]"

private def tool (name desc : String) (props : List (String × String)) (req : List String) : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", name), ("description", desc),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj (props.map fun (k, d) => (k, Json.mkObj [("type", "string"), ("description", d)]))),
      ("required", Json.arr (req.toArray.map Json.str))])])]

def tools : Json := Json.arr #[
  tool "list_asks" "List the open asks in the ledger, and which are already in your record." [] [],
  tool "take_ask" "Copy an ask into your own record (the queue). Refused if the ask lacks an Intent or a Done when: never guessed." [("issue", "Ask number")] ["issue"],
  tool "start_steward" "Hand a taken ask to a steward (a separate agent one level down). Its report arrives as a message." [("issue", "Ask number")] ["issue"],
  tool "verify_ask" "Have a validator, who is not the steward, judge whether the ask's Done when is met. Only its PASS lets you close the ask. If the work is delivered on a branch and not yet landed, pass that branch as `ref` (the steward's report names it, e.g. agent/t1): the validator then judges that ref, not main." [("issue", "Ask number"), ("ref", "The branch holding the delivered work, from the steward's report; omit once it has landed on main")] ["issue"],
  tool "steer_steward" "Send a running steward a message it will read at its next turn boundary (a durable inbox item, not an interruption)." [("issue", "Ask number"), ("message", "What it should do or change")] ["issue", "message"],
  tool "ask_principal" "Hold an ask for a decision only the principal can make. State it so it stands alone: lead with the evidence, give options and a recommendation." [("issue", "Ask number"), ("question", "The decision needed"), ("options", "The options"), ("recommendation", "What you recommend")] ["issue", "question"],
  tool "close_ask" "Close a verified ask and note it on the ledger. Refused unless a validator passed it." [("issue", "Ask number")] ["issue"],
  tool "list_items" "List everything in your record with its stage." [] [],
  tool "read_item" "Show one item: intent, done-when, verdict, the steward's report and any held decision." [("issue", "Ask number")] ["issue"]]

/-- The principal's presence: `away.txt` in the chief's directory (`lung-agent away on|off`). -/
def setAway (dir : System.FilePath) (on : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "away.txt") (if on then "on" else "off")

/-- The principal's channel: record a resolution for a held decision (never run by an agent). -/
def resolve (dir : System.FilePath) (key : Nat) (answer : String) : IO Unit := do
  let d := dir / "resolutions"
  IO.FS.createDirAll d
  IO.FS.writeFile (d / s!"{key}.txt") answer

end Lung.Chief
