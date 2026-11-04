import Lean.Data.Json
import LungSpec.Delegation
import LungSpec.Steward
import LungSpec.Refusal
import LungSpec.RoleGuard
import LungSpec.Records
import LungSpec.Reading
import LungSpec.Settle
import LungSpec.Calls
import LungSpec.Say
import Lung.Inbox
import Lung.Members
/-! The steward's fleet: tasks delegated to crew, kept in the steward's own record (an append-only ledger), every
state change going through the spec's `Task.step` (so a skipped step, an unvalidated "done", an unlanded retirement
or an unauthorised merge is *refused by the proved transition function*, not by a prompt).

Verbs a steward calls as native tools: `delegate` (a typed brief starts a crew coder in its own worktree),
`validate` (a *disjoint* read-only validator judges the work), `rework`, `land` (needs the principal's authority
token), `list_tasks`, `read_task`, `stop_task`. Crew and validators are separate `lung-agent` processes (scripts/task,
scripts/validate): isolated members, as in rung-fleet, each with its own journal. Unverified glue: the process handling
and the parsing of a crew's output; the transition rules are the spec's. -/
open Lean LungSpec LungSpec.Records

namespace Lung.Fleet

/-! ### Authority: tokens only the principal's channel mints -/

def lungHome : IO System.FilePath := do
  match ← IO.getEnv "LUNG_HOME" with
  | some h => pure h
  | none => pure ((← IO.getEnv "HOME").getD "." ++ "/.lung")

def authDir : IO System.FilePath := do pure ((← lungHome) / "authority")

/-- The principal grants authority, scoped to one project and one request. Run by the human, never by an agent
(the agent's jail cannot see this directory). `mint .principal` is the spec's only way to make a token. -/
def grant (project request : Nat) (actions : List Act) : IO Unit := do
  let some tok := mint .principal project request actions | throw (IO.userError "mint refused")
  let dir ← authDir
  IO.FS.createDirAll dir
  IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
  IO.FS.writeFile (dir / s!"{project}--{request}.json") tok.toJson.compress

def loadTokens : IO (List Token) := do
  let dir ← authDir
  if !(← dir.pathExists) then return []
  let mut out : List Token := []
  for e in (← dir.readDir) do   -- determinism-ok: the tokens are only ever tested with `any` (`permittedB`), so their order is not observable
    if let .ok j := Json.parse (← IO.FS.readFile e.path) then
      if let some tok := Token.ofJson j then out := tok :: out
  pure out

/-! ### The ledger -/

/-- The stage's name in the ledger and in every message: the spec's (`LungSpec.Refusal.stageName`). -/
def stageToString : Stage → String := LungSpec.Refusal.stageName

-- The task record (`Rec`), its JSON and the stage names are the spec's: `LungSpec.Records`.

structure Fleet where
  dir     : System.FilePath         -- this steward's artifacts (member logs, steer inboxes); its task table lives in the journal
  repo    : System.FilePath         -- the project's primary clone (scripts/ live there)
  project : Nat
  request : Nat
  depth   : Nat                     -- this steward's depth in the fleet (0 = top)
  maxTasks : Nat                    -- the live-task cap (the ledger is bounded: `spawn_ledger_bounded`)
  seen    : IO.Ref (List String)    -- verb calls so far, for the repeat guard
  recs    : IO.Ref (Array Rec)
  sp      : Members.Spawner         -- the members' processes (one handler, one suite)
  startup : IO.Ref (Array String)    -- tasks the record shows in flight that this fresh process has no member for
  record  : String → IO Unit        -- a task record, written to the agent's own journal (signed, fenced, replayed)

def Fleet.open (dir repo : System.FilePath) (project request depth maxTasks : Nat) (record : String → IO Unit)
    (past : Array String) : IO Fleet := do
  IO.FS.createDirAll dir
  -- the task table is a projection of the journal: the last record for an id wins
  let mut recs : Array Rec := #[]
  for l in past do
    if let .ok j := Json.parse l then
      if let some r := Rec.ofJson j then recs := (recs.filter (·.id != r.id)).push r
  -- reconcile the record with the world: this process has started no crew, so a task in flight in the record is an orphan
  let orphans := (recs.filter fun r => r.stage == .assigned || r.stage == .active || r.stage == .stalled).map fun r => Settle.recovered r.id r.stage
  pure { dir, repo, project, request, depth, maxTasks, seen := ← IO.mkRef [], recs := ← IO.mkRef recs, sp := ← Members.processSpawner, startup := ← IO.mkRef orphans, record }

def Fleet.save (f : Fleet) (r : Rec) : IO Unit := do
  f.recs.modify fun a => (a.filter (·.id != r.id)).push r
  f.record r.toJson.compress

def Fleet.get (f : Fleet) (id : Nat) : IO (Option Rec) := do pure ((← f.recs.get).find? (·.id == id))

/-- The record of a task the spec has just found (`Steward.verb` answered for it, so it exists). -/
def Fleet.recOf (f : Fleet) (id : Nat) : IO Rec := do pure ((← f.get id).getD default)

/-- Apply a transition through the spec; refuse (with the reason) if it is not one. -/
def step (r : Rec) (ev : Ev) (what : String) : Except String Rec :=
  match r.task.step ev with
  | some t => .ok { r with stage := t.stage, author := (t.author.getD r.author) }
  | none => .error s!"refused: {what} is not a legal transition from '{stageToString r.stage}'"

/-! ### Processes -/

/-- The task's name outside the steward: `<request>-t<id>`, so two asks in one repo never share `agent/t1`. -/
def Fleet.taskName (f : Fleet) (id : Nat) := s!"{f.request}-t{id}"

def Fleet.start (f : Fleet) (id : Nat) (kind : String) (cmd : String) (args : Array String) : IO Unit := do
  -- a member must not inherit the steward's role or state, and it runs one level deeper: a member can never start members
  -- (depth cap, `spawn_depth_bounded`; steward mode is refused at depth >= 2, so "a crew member cannot start crew" holds even if its
  -- environment is wrong)
  let depthEnv : Array (String × Option String) := #[("LUNG_DEPTH", some (toString (LungSpec.RoleGuard.spawnDepth f.depth)))]
  let unset : Array (String × Option String) := #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none)]
  -- a crew coder's inbox: where `steer_task` puts what the steward wants it to read next
  let inboxEnv : Array (String × Option String) := if kind == "crew" then #[("LUNG_INBOX", some (f.dir / "inbox" / s!"t{id}").toString)] else #[]
  f.sp.start id kind cmd args f.repo (unset ++ depthEnv ++ inboxEnv)

/-- Perform one act the spec's `verb` returned: start the member it names, or kill it. The handler's whole part is which process, with which
arguments; `prompt` is the crew coder's brief. -/
def Fleet.perform (f : Fleet) (r : Rec) (prompt : String) : Steward.Act → IO Unit
  | .startCrew id => do f.start id "crew" ((← IO.getEnv "LUNG_CREW_CMD").getD (f.repo / "scripts" / "task").toString) #[f.taskName id, prompt]
  | .startValidator id => f.start id "validator" (f.repo / "scripts" / "validate").toString #[f.taskName id, r.doneWhen]
  | .startLand id => f.start id "land" "bash" #["-c", "cd \"$1\" && \"$2\" merge --yes", "_", r.worktree, (f.repo / "scripts" / "wt").toString]   -- the worktree is text a crew printed: an argument, never shell source
  | .startDeliver id => f.start id "deliver" "bash" #["-c", "cd \"$1\" && DELIVER_VERDICT=\"$3\" \"$4\" \"$(git symbolic-ref --short HEAD)\" \"$2\"", "_", r.worktree, f.taskName id, r.verdict, (f.repo / "scripts" / "deliver-pr").toString]
  | .kill id => f.sp.kill id
  | .queueSteer _ => pure ()

/-- The steward's state as the spec sees it (`LungSpec.Steward`): the task slots and the processes alive. -/
def Fleet.state (f : Fleet) : IO Steward.State := do
  let recs ← f.recs.get
  let procs ← f.sp.running
  pure { maxTasks := f.maxTasks,
         slots := recs.toList.map fun r => { id := r.id, task := r.task, crewDone := r.crewDone, pr := r.pr },
         running := procs.toList.map fun (id, kind) =>
           (id, Reading.kindOf kind) }

/-- Write back what a spec step changed on the existing records (stage and whether the crew finished). -/
def Fleet.sync (f : Fleet) (st : Steward.State) : IO Unit := do
  for sl in st.slots do
    if let some r ← f.get sl.id then
      if r.stage != sl.task.stage || r.crewDone != sl.crewDone || r.pr != sl.pr then
        f.save { r with stage := sl.task.stage, crewDone := sl.crewDone, pr := sl.pr }

/-- A finished process: keep what it printed (the handler's job), let the spec read it (`LungSpec.Reading.read`), decide what that does to the task
(`memberDone`) and what the record keeps (`Settle.recorded`), and say what the steward is told (`Settle.wording`, proved to name only verbs the
step does not refuse). -/
def Fleet.settle (f : Fleet) (id : Nat) (kind : String) (rc : UInt32) (out err : String) : IO String := do
  -- keep what the member printed: the steward's record points at it (never lose a member's output)
  (IO.FS.writeFile (f.dir / s!"{kind}-{id}.log") (out ++ "\n--- stderr ---\n" ++ err)) |>.catchExceptions fun _ => pure ()
  let some r ← f.get id | pure (Settle.noRecord id)
  let st ← f.state
  let rd := Reading.read id (Reading.kindOf kind) rc out err
  f.sync (Steward.memberDone st rd.ev)
  let c : Settle.Ctx := { id, rc, out, err, author := r.author, worktree := r.worktree, pre := st }
  if let some r2 := Settle.recorded c rd (← f.recOf id) then f.save r2
  pure (Settle.wording c rd)

/-- A finished member: read what it printed and tell the steward. -/
def Fleet.report (f : Fleet) (d : Members.Done) : IO String :=
  match d.result with
  | .ok (rc, out, err) => f.settle d.id d.kind rc out err
  | .error e => pure (Settle.failedToRun d.id d.kind e)

/-- Messages for processes that have finished (non-blocking). -/
def Fleet.poll (f : Fleet) : IO (Array String) := do
  let mut msgs := #[]
  for d in ← f.sp.poll do msgs := msgs.push (← f.report d)
  let orphans ← f.startup.modifyGet fun a => (a, #[])
  pure (orphans ++ msgs)

def Fleet.pending (f : Fleet) : IO Nat := do pure (← f.sp.running).size

/-- Tasks still in flight (not finished, validated, stopped or retired): the steward may not finish past them
(spec `finish_needs_settled`). A task that is `done` and waits for the principal's authority to land is settled enough. -/
def Fleet.unsettled (f : Fleet) : IO (Array Rec) := do
  pure ((← f.recs.get).filter fun r => r.stage == .assigned || r.stage == .active || r.stage == .held || r.stage == .stalled)

/-- Wait for every running process (a steward about to stop must not leave members unsettled). -/
def Fleet.awaitAll (f : Fleet) : IO (Array String) := do
  let mut msgs := #[]
  for d in ← f.sp.awaitAll do msgs := msgs.push (← f.report d)
  pure msgs

/-! ### The verbs -/

-- Reading a call's arguments is the spec's (`LungSpec.Calls`); the chief reads its own with the same two functions until it moves too.
abbrev argStr := LungSpec.Calls.argStr
abbrev argNat := LungSpec.Calls.argNat

/-- The words for a spec reply: `LungSpec.Say.words` decides them (proved: always bracketed, a verb that succeeded names its task, each refusal names what
it is about); this reads from the world what the wording needs (which crew runs, the recorded stage) and prints it. `fresh`: a steer that was not already queued. -/
def Fleet.say (f : Fleet) (verbName : String) (r : Steward.Reply) (fresh : Bool := true) : IO String := do
  let recs ← f.recs.get
  let procs ← f.sp.running
  let ctx : LungSpec.Refusal.FleetCtx :=
    { verb := verbName, project := f.project, request := f.request, maxTasks := f.maxTasks,
      stageOf := fun id => (recs.find? (·.id == id)).map (·.stage),
      crewRuns := fun id => procs.any fun (i, k) => i == id && k == "crew" }
  pure (Say.words ctx fresh r)

/-- One call from the model: the spec reads it (`Calls.front`: JSON, the doom-loop guard, which verb, which arguments; proved total, and its refusals
bracketed), and the step decides (`Steward.verb`); this performs the acts and writes the words. -/
def Fleet.call (f : Fleet) (name args : String) : IO String := do
  -- the doom-loop guard's history: how often this exact call was made before (a verb that changes state is never refused as a repeat: `Calls.guard_spares_writers`)
  let key := name ++ "|" ++ args
  let times := (← f.seen.get).count key
  f.seen.modify (key :: ·)
  let st ← f.state
  -- every decision below is `Steward.verb` (proved: the cap, the complete brief, the validator who is not the author, authority to
  -- land, no verb marking a task done or retired)
  match Calls.front name args times with
  | .badArgs => return LungSpec.Refusal.badArgs
  | .repeated => return LungSpec.Refusal.repeatRefused
  | .needs v a => return LungSpec.Refusal.needsArg v a
  | .needsA v a => return LungSpec.Calls.needsAText v a
  | .unknown n => return LungSpec.Refusal.unknownVerb n
  | .ok c =>
  match c with
  | .delegate goal doneWhen delivery autonomy =>
    let ⟨st', reply, acts⟩ := Steward.verb st (c.verb false)
    if let .assigned id author := reply then
      let r0 : Rec := { id, goal, doneWhen, delivery, autonomy, stage := ((st'.find id).map (·.task.stage)).getD .active, author }
      f.save r0
      acts.forM (f.perform r0 (Say.briefPrompt r0))
    f.say name reply
  | .validate id =>
    let ⟨_, reply, acts⟩ := Steward.verb st (c.verb false)
    if let .validating .. := reply then acts.forM (f.perform (← f.recOf id) "")
    f.say name reply
  | .rework id instructions =>
    let ⟨st', reply, acts⟩ := Steward.verb st (c.verb false)
    if let .reworking _ := reply then
      let r ← f.recOf id
      f.sync st'
      acts.forM (f.perform r (Say.reworkPrompt r instructions))
    f.say name reply
  | .steer id msg =>
    let ⟨_, reply, _⟩ := Steward.verb st (c.verb false)
    if let .steerQueued _ := reply then
      -- a durable item in the member's inbox, read at its next boundary (props 5.1), idempotent by correlation id
      let inbox := f.dir / "inbox" / s!"t{id}"
      let n ← Lung.Inbox.count inbox
      let fresh ← Lung.Inbox.send inbox s!"{id}-{n + 1}" msg
      return ← f.say name reply fresh
    f.say name reply
  | .land id =>
    let toks ← loadTokens
    let ⟨_, reply, acts⟩ := Steward.verb st (c.verb (permittedB toks f.project f.request .merge))
    if let .landing _ := reply then acts.forM (f.perform (← f.recOf id) "")
    f.say name reply
  | .deliver id =>
    let ⟨_, reply, acts⟩ := Steward.verb st (c.verb false)
    if let .delivering _ := reply then acts.forM (f.perform (← f.recOf id) "")
    f.say name reply
  | .list => return Say.list (← f.recs.get).toList
  | .read id =>
    let some r ← f.get id | return ← f.say name (.noSuchTask id)
    return Say.read r
  | .stop _ =>
    let ⟨st', reply, acts⟩ := Steward.verb st (c.verb false)
    if let .stopped _ := reply then
      acts.forM (f.perform default "")
      f.sync st'
    f.say name reply

/-! ### The tools the model sees -/

/-- The schema is the verb table's (`LungSpec.Calls.schema`): the same table the parser reads, so the two cannot drift (`Calls.schema_names`). -/
def tools : Json := LungSpec.Calls.schema

end Lung.Fleet
