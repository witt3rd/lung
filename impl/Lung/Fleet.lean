import Lean.Data.Json
import LungSpec.Delegation
import LungSpec.Steward
import LungSpec.Refusal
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
open Lean LungSpec

namespace Lung.Fleet

/-! ### Authority: tokens only the principal's channel mints -/

def actOfString : String → Option Act
  | "merge" => some .merge | "discard" => some .discard | "irreversible" => some .irreversible
  | "security" => some .securitySensitive | _ => none

def actToString : Act → String
  | .merge => "merge" | .discard => "discard" | .irreversible => "irreversible"
  | .securitySensitive => "security" | .ordinary => "ordinary"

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
  let j := Json.mkObj [("project", tok.project), ("request", tok.request),
    ("actions", Json.arr (tok.actions.toArray.map fun a => Json.str (actToString a)))]
  IO.FS.writeFile (dir / s!"{project}--{request}.json") j.compress

def loadTokens : IO (List Token) := do
  let dir ← authDir
  if !(← dir.pathExists) then return []
  let mut out : List Token := []
  for e in (← dir.readDir) do
    if let .ok j := Json.parse (← IO.FS.readFile e.path) then
      let p := (j.getObjVal? "project").toOption.bind (·.getNat?.toOption)
      let r := (j.getObjVal? "request").toOption.bind (·.getNat?.toOption)
      let as := ((j.getObjVal? "actions").toOption.bind (·.getArr?.toOption)).getD #[]
      if let (some p, some r) := (p, r) then
        out := ⟨p, r, (as.toList.filterMap fun a => a.getStr?.toOption.bind actOfString)⟩ :: out
  pure out

/-! ### The ledger -/

/-- The stage's name in the ledger and in every message: the spec's (`LungSpec.Refusal.stageName`). -/
def stageToString : Stage → String := LungSpec.Refusal.stageName

def stageOfString : String → Stage
  | "assigned" => .assigned | "active" => .active | "held" => .held | "stalled" => .stalled
  | "done" => .done | "failed" => .failed | "retired" => .retired | _ => .spawned

instance : Inhabited Stage := ⟨.spawned⟩

structure Rec where
  id        : Nat
  goal      : String
  doneWhen  : String
  delivery  : String
  autonomy  : String
  stage     : Stage
  author    : Nat
  worktree  : String := ""
  crewDone  : Bool := false
  report    : String := ""
  verdict   : String := ""
  pr        : String := ""
  deriving Inhabited

def Rec.toJson (r : Rec) : Json :=
  Json.mkObj [("id", r.id), ("goal", r.goal), ("done_when", r.doneWhen), ("delivery", r.delivery),
    ("autonomy", r.autonomy), ("stage", stageToString r.stage), ("author", r.author), ("worktree", r.worktree),
    ("crew_done", r.crewDone), ("report", r.report), ("verdict", r.verdict), ("pr", r.pr)]

def Rec.ofJson (j : Json) : Option Rec := do
  let s (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
  let n (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0
  pure { id := ← (j.getObjVal? "id").toOption.bind (·.getNat?.toOption), goal := s "goal", doneWhen := s "done_when",
         delivery := s "delivery", autonomy := s "autonomy", stage := stageOfString (s "stage"), author := n "author",
         worktree := s "worktree", crewDone := ((j.getObjVal? "crew_done").toOption.bind (·.getBool?.toOption)).getD false,
         report := s "report", verdict := s "verdict", pr := s "pr" }

/-- The spec's task for a record (the fields `step` looks at). -/
def Rec.task (r : Rec) : Task :=
  { stage := r.stage, author := if r.author == 0 then none else some r.author }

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
  let orphans := (recs.filter fun r => r.stage == .assigned || r.stage == .active || r.stage == .stalled).map fun r =>
    s!"[recovered: task #{r.id} is {stageToString r.stage} in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task {r.id}, then rework_task it or stop_task it.]"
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
def Fleet.taskName (f : Fleet) (id : Nat) : String := s!"{f.request}-t{id}"

def Fleet.start (f : Fleet) (id : Nat) (kind : String) (cmd : String) (args : Array String) : IO Unit := do
  -- a member must not inherit the steward's role or state, and it runs one level deeper: a member can never start members
  -- (depth cap, `spawn_depth_bounded`; steward mode is refused at depth >= 2, so "a crew member cannot start crew" holds even if its
  -- environment is wrong)
  let depthEnv : Array (String × Option String) := #[("LUNG_DEPTH", some (toString (f.depth + 1)))]
  let unset : Array (String × Option String) := #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none)]
  -- a crew coder's inbox: where `steer_task` puts what the steward wants it to read next
  let inboxEnv : Array (String × Option String) := if kind == "crew" then #[("LUNG_INBOX", some (f.dir / "inbox" / s!"t{id}").toString)] else #[]
  f.sp.start id kind cmd args f.repo (unset ++ depthEnv ++ inboxEnv)

/-- Perform one act the spec's `verb` returned: start the member it names, or kill it. The handler's whole part is which process, with which
arguments; `prompt` is the crew coder's brief. -/
def Fleet.perform (f : Fleet) (r : Rec) (prompt : String) : Steward.Act → IO Unit
  | .startCrew id => do f.start id "crew" ((← IO.getEnv "LUNG_CREW_CMD").getD (f.repo / "scripts" / "task").toString) #[f.taskName id, prompt]
  | .startValidator id => f.start id "validator" (f.repo / "scripts" / "validate").toString #[f.taskName id, r.doneWhen]
  | .startLand id => f.start id "land" "bash" #["-c", s!"cd {r.worktree} && {(f.repo / "scripts" / "wt").toString} merge --yes"]
  | .startDeliver id => f.start id "deliver" "bash" #["-c", "cd \"$1\" && DELIVER_VERDICT=\"$3\" \"$4\" \"$(git symbolic-ref --short HEAD)\" \"$2\"", "_", r.worktree, s!"t{id}", r.verdict, (f.repo / "scripts" / "deliver-pr").toString]
  | .kill id => f.sp.kill id
  | .queueSteer _ => pure ()

/-- The steward's state as the spec sees it (`LungSpec.Steward`): the task slots and the processes alive. -/
def Fleet.state (f : Fleet) : IO Steward.State := do
  let recs ← f.recs.get
  let procs ← f.sp.running
  pure { maxTasks := f.maxTasks,
         slots := recs.toList.map fun r => { id := r.id, task := r.task, crewDone := r.crewDone, pr := r.pr },
         running := procs.toList.map fun (id, kind) =>
           (id, match kind with | "crew" => Steward.Member.crew | "validator" => .validator | "deliver" => .deliver | _ => .land) }

/-- Write back what a spec step changed on the existing records (stage and whether the crew finished). -/
def Fleet.sync (f : Fleet) (st : Steward.State) : IO Unit := do
  for sl in st.slots do
    if let some r ← f.get sl.id then
      if r.stage != sl.task.stage || r.crewDone != sl.crewDone || r.pr != sl.pr then
        f.save { r with stage := sl.task.stage, crewDone := sl.crewDone, pr := sl.pr }

private def lastLines (s : String) (n : Nat) : String :=
  let ls := (s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  "\n".intercalate (ls.drop (ls.length - n))

private def between (s pre : String) : String :=
  match (s.splitOn pre).drop 1 |>.head? with
  | some rest => (rest.splitOn "\n").head!.trimAscii.toString
  | none => ""

/-- A finished process: read what it printed (the handler's job), let the spec's `memberDone` decide what that does to the task, and
yield a message for the steward. -/
def Fleet.settle (f : Fleet) (id : Nat) (kind : String) (rc : UInt32) (out err : String) : IO String := do
  -- keep what the member printed: the steward's record points at it (never lose a member's output)
  (IO.FS.writeFile (f.dir / s!"{kind}-{id}.log") (out ++ "\n--- stderr ---\n" ++ err)) |>.catchExceptions fun _ => pure ()
  let some r ← f.get id | pure s!"[task {id}: finished, but no such record]"
  let st ← f.state
  match kind with
  | "crew" =>
    let wt := between out "task: worktree "
    let committed := out.contains "committed on agent/"
    let wt' := if wt.isEmpty then r.worktree else wt
    f.sync (Steward.memberDone st (.crewDone id committed))
    let r1 ← f.recOf id
    if committed then
      f.save { r1 with worktree := wt', report := lastLines out 6 }
      pure s!"[task {id}: the crew coder finished and committed on its branch (worktree {wt'}). Next: validate_task {id}.]"
    else
      f.save { r1 with report := lastLines out 8 }
      pure s!"[task {id}: the crew coder ended without a commit (exit {rc}); the task is failed. {lastLines (out ++ "\n" ++ err) 4}]"
  | "validator" =>
    let (pass, line) := Members.verdict out
    f.sync (Steward.memberDone st (.validatorDone id pass))
    let r1 ← f.recOf id
    if pass then
      f.save { r1 with verdict := line }
      pure s!"[task {id}: validator PASSED it (validator #{Steward.validatorOf id}, not the author #{r.author}). The task is done; landing it needs the principal's authority: land_task {id}.]"
    else
      let said := if line.isEmpty then s!"no VERDICT line: {lastLines out 3}" else line
      f.save { r1 with verdict := said }
      pure s!"[task {id}: validator did NOT pass it: {said}. Use rework_task {id} with instructions, or stop_task {id}.]"
  | "deliver" =>
    let url := between out "PR: "
    f.sync (Steward.memberDone st (.deliverDone id url))
    if url.isEmpty then pure s!"[task {id}: delivery opened no PR (exit {rc}); the task stays done. {lastLines (out ++ "\n" ++ err) 6}]"
    else pure s!"[task {id}: delivered as a pull request. PR: {url}. It stays done: merging it is the principal's.]"
  | _ =>   -- "land"
    let all := out ++ "\n" ++ err      -- wt prints its progress on stderr
    let merged := rc == 0 && all.contains "Merged to main"
    f.sync (Steward.memberDone st (.landDone id merged))
    if merged then pure s!"[task {id}: landed (merged to main) and retired.]"
    else pure s!"[task {id}: landing failed (exit {rc}); the task stays done. {lastLines all 6}]"


/-- A finished member: read what it printed and tell the steward. -/
def Fleet.report (f : Fleet) (d : Members.Done) : IO String :=
  match d.result with
  | .ok (rc, out, err) => f.settle d.id d.kind rc out err
  | .error e => pure s!"[task {d.id}: the {d.kind} process failed to run: {e}]"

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

def argStr (j : Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
/-- A number, given as a number or as a string of digits (models send either). -/
def argNat (j : Json) (k : String) : Option Nat :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => n.toString.toNat?
  | some (.str s) => s.trimAscii.toString.toNat?
  | _ => none

def briefPrompt (r : Rec) : String :=
  s!"Goal: {r.goal}\nDone when: {r.doneWhen}\nDelivery: {r.delivery}\nAutonomy: {r.autonomy}"

/-- The words for a spec reply that refused: `LungSpec.Refusal.fleetWording` decides them (proved: always bracketed, and each refusal
names what it is about); this reads from the world what the wording needs and prints it. -/
def renderRefusal (f : Fleet) (verbName : String) (r : Steward.Reply) : IO String := do
  let recs ← f.recs.get
  let procs ← f.sp.running
  let ctx : LungSpec.Refusal.FleetCtx :=
    { verb := verbName, project := f.project, request := f.request, maxTasks := f.maxTasks,
      stageOf := fun id => (recs.find? (·.id == id)).map (·.stage),
      crewRuns := fun id => procs.any fun (i, k) => i == id && k == "crew" }
  pure (LungSpec.Refusal.fleetWording ctx r)

def Fleet.call (f : Fleet) (name args : String) : IO String := do
  let some j := (Json.parse args).toOption | return LungSpec.Refusal.badArgs
  -- the doom-loop guard (spec `dispatchGuarded`): the same read-only call a third time is refused; a verb that
  -- changes state is never blindly repeated either
  let key := name ++ "|" ++ args
  let times := (← f.seen.get).count key
  f.seen.modify (key :: ·)
  if times ≥ 2 && (name == "list_tasks" || name == "read_task") then
    return LungSpec.Refusal.repeatRefused
  let st ← f.state
  -- every decision below is `Steward.verb` (proved: the cap, the complete brief, the validator who is not the author, authority to
  -- land, no verb marking a task done or retired); this function parses arguments, performs the acts and writes the words
  match name with
  | "delegate" =>
    let goal := argStr j "goal"; let doneWhen := argStr j "done_when"
    let delivery := argStr j "delivery"; let autonomy := argStr j "autonomy"
    let dl : Option Delivery := match delivery with
      | "branch" => some .branch | "pr" => some .pullRequest | "none" => some .none | _ => none
    let au : Option Autonomy := match autonomy with
      | "read_only" => some .readOnly | "edit" => some .edit | "edit_and_commit" => some .editAndCommit | _ => none
    let brief : Brief := { goal := if goal.isEmpty then none else some 1, doneWhen := if doneWhen.isEmpty then none else some 1,
                           delivery := dl, autonomy := au }
    let ⟨st', reply, acts⟩ := Steward.verb st (.delegate brief)
    match reply with
    | .assigned id author =>
      let r0 : Rec := { id, goal, doneWhen, delivery, autonomy, stage := ((st'.find id).map (·.task.stage)).getD .active, author }
      f.save r0
      acts.forM (f.perform r0 (briefPrompt r0))
      return s!"[task {id} assigned to crew coder #{author}; it runs in its own worktree. Its result arrives as a message.]"
    | other => renderRefusal f name other
  | "validate_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "validate_task" "task"
    let ⟨_, reply, acts⟩ := Steward.verb st (.validate id)
    match reply with
    | .validating _ vid author =>
      acts.forM (f.perform (← f.recOf id) "")
      return s!"[validator #{vid} (disjoint from author #{author}, read-only) is judging task {id}. Its verdict arrives as a message.]"
    | other => renderRefusal f name other
  | "rework_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "rework_task" "task"
    let ⟨st', reply, acts⟩ := Steward.verb st (.rework id)
    match reply with
    | .reworking _ =>
      let r ← f.recOf id
      f.sync st'
      acts.forM (f.perform r (briefPrompt r ++ "\n\nRework requested. Validator said: " ++ r.verdict ++ "\nInstructions: " ++ argStr j "instructions"))
      return s!"[task {id} sent back to its crew coder. Its result arrives as a message.]"
    | other => renderRefusal f name other
  | "steer_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "steer_task" "task"
    let msg := argStr j "message"
    if msg.isEmpty then return "[tool error: steer_task needs a `message`]"
    let ⟨_, reply, _⟩ := Steward.verb st (.steer id true)
    match reply with
    | .steerQueued _ =>
      -- a durable item in the member's inbox, read at its next boundary (props 5.1), idempotent by correlation id
      let inbox := f.dir / "inbox" / s!"t{id}"
      let n ← Lung.Inbox.count inbox
      let fresh ← Lung.Inbox.send inbox s!"{id}-{n + 1}" msg
      return s!"[steer queued for task {id}'s crew coder{if fresh then "" else " (already queued)"}; it reads it at its next turn boundary.]"
    | other => renderRefusal f name other
  | "land_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "land_task" "task"
    let toks ← loadTokens
    let ⟨_, reply, acts⟩ := Steward.verb st (.land id (permittedB toks f.project f.request .merge))
    match reply with
    | .landing _ =>
      acts.forM (f.perform (← f.recOf id) "")
      return s!"[landing task {id} (Tier 1 runs as the pre-merge gate). Its result arrives as a message.]"
    | other => renderRefusal f name other
  | "deliver_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "deliver_task" "task"
    let ⟨_, reply, acts⟩ := Steward.verb st (.deliver id)
    match reply with
    | .delivering _ =>
      acts.forM (f.perform (← f.recOf id) "")
      return s!"[delivering task {id}: opening its pull request. Its result (the PR url) arrives as a message.]"
    | other => renderRefusal f name other
  | "list_tasks" =>
    let rs ← f.recs.get
    if rs.isEmpty then return "(no tasks)"
    return "\n".intercalate (rs.toList.map fun r => s!"{r.id}  {stageToString r.stage}  {r.goal.take 70}")
  | "read_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "read_task" "task"
    let some r ← f.get id | return ← renderRefusal f name (.noSuchTask id)
    return s!"task {r.id} ({stageToString r.stage})\n{briefPrompt r}\nauthor #{r.author}, worktree {r.worktree}\nverdict: {r.verdict}\npr: {r.pr}\nlast report:\n{r.report}"
  | "stop_task" =>
    let some id := argNat j "task" | return LungSpec.Refusal.needsArg "stop_task" "task"
    let ⟨st', reply, acts⟩ := Steward.verb st (.stop id)
    match reply with
    | .stopped _ =>
      acts.forM (f.perform default "")
      f.sync st'
      return s!"[task {id} stopped and recorded as failed; its worktree is kept (nothing is discarded)]"
    | other => renderRefusal f name other
  | _ => return LungSpec.Refusal.unknownVerb name

/-! ### The tools the model sees -/

private def tool (name desc : String) (props : List (String × String)) (req : List String) : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", name), ("description", desc),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj (props.map fun (k, d) => (k, Json.mkObj [("type", "string"), ("description", d)]))),
      ("required", Json.arr (req.toArray.map Json.str))])])]

def tools : Json := Json.arr #[
  tool "delegate" "Assign a task to a new crew coder, which works in its own git worktree. A brief needs all four fields; a missing one is refused."
    [("goal", "What to build or change"), ("done_when", "What counts as complete (concrete, checkable)"),
     ("delivery", "branch | pr | none"), ("autonomy", "read_only | edit | edit_and_commit")] ["goal", "done_when", "delivery", "autonomy"],
  tool "validate_task" "Have a read-only validator, who is not the author, judge a finished task. Only a validator's PASS makes a task done." [("task", "Task id")] ["task"],
  tool "rework_task" "Send an active task back to its crew coder with instructions." [("task", "Task id"), ("instructions", "What to fix")] ["task", "instructions"],
  tool "steer_task" "Send a running crew coder a message it will read at its next turn boundary (a durable inbox item, not an interruption)." [("task", "Task id"), ("message", "What it should do or change")] ["task", "message"],
  tool "land_task" "Merge a done task to main. Needs the principal's authority; refused without it." [("task", "Task id")] ["task"],
  tool "deliver_task" "Open a pull request for a done task (once). It never merges: the principal merges." [("task", "Task id")] ["task"],
  tool "list_tasks" "List every task and its stage." [] [],
  tool "read_task" "Show one task: brief, stage, author, verdict and last report." [("task", "Task id")] ["task"],
  tool "stop_task" "Stop a task and record it failed (its worktree is kept)." [("task", "Task id")] ["task"]]

end Lung.Fleet
