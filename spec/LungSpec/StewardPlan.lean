import LungSpec.Calls
import LungSpec.Say
import LungSpec.RoleGuard
/-! # The steward's plan: what one call does to the world, as data (decision 0007: the interpreting leaves the handler)

`Fleet.call` matched on the parsed call, ran `Steward.verb`, then matched again on the reply to decide what to write, which processes to start with which
arguments and environment, and whether a steer goes to a member's inbox. Those matches were decisions in I/O code (and the compiler copied the rest of the
handler into each arm). Here one pure function, `plan`, answers all of it with a record; the handler is one interpreter over the record's fields.

* **The plan's reply is the step's** (`plan_reply_eq_verb_reply`): nothing the plan adds can change what `Steward.verb` decided.
* **Processes are the acts** (`procs_iff_acts`): the members a plan starts are exactly the `start*` acts of the step, one per act, in order; a refusal (no acts)
  starts nothing. Their command, arguments and environment are computed here (`PlanCtx.proc`), not in the handler.
* **An inbox item only for a steer that was queued** (`inbox_only_on_steerQueued`): the plan puts a message in a member's inbox only when the step said
  `steerQueued`, and then it is the call's own message for the call's own task.
* **A member never inherits the steward's role, and runs one level deeper** (`proc_env_clean`, `proc_env_depth`): every process in a plan clears the role and
  fleet variables and carries the depth one past the steward's (`RoleGuard.spawnDepth`).

What is **not** proved: that the processes the handler starts are the ones the plan names (the spawner's contract); that `scripts/task` and friends do
what their names say. `impl/Lung/PlanCheck.lean` pins every command line against the code this replaces. -/
namespace LungSpec.Steward
open LungSpec LungSpec.Records LungSpec.Calls

/-- The commands that start a member: the PROJECT's crew runner, validator, lander and delivery, read from the world. The spec names no repository's files. -/
structure Cmds where
  crew     : String
  validate : String
  land     : String
  deliver  : String

/-- What the plan needs from the world that the step does not know: where the steward lives, how deep it is, and the project's commands. -/
structure PlanCtx where
  repo    : String
  dir     : String
  request : Nat
  depth   : Nat
  cmds    : Cmds

/-- One process to start: which member, which command and arguments, and the environment changes (`none` unsets). -/
structure ProcSpec where
  id   : Nat
  kind : String
  cmd  : String
  args : List String
  env  : List (String × Option String)

/-- A durable item for a member's inbox: the directory, the task it is for, the text. The item's correlation id needs the count already there. -/
structure InboxPut where
  path : String
  task : Nat
  msg  : String

/-- The correlation id of the next item, given how many the inbox holds (a repeat of the same steer is the same item). -/
def InboxPut.corr (p : InboxPut) (n : Nat) : String := s!"{p.task}-{n + 1}"

/-- Everything a call does, as data: the reply the step gave, the record to write, the state to write back onto the records, the processes to start, the
members to kill, the inbox item to send. -/
structure Plan where
  reply : Reply
  save  : Option Rec
  sync  : Option State
  procs : List ProcSpec
  kills : List Nat
  inbox : Option InboxPut

/-- The task's name outside the steward: `<request>-t<id>`, so two asks in one repo never share `agent/t1`. -/
def PlanCtx.taskName (c : PlanCtx) (id : Nat) : String := s!"{c.request}-t{id}"
def PlanCtx.inboxPath (c : PlanCtx) (id : Nat) : String := c.dir ++ "/inbox/t" ++ toString id

/-- A member must not inherit the steward's role or state, and it runs one level deeper: a member can never start members (depth cap `spawn_depth_bounded`).
A crew coder's inbox is where `steer_task` puts what the steward wants it to read next. -/
def PlanCtx.member (c : PlanCtx) (id : Nat) (kind cmd : String) (args : List String) : ProcSpec :=
  { id, kind, cmd, args,
    env := [("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none),
            ("LUNG_DEPTH", some (toString (RoleGuard.spawnDepth c.depth)))] ++
          (if kind == "crew" then [("LUNG_INBOX", some (c.inboxPath id))] else []) }

/-- The process an act starts (`r`: the task's record; `prompt`: the crew coder's brief), or none for an act that starts nothing. The worktree is text a
crew printed: an argument, never shell source. -/
def PlanCtx.proc (c : PlanCtx) (r : Rec) (prompt : String) : Act → Option ProcSpec
  | .startCrew id => some (c.member id "crew" c.cmds.crew [c.taskName id, prompt])
  | .startValidator id => some (c.member id "validator" c.cmds.validate [c.taskName id, r.doneWhen])
  | .startLand id => some (c.member id "land" "bash" ["-c", "cd \"$1\" && \"$2\" && echo \"Merged to main\"", "_", r.worktree, c.cmds.land])
  | .startDeliver id =>
    some (c.member id "deliver" "bash" ["-c", "cd \"$1\" && DELIVER_VERDICT=\"$3\" \"$4\" \"$(git symbolic-ref --short HEAD)\" \"$2\"", "_",
      r.worktree, c.taskName id, r.verdict, c.cmds.deliver])
  | .kill _ | .queueSteer _ => none

/-- The member an act starts (kind by the spawner's name for it), or none. -/
def Act.member? : Act → Option (Nat × String)
  | .startCrew id => some (id, "crew")
  | .startValidator id => some (id, "validator")
  | .startLand id => some (id, "land")
  | .startDeliver id => some (id, "deliver")
  | .kill _ | .queueSteer _ => none

/-- The member an act kills, or none. -/
def Act.victim? : Act → Option Nat
  | .kill id => some id
  | _ => none

/-- The record of a task the step knows (the step answered for it, so it exists; a missing one reads as the default). -/
def recAt (recs : List Rec) (id : Nat) : Rec := (recs.find? (·.id == id)).getD default

/-- The record of a task just assigned: the brief as sent, the stage the step gave it. -/
def newRec (s : State) (id author : Nat) (goal doneWhen delivery autonomy : String) : Rec :=
  { id, goal, doneWhen, delivery, autonomy, stage := ((s.find id).map (·.task.stage)).getD .active, author }

/-- A plan that only answers. -/
def Plan.say (r : Reply) : Plan := ⟨r, none, none, [], [], none⟩

/-- The record a call's acts work on and the prompt a crew coder it starts is given. A task just assigned is not in the table yet: its record is the one the
plan saves. -/
def work (recs : List Rec) (call : Call) (o : Out) : Rec × String :=
  match call, o.reply with
  | .delegate g d l a _, .assigned id author _ => let r := newRec o.state id author g d l a; (r, Say.briefPrompt r)
  | .rework id ins, _ => let r := recAt recs id; (r, Say.reworkPrompt r ins)
  | .validate id, _ | .land id, _ | .deliver id, _ => (recAt recs id, "")
  | _, _ => (default, "")

/-- **What follows from a step's answer** (`o`: what `verb` returned for `call`): the acts are the processes to start and the members to kill; the reply
says which record to save, what to write back, which inbox item to send. -/
def planOf (c : PlanCtx) (recs : List Rec) (call : Call) (o : Out) : Plan :=
  let w := work recs call o
  { reply := o.reply
    save := match call, o.reply with
      | .delegate .., .assigned .. => some w.1
      | _, _ => none
    sync := match call, o.reply with
      | .rework .., .reworking _ | .stop _, .stopped _ => some o.state
      | _, _ => none
    procs := o.acts.filterMap (c.proc w.1 w.2)
    kills := o.acts.filterMap Act.victim?
    inbox := match call, o.reply with
      | .steer id m, .steerQueued _ => some ⟨c.inboxPath id, id, m⟩
      | _, _ => none }

/-- **The plan of one call**: the step decides (`verb`), the plan says what the world does about it. `auth`: the principal granted merge authority for this
project and request (read by a landing only). -/
def plan (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (call : Call) : Plan := planOf c recs call (verb s (call.verb auth))

/-- **The plan's reply is the step's.** -/
theorem plan_reply_eq_verb_reply (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (call : Call) :
    (plan c s recs auth call).reply = (verb s (call.verb auth)).reply := rfl

theorem proc_member (c : PlanCtx) (r : Rec) (prompt : String) (a : Act) :
    (c.proc r prompt a).map (fun p => (p.id, p.kind)) = a.member? := by
  cases a <;> rfl

/-- **Processes are the acts.** The members the plan starts are the members the step's acts name, in order: nothing starts that the step did not decide, and
nothing it decided is dropped. (A step that refuses has no acts, so starts nothing: pinned by `impl/Lung/PlanCheck.lean`.) -/
theorem procs_iff_acts (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (call : Call) :
    (plan c s recs auth call).procs.map (fun p => (p.id, p.kind)) = (verb s (call.verb auth)).acts.filterMap Act.member? := by
  simp only [plan, planOf, List.map_filterMap, proc_member]

/-- **A refused delegation plans nothing.** When the feasibility check refuses a delegation, the plan starts no process, saves no record, kills and sends nothing: no member starts, so no
model call is made for it (`Steward.delegate_infeasible_starts_nothing`). -/
theorem plan_infeasible_plans_nothing (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (call : Call) (why : Feasibility.Why)
    (h : (verb s (call.verb auth)).reply = .refusedInfeasible why) :
    (plan c s recs auth call).procs = [] ∧ (plan c s recs auth call).save = none ∧ (plan c s recs auth call).kills = [] ∧
    (plan c s recs auth call).inbox = none ∧ (plan c s recs auth call).sync = none := by
  have hacts : (verb s (call.verb auth)).acts = [] := by
    generalize call.verb auth = v at h ⊢
    cases v with
    | delegate b files => exact (delegate_infeasible_starts_nothing s b files why h).2
    | _ => simp only [verb, Out.keep, Out.act] at h ⊢ <;> (repeat' split at h) <;> simp_all
  simp only [plan, planOf, hacts, List.filterMap_nil, h]
  refine ⟨trivial, ?_, trivial, ?_, ?_⟩ <;> cases call <;> simp

/-- A queued steer is for the task the call named. -/
theorem steer_queued_task (s : State) (id : Nat) (g : Bool) (k : Nat) (h : (verb s (.steer id g)).reply = .steerQueued k) : k = id := by
  simp only [verb, Out.keep, Out.act] at h
  repeat' split at h
  all_goals simp_all

/-- **An inbox item only for a steer that was queued.** The plan sends a message to a member only when the step said `steerQueued` for a `steer_task` call, and
it is that call's own message, for that call's own task. -/
theorem inbox_only_on_steerQueued (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (call : Call) (p : InboxPut)
    (h : (plan c s recs auth call).inbox = some p) :
    (verb s (call.verb auth)).reply = .steerQueued p.task ∧ call = .steer p.task p.msg := by
  simp only [plan, planOf] at h
  split at h
  · rename_i id m k heq
    simp only [Call.verb] at heq
    have := steer_queued_task s id _ k heq
    cases h; subst this; exact ⟨heq, rfl⟩
  · simp at h

/-- **A member never inherits the steward's role, and runs one level deeper.** Every process in a plan clears the role and the fleet variables, and runs at
the depth past the steward's. -/
theorem proc_env_clean (c : PlanCtx) (r : Rec) (prompt : String) (a : Act) (p : ProcSpec) (h : c.proc r prompt a = some p) :
    ("LUNG_ROLE", none) ∈ p.env ∧ ("LUNG_FLEET_DIR", none) ∈ p.env ∧ ("LUNG_JOURNAL", none) ∈ p.env ∧
    ("LUNG_DEPTH", some (toString (RoleGuard.spawnDepth c.depth))) ∈ p.env := by
  cases a <;> simp [PlanCtx.proc, PlanCtx.member] at h <;> subst h <;> simp

end LungSpec.Steward
