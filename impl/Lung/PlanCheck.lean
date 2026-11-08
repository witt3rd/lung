import LungSpec
import Lean.Data.Json
/-! # The steward's plan, byte for byte (decision 0007: the interpreting moved into the spec)

`LungSpec.Steward.plan` answers, for one call, which record to save, what to write back, which processes to start (command, arguments, environment), which
members to kill and what to put in an inbox. This suite pins it against the handler it replaced: the `Legacy` code below is `Fleet.call`, `Fleet.perform` and
`Fleet.start` as they stood before the move (kept as the reference, each effect printed as one line). Every call of every kind is run on every state that
a few steps of the machine reach (with the records the table would hold), and the effects the plan names are compared, as a sorted list, with what the old
handler did; the command lines are also pinned as literals. Test code: not part of what `lung-agent` executes. -/
namespace Lung.PlanCheck
open Lean LungSpec LungSpec.Steward LungSpec.Records LungSpec.Calls

namespace Legacy
/-- `Fleet.start` as it stood: the environment of a member. -/
def env (depth id : Nat) (kind dir : String) : List (String × Option String) :=
  let depthEnv : Array (String × Option String) := #[("LUNG_DEPTH", some (toString (LungSpec.RoleGuard.spawnDepth depth)))]
  let unset : Array (String × Option String) := #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none)]
  let inboxEnv : Array (String × Option String) := if kind == "crew" then #[("LUNG_INBOX", some ((System.FilePath.mk dir) / "inbox" / s!"t{id}").toString)] else #[]
  (unset ++ depthEnv ++ inboxEnv).toList

def line (c : PlanCtx) (id : Nat) (kind cmd : String) (args : Array String) : String :=
  s!"start {id} {kind} {cmd} {repr args.toList} {repr (env c.depth id kind c.dir)}"

/-- `Fleet.perform` as it stood (one line per act). -/
def perform (c : PlanCtx) (r : Rec) (prompt : String) : Steward.Act → String
  | .startCrew id => line c id "crew" c.cmds.crew #[s!"{c.request}-t{id}", prompt]
  | .startValidator id => line c id "validator" c.cmds.validate #[s!"{c.request}-t{id}", r.doneWhen]
  | .startLand id => line c id "land" "bash" #["-c", "cd \"$1\" && \"$2\" && echo \"Merged to main\"", "_", r.worktree, c.cmds.land]
  | .startDeliver id => line c id "deliver" "bash" #["-c", "cd \"$1\" && DELIVER_VERDICT=\"$3\" \"$4\" \"$(git symbolic-ref --short HEAD)\" \"$2\"", "_", r.worktree, s!"{c.request}-t{id}", r.verdict, c.cmds.deliver]
  | .kill id => s!"kill {id}"
  | .queueSteer _ => ""

/-- What `Fleet.call` did for a call, given what the step answered (`recs`: the table). -/
def effects (c : PlanCtx) (recs : List Rec) (call : Call) (o : Out) : List String :=
  let recOf := fun id => (recs.find? (·.id == id)).getD default
  let acts := fun r p => (o.acts.map (perform c r p)).filter (· != "")
  match call with
  | .delegate goal doneWhen delivery autonomy _ =>
    if let .assigned id author _ := o.reply then
      let r0 : Rec := { id, goal, doneWhen, delivery, autonomy, stage := ((o.state.find id).map (·.task.stage)).getD .active, author }
      s!"save {r0.toJson.compress}" :: acts r0 (Say.briefPrompt r0)
    else []
  | .validate id => if let .validating .. := o.reply then acts (recOf id) "" else []
  | .rework id ins => if let .reworking _ := o.reply then "sync" :: acts (recOf id) (Say.reworkPrompt (recOf id) ins) else []
  | .steer id msg => if let .steerQueued _ := o.reply then [s!"inbox {c.dir}/inbox/t{id} {id} {msg}"] else []
  | .land id => if let .landing _ := o.reply then acts (recOf id) "" else []
  | .deliver id => if let .delivering _ := o.reply then acts (recOf id) "" else []
  | .stop _ => if let .stopped _ := o.reply then acts default "" ++ ["sync"] else []
  | _ => []
end Legacy

/-- What the plan names, as the same lines. -/
def planLines (p : Plan) : List String :=
  (p.save.map fun r => s!"save {r.toJson.compress}").toList ++ (p.sync.map fun _ => "sync").toList ++
  p.procs.map (fun s => s!"start {s.id} {s.kind} {s.cmd} {repr s.args} {repr s.env}") ++ p.kills.map (s!"kill {·}") ++
  (p.inbox.map fun i => s!"inbox {i.path} {i.task} {i.msg}").toList

def sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

def full : Brief := { goal := some 1, doneWhen := some 1, delivery := some .branch, autonomy := some .edit }

def calls : List Call :=
  [.delegate "goal\nx é" "dw" "pr" "edit_and_commit" "impl/X.lean", .delegate "g" "d" "bogus" "edit" "impl/X.lean", .delegate "" "d" "pr" "edit" "impl/X.lean"] ++
  [1, 2, 3].flatMap fun i => [.validate i, .rework i "fix \"it\" é", .steer i "go on", .steer i "", .land i, .deliver i, .stop i, .read i] ++ [.list]

def dlg (s : State) : State := (verb s (.delegate full ["impl/X.lean"])).state

/-- States the machine reaches: a task delegated, finished, validated, landed or delivered, failed, retired, sent back, and two tasks. -/
def states : List State :=
  let s0 : State := { maxTasks := 2, slots := [], running := [] }
  let a := dlg s0
  let fin := memberDone a (.crewDone 1 true)
  let val := (verb fin (.validate 1)).state
  let done := memberDone val (.validatorDone 1 true)
  let landing := (verb done (.land 1 true)).state
  let deliv := (verb done (.deliver 1)).state
  [s0, a, dlg a, dlg (dlg a), fin, val, done, landing, deliv, memberDone deliv (.deliverDone 1 "u"), memberDone landing (.landDone 1 true),
   memberDone a (.crewDone 1 false), (verb fin (.rework 1)).state, memberDone (dlg a) (.crewDone 2 true), (verb done (.stop 1)).state,
   (verb a (.stop 1)).state]

/-- The table that goes with a state: one record per slot, with a worktree and a verdict that hold shell metacharacters. -/
def recsOf (s : State) : List Rec :=
  s.slots.map fun sl => { id := sl.id, goal := s!"g{sl.id}", doneWhen := s!"done when {sl.id} \"q\"", delivery := "pr", autonomy := "edit", stage := sl.task.stage,
                          author := authorOf sl.id, worktree := s!"/w t/{sl.id}$x", verdict := "VERDICT: PASS\nok" }

def ctx0 : PlanCtx := { repo := "/home/u/lung", dir := "/var/f", request := 9, depth := 0, cmds := { crew := "/home/u/lung/scripts/task", validate := "/home/u/lung/scripts/validate", land := "/home/u/lung/scripts/land-direct", deliver := "/home/u/lung/scripts/deliver-pr" } }

def ctxs : List PlanCtx :=
  [{ repo := "/home/u/lung", dir := "/var/f", request := 9, depth := 0, cmds := { crew := "/home/u/lung/scripts/task", validate := "/home/u/lung/scripts/validate", land := "/home/u/lung/scripts/land-direct", deliver := "/home/u/lung/scripts/deliver-pr" } },
   { repo := "/r", dir := "/d/e", request := 4, depth := 1, cmds := { crew := "/opt/crew --x", validate := "/r/v", land := "/r/l", deliver := "/r/d" } }]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let mut effects := 0
  for c in ctxs do
    for s in states do
      let recs := recsOf s
      for call in calls do
        for auth in [true, false] do
          n := n + 1
          let o := verb s (call.verb auth)
          let p := plan c s recs auth call
          if sorted (planLines p) != sorted (Legacy.effects c recs call o) then
            if bad < 5 then IO.eprintln s!"[plan] {planLines p} <> {Legacy.effects c recs call o}"
            bad := bad + 1
          effects := effects + (planLines p).length
          if p.procs.length > 1 then IO.eprintln "[plan] a call started more than one process"; bad := bad + 1
  -- the corpus must reach the effects (a vacuous comparison of empty lists would pass)
  if effects < 100 then IO.eprintln s!"[plan] only {effects} effects in the corpus"; bad := bad + 1
  -- the command lines, as literals
  let c := ctx0
  let r : Rec := { id := 1, goal := "g", doneWhen := "make test", delivery := "pr", autonomy := "edit", stage := .done, author := 1001, worktree := "/w", verdict := "PASS" }
  let lit := fun (a : Steward.Act) => (c.proc r "P" a).map fun s => s!"{s.cmd} {s.args}"
  let want : List (Option String) :=
    [some "/home/u/lung/scripts/task [9-t1, P]", some "/home/u/lung/scripts/validate [9-t1, make test]",
     some "bash [-c, cd \"$1\" && \"$2\" && echo \"Merged to main\", _, /w, /home/u/lung/scripts/land-direct]", none]
  let got := [lit (.startCrew 1), lit (.startValidator 1), lit (.startLand 1), lit (.kill 1)]
  n := n + 1
  if got != want then IO.eprintln s!"[plan] command lines {got}"; bad := bad + 1
  if (c.proc r "P" (.startCrew 1)).map (·.env) != some (Legacy.env 0 1 "crew" "/var/f") then IO.eprintln "[plan] crew environment"; bad := bad + 1
  if bad == 0 then IO.println s!"plan: {n} (call, state) pairs, {effects} effects: the plan starts, saves, kills and sends what the handler it replaced did: ok"
  return if bad == 0 then 0 else 1

end Lung.PlanCheck
