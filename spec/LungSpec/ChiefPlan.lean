import LungSpec.ChiefCalls
import LungSpec.ChiefSay
import LungSpec.RoleGuard
import LungSpec.Records
/-! # What a chief verb does, as a record (decision 0007, the plan-record design: `Chief.call` becomes one interpreter)

`Chief.call` (`impl/Lung/Chief.lean`) ran `LungSpec.Chief.verb`, then took the reply apart with a `match` per verb (`.started _ _ => ...`, `| other => refuse`) to
decide which effects to perform; the compiler lifted each such `match` into a function of its own and the handler carried the code of all of them. Here
the verb's **plan** is data: the reply, whether it worked, and the effects it asks for, each as a field (the state to write back, the record to save, the
message to queue, the process to start). The handler is one interpreter over those fields and takes no reply apart.

* **The reply is the proved verb's** (`plan_ok_reply`): a plan that works carries exactly the reply `Chief.verb` gave, and that reply is a success
  (`plan_ok_success`); a refusal carries the machine's reply, or `notInRecord` when the record the plan needs is missing (`plan_refused_reply`).
* **A refusal asks for nothing** (`plan_refused_inert`): no state written, no record saved, no message queued, no process started.
* **The effects are the machine's acts** (`start_is_act`, `inbox_only_when_queued`): a process is started only for the act
  `Chief.verb` returned, a message is queued only when the reply says it was.
* **The state written back is the machine's** (`plan_sync_state`).

What is **not** proved: that the handler performs the plan as written (it is one `if let` per field); the world reads (the record, the environment).
`impl/Lung/ChiefPlanCheck.lean` pins the processes the plan starts byte for byte against what `Chief.call` started before. -/
namespace LungSpec.ChiefPlan
open LungSpec LungSpec.ChiefCalls

/-- A process to start: which ask, which kind of member, its command line and environment (`none`: unset). -/
structure Proc where
  issue : Nat
  kind  : String
  cmd   : String
  args  : List String
  env   : List (String × Option String)

/-- What a verb asks the handler to do. A refusal (`refusal = some r`, the reply that is worded as one) asks for nothing. -/
structure Plan where
  reply   : Chief.Reply
  refusal : Option Chief.Reply := none
  sync  : Option Chief.State := none
  save  : Option Records.Item := none
  inbox : Option (Nat × String) := none
  start : Option Proc := none

/-- Did the verb work? -/
def Plan.ok (p : Plan) : Bool := p.refusal.isNone

/-- What the handler read from the world: where the chief lives, how a steward is started, the record of the ask. -/
structure Ctx where
  dir         : String
  repo        : String
  project     : Nat
  stewardCmd  : String
  validateCmd : Option String
  item        : Option Records.Item

/-- A member starts with no role, fleet, journal, project, request or depth of the chief's own. -/
def unsetEnv : List (String × Option String) :=
  [("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none), ("LUNG_DEPTH", none)]

/-- The steward for ask `n`: commissioned from the record, one level down. -/
def stewardProc (x : Ctx) (n : Nat) (i : Records.Item) : Proc :=
  { issue := n, kind := "steward", cmd := x.stewardCmd, args := [ChiefSay.commission n i.title i.intent i.doneWhen],
    env := unsetEnv ++ [("LUNG_ROLE", some "steward"), ("LUNG_DEPTH", some (toString RoleGuard.chiefChildDepth)), ("LUNG_PROJECT", some (toString x.project)),
      ("LUNG_REQUEST", some (toString n)), ("LUNG_FLEET_DIR", some (x.dir ++ "/stewards/" ++ toString n)),
      ("LUNG_JOURNAL", some (x.dir ++ "/steward-" ++ toString n ++ ".journal")), ("LUNG_INBOX", some (x.dir ++ "/inbox/" ++ toString n))] }

/-- The validator for ask `n`: it judges the ask's Done when, and the branch `ref` when the work is delivered and not yet landed. -/
def validatorProc (x : Ctx) (n : Nat) (i : Records.Item) (ref : String) : Proc :=
  { issue := n, kind := "validator", cmd := x.validateCmd.getD (x.repo ++ "/scripts/validate_repo"),
    args := if ref.isEmpty then [i.doneWhen] else [i.doneWhen, ref], env := unsetEnv }

def refuse (r : Chief.Reply) : Plan := { reply := r, refusal := some r }

/-- The verbs that have a plan. -/
def Call.planned : Call → Bool
  | .startSteward _ | .steer _ _ | .verify _ _ _ => true
  | _ => false

/-- **The plan of a verb** (`none` for the verbs the handler still performs itself). -/
def plan (st : Chief.State) (x : Ctx) : Call → Option Plan
  | c@(.startSteward n) =>
    let out := Chief.verb st (c.verb ⟨none, false⟩)
    some (match out.reply, x.item with
      | .started _ _, some i => { reply := out.reply, sync := some out.state, start := some (stewardProc x n i) }
      | .started _ _, none => refuse (.notInRecord n)
      | r, _ => refuse r)
  | c@(.steer n m) =>
    let out := Chief.verb st (c.verb ⟨none, false⟩)
    some (match out.reply with
      | .steerQueued _ => { reply := out.reply, inbox := some (n, m) }
      | r => refuse r)
  | c@(.verify n ref pr) =>
    let out := Chief.verb st (c.verb ⟨none, false⟩)
    some (match out.reply, x.item with
      | .validating _, some i => { reply := out.reply, save := some { i with ref, pr }, start := some (validatorProc x n i ref) }
      | .validating _, none => refuse (.notInRecord n)
      | r, _ => refuse r)
  | _ => none

theorem plan_isSome (st : Chief.State) (x : Ctx) (c : Call) : (plan st x c).isSome = Call.planned c := by
  cases c <;> simp [plan, Call.planned]

/-- **A plan that works carries the proved verb's reply.** -/
theorem plan_ok_reply (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : p.ok = true) :
    p.reply = (Chief.verb st (c.verb ⟨none, false⟩)).reply := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok]

/-- **A refusal is the machine's reply**, or `notInRecord` when the record the verb needs is missing. -/
theorem plan_refused_reply (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : p.ok = false) :
    p.reply = (Chief.verb st (c.verb ⟨none, false⟩)).reply ∨ (x.item = none ∧ ∃ n, c.issue = some n ∧ p.reply = .notInRecord n) := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok, Call.issue]

/-- **A refusal asks for nothing.** -/
theorem plan_refused_inert (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : p.ok = false) :
    p.sync = none ∧ p.save = none ∧ p.inbox = none ∧ p.start = none := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok]

/-- **What works is a success of the machine** (so the handler words it with the confirmations, never a refusal). -/
theorem plan_ok_success (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : p.ok = true) :
    Refusal.chiefIsOk p.reply = true := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok, Refusal.chiefIsOk]

/-- **The state written back is the state the machine reached.** -/
theorem plan_sync_state (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (s : Chief.State) (h : plan st x c = some p) (hs : p.sync = some s) :
    s = (Chief.verb st (c.verb ⟨none, false⟩)).state := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse]

theorem verb_started_acts (s : Chief.State) (n a b : Nat) (h : (Chief.verb s (.startSteward n)).reply = .started a b) :
    (Chief.verb s (.startSteward n)).acts = [.startSteward n] := by
  revert h
  simp only [Chief.verb]
  repeat' split
  all_goals simp_all

theorem verb_validating_acts (s : Chief.State) (n a : Nat) (h : (Chief.verb s (.verify n)).reply = .validating a) :
    (Chief.verb s (.verify n)).acts = [.startValidator n] := by
  revert h
  simp only [Chief.verb]
  repeat' split
  all_goals simp_all

theorem verb_steer_issue (s : Chief.State) (n a : Nat) (m : Bool) (h : (Chief.verb s (.steer n m)).reply = .steerQueued a) : a = n := by
  revert h
  simp only [Chief.verb]
  repeat' split
  all_goals simp_all

/-- **A process is started only for the act the machine returned**: a steward for `startSteward`, a validator for `startValidator`, each for the ask the call names. -/
theorem start_is_act (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (pr : Proc) (h : plan st x c = some p) (hs : p.start = some pr) :
    ∃ n, c.issue = some n ∧ pr.issue = n ∧
      ((pr.kind = "steward" ∧ (Chief.verb st (c.verb ⟨none, false⟩)).acts = [.startSteward n]) ∨
       (pr.kind = "validator" ∧ (Chief.verb st (c.verb ⟨none, false⟩)).acts = [.startValidator n])) := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;>
    simp_all [refuse, validatorProc, stewardProc, Call.issue, Call.verb] <;> (try subst_vars) <;> simp <;>
    first | exact verb_started_acts _ _ _ _ ‹_› | exact verb_validating_acts _ _ _ ‹_›

/-- **A message is queued only when the reply says it was queued**, and it is the message the call carried. -/
theorem inbox_only_when_queued (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (n : Nat) (m : String) (h : plan st x c = some p)
    (hi : p.inbox = some (n, m)) : c = .steer n m ∧ p.reply = .steerQueued n := by
  cases c <;> simp only [plan, Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Call.verb] <;> exact verb_steer_issue _ _ _ _ ‹_›

end LungSpec.ChiefPlan
