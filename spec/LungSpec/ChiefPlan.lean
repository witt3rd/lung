import LungSpec.MemberPlan
import LungSpec.ChiefCalls
import LungSpec.ChiefSay
import LungSpec.RoleGuard
import LungSpec.Records
import LungSpec.ChiefLanded
import LungSpec.Projection
import LungSpec.ChiefShow
/-! # What a chief verb does, as a record (decision 0007, the plan-record design: `Chief.call` becomes one interpreter)

`Chief.call` (`impl/Lung/Chief.lean`) ran `LungSpec.Chief.verb`, then took the reply apart with a `match` per verb (`.started _ _ => ...`, `| other => refuse`) to
decide which effects to perform; the compiler lifted each such `match` into a function of its own and the handler carried the code of all of them. Here
the verb's **plan** is data: the reply, whether it worked, and the effects it asks for, each as a field (the state to write back, the record to save, the
message to queue, the process to start, the decision to post, the note to write, the listing to show). The handler is one interpreter over those fields and takes no reply apart.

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
open LungSpec.MemberPlan (Proc)
/-- The notes a plan writes, and so the core plan's fourth parameter. -/
abbrev Prio : Type := Notice

/-- The fleet's plan: the core's generic `MemberPlan.Plan` over the chief's own reply, state and records. -/
abbrev Plan : Type := MemberPlan.Plan Chief.Reply Chief.State Records.Item Prio

/-! ### The process and the plan (the core's records, unchanged: `LungSpec.MemberPlan`)

A `Proc` names no fleet: which member, its command line and environment. A `Plan` says what a verb asks the handler to do; a refusal (`refusal = some r`, the reply that is
worded as one) asks for nothing. Both moved here from `ChiefPlan` so that the spawn boundary (`LungSpec.OffGate`) is core; the fleet's plan is `MemberPlan.Plan Chief.Reply`. -/

/-- Did the verb work? -/
def Plan.ok (p : MemberPlan.Plan Chief.Reply Chief.State Records.Item Notice) : Bool := p.refusal.isNone

/-- What the handler read from the world: where the chief lives, how a steward is started, the record of the ask, the ledger's ask (title, Intent, Done when) and the
proof of landing (`ChiefLanded`) for the verbs that take them. -/
structure Ctx where
  dir         : String
  repo        : String
  project     : Nat
  stewardCmd  : String
  validateCmd : String   -- the project's validator command, read from the world
  item        : Option Records.Item
  ask         : Option (String × String × String) := none
  asks        : List ChiefShow.AskLine := []
  items       : List Records.Item := []
  landed      : Bool := false

/-- What the machine is told of the world. -/
def Ctx.world (x : Ctx) : ChiefCalls.World := { ask := x.ask.map fun a => (a.2.1, a.2.2), landed := x.landed }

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
  { issue := n, kind := "validator", cmd := x.validateCmd,
    args := if ref.isEmpty then [i.doneWhen] else [i.doneWhen, ref], env := unsetEnv }

def refuse (r : Chief.Reply) : Plan := { reply := r, refusal := some r }

/-- The verbs that have a plan. -/
def Call.planned : Call → Bool
  | .startSteward _ | .steer _ _ | .verify _ _ _ | .take _ | .askPrincipal _ _ _ _ | .close _ | .listAsks | .listItems | .read _ => true

/-- The verbs that read the ledger's asks. -/
def Call.needsAsk : Call → Bool
  | .take _ | .listAsks => true
  | _ => false

/-- The verbs that need the proof of landing. -/
def Call.needsLanded : Call → Bool
  | .close _ => true
  | _ => false

/-- What is needed to know the work landed, from the record of the ask. -/
def landedNeed (item : Option Records.Item) : ChiefLanded.Need :=
  ChiefLanded.need (item.map (·.stage)) ((item.map (·.pr)).getD "") ((item.map (·.ref)).getD "")

/-- The pull request to ask `gh` about, when the proof needs it. -/
def ghTarget (item : Option Records.Item) : Option String :=
  match landedNeed item with
  | .prState => item.map (·.pr)
  | .settled _ => none

/-- **The plan of a verb** (`none` for a verb that has none: today every verb has one, `plan_isSome`). -/
def plan (st : Chief.State) (x : Ctx) : Call → Option Plan
  | c@(.startSteward n) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply, x.item with
      | .started _ _, some i => { reply := out.reply, sync := some out.state, start := some (stewardProc x n i) }
      | .started _ _, none => refuse (.notInRecord n)
      | r, _ => refuse r)
  | c@(.steer n m) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply with
      | .steerQueued _ => { reply := out.reply, inbox := some (n, m) }
      | r => refuse r)
  | c@(.verify n ref pr) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply, x.item with
      | .validating _, some i => { reply := out.reply, save := some { i with ref, pr }, start := some (validatorProc x n i ref) }
      | .validating _, none => refuse (.notInRecord n)
      | r, _ => refuse r)
  | c@(.take n) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply, x.ask with
      | .taken _, some a => { reply := out.reply, save := some { issue := n, title := a.1, intent := a.2.1, doneWhen := a.2.2, stage := ((out.state.find n).map (·.task.stage)).getD .assigned } }
      | r, _ => refuse r)
  | c@(.askPrincipal n q o r) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply, x.item with
      | .held _ k, some i =>
        let text := ChiefSay.holdText n q o r i.pr
        -- the record saved is the one the step reached (the stage, the steward), with the hold on it
        let i' := (Projection.chiefSync [i] out.state).headD i
        { reply := out.reply, sync := some out.state, save := some { i' with holdKey := k, holdText := text }, decision := some (n, k, text) }
      | .held _ _, none => refuse (.notInRecord n)
      | r, _ => refuse r)
  | c@(.close n) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply with
      | .closed _ => { reply := out.reply, sync := some out.state, note := some (Notice.review, n, ChiefSay.closedNote ((x.item.map (·.verdict)).getD "")) }
      | r => refuse r)
  | c@(.listAsks) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply with
      | .listed => { reply := out.reply, shown := some (ChiefShow.listAsks x.asks x.items) }
      | r => refuse r)
  | c@(.listItems) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply with
      | .listed => { reply := out.reply, shown := some (ChiefShow.listItems x.items) }
      | r => refuse r)
  | c@(.read n) =>
    let out := Chief.verb st (c.verb x.world)
    some (match out.reply, x.item with
      | .shown _, some i => { reply := out.reply, shown := some (ChiefShow.readItem i) }
      | .shown _, none => refuse (.notInRecord n)
      | r, _ => refuse r)

theorem plan_isSome (st : Chief.State) (x : Ctx) (c : Call) : (plan st x c).isSome = Call.planned c := by
  cases c <;> simp [plan, Call.planned]

/-- **A plan that works carries the proved verb's reply.** -/
theorem plan_ok_reply (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : Plan.ok p = true) :
    p.reply = (Chief.verb st (c.verb x.world)).reply := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok]

/-- **A refusal is the machine's reply**, or `notInRecord` when the record the verb needs is missing. -/
theorem plan_refused_reply (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : Plan.ok p = false) :
    p.reply = (Chief.verb st (c.verb x.world)).reply ∨ (x.item = none ∧ ∃ n, c.issue = some n ∧ p.reply = .notInRecord n) := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok, Call.issue]

/-- **A refusal asks for nothing.** -/
theorem plan_refused_inert (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : Plan.ok p = false) :
    p.sync = none ∧ p.save = none ∧ p.inbox = none ∧ p.start = none ∧ p.decision = none ∧ p.note = none ∧ p.shown = none := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok]

/-- **What works is a success of the machine** (so the handler words it with the confirmations, never a refusal). -/
theorem plan_ok_success (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (h : plan st x c = some p) (hok : Plan.ok p = true) :
    Refusal.chiefIsOk p.reply = true := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok, Refusal.chiefIsOk]

/-- **The state written back is the state the machine reached.** -/
theorem plan_sync_state (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (s : Chief.State) (h : plan st x c = some p) (hs : p.sync = some s) :
    s = (Chief.verb st (c.verb x.world)).state := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse]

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
      ((pr.kind = "steward" ∧ (Chief.verb st (c.verb x.world)).acts = [.startSteward n]) ∨
       (pr.kind = "validator" ∧ (Chief.verb st (c.verb x.world)).acts = [.startValidator n])) := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;>
    simp_all [refuse, validatorProc, stewardProc, Call.issue, Call.verb] <;> (try subst_vars) <;> simp <;>
    first | exact verb_started_acts _ _ _ _ ‹_› | exact verb_validating_acts _ _ _ ‹_›

/-- **A message is queued only when the reply says it was queued**, and it is the message the call carried. -/
theorem inbox_only_when_queued (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (n : Nat) (m : String) (h : plan st x c = some p)
    (hi : p.inbox = some (n, m)) : c = .steer n m ∧ p.reply = .steerQueued n := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Call.verb] <;> exact verb_steer_issue _ _ _ _ ‹_›

theorem verb_held_issue (s : Chief.State) (n m k : Nat) (q : Bool) (h : (Chief.verb s (.askPrincipal n q)).reply = .held m k) : m = n := by
  revert h
  simp only [Chief.verb]
  repeat' split
  all_goals simp_all

theorem verb_closed_issue (s : Chief.State) (n m : Nat) (l : Bool) (h : (Chief.verb s (.close n l)).reply = .closed m) : m = n := by
  revert h
  simp only [Chief.verb]
  repeat' split
  all_goals simp_all

theorem verb_taken_issue (s : Chief.State) (n m : Nat) (a b c : Bool) (h : (Chief.verb s (.take n a b c)).reply = .taken m) : m = n := by
  revert h
  simp only [Chief.verb]
  repeat' split
  all_goals simp_all

/-- **A decision is posted only for the hold the machine made**: with the key it gave, the words the call carried, and the ask's pull request. -/
theorem decision_only_when_held (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (n k : Nat) (t : String) (h : plan st x c = some p)
    (hd : p.decision = some (n, k, t)) : p.reply = .held n k ∧ ∃ q o r i, c = .askPrincipal n q o r ∧ x.item = some i ∧ t = ChiefSay.holdText n q o r i.pr := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Call.verb]
  all_goals refine ⟨verb_held_issue _ _ _ _ _ ‹_›, _, _, _, ⟨rfl, rfl, rfl⟩, ?_⟩
  all_goals obtain ⟨rfl, rfl, ht⟩ := hd
  all_goals exact ht.symm

/-- **A note is written only for a close the machine made**, and it is the review notice for that ask. -/
theorem note_only_when_closed (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (k : Notice) (n : Nat) (t : String) (h : plan st x c = some p)
    (hn : p.note = some (k, n, t)) : p.reply = .closed n ∧ k = .review ∧ c = .close n := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Call.verb]
  all_goals exact verb_closed_issue _ _ _ _ ‹_›

/-- **A close is made only with proof of landing** (`Chief.close_needs_landed` through the plan): the record holds the ask failed, or verified with the proof given. -/
theorem plan_close_landed (st : Chief.State) (x : Ctx) (n : Nat) (p : Plan) (h : plan st x (.close n) = some p) (hok : Plan.ok p = true) :
    ∃ it ∈ st.items, it.issue = n ∧ (it.task.stage = .failed ∨ (it.task.stage = .done ∧ x.landed = true)) := by
  simp only [plan, Call.verb, Option.some.injEq] at h
  split at h
  · rename_i m hrep
    have hm := verb_closed_issue st n m _ hrep
    subst hm
    cases hv : Chief.verb st (.close m x.world.landed) with
    | mk s' r' a' =>
      rw [hv] at hrep
      simp only at hrep
      subst hrep
      exact Chief.close_needs_landed st m x.world.landed s' a' hv
  · subst h; simp [Plan.ok, refuse] at hok

/-- **A record is saved for a take only from the ledger's ask**, with the ask's own text, once the machine took it. -/
theorem take_save_from_ask (st : Chief.State) (x : Ctx) (n : Nat) (p : Plan) (i : Records.Item) (h : plan st x (.take n) = some p) (hs : p.save = some i) :
    p.reply = .taken n ∧ x.ask = some (i.title, i.intent, i.doneWhen) ∧ i.issue = n := by
  simp only [plan, Option.some.injEq] at h
  revert h
  split
  · rename_i m a hrep hask
    intro h
    subst h
    simp only [Option.some.injEq] at hs
    subst hs
    have hm := verb_taken_issue st n _ _ _ _ hrep
    subst hm
    simp_all [Call.verb]
  · intro h; subst h; simp_all [refuse]

/-- **A listing is shown only for a listing the machine allowed**, and it is the spec's own words over what the handler read (`ChiefShow`). -/
theorem shown_is_spec (st : Chief.State) (x : Ctx) (c : Call) (p : Plan) (t : String) (h : plan st x c = some p) (hs : p.shown = some t) :
    Plan.ok p = true ∧ ((c = .listAsks ∧ t = ChiefShow.listAsks x.asks x.items) ∨ (c = .listItems ∧ t = ChiefShow.listItems x.items) ∨
      ∃ n i, c = .read n ∧ x.item = some i ∧ t = ChiefShow.readItem i) := by
  cases c <;> simp only [plan, Option.some.injEq] at h <;> (try split at h) <;> (try subst h) <;> simp_all [refuse, Plan.ok]

end LungSpec.ChiefPlan
