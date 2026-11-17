import LungSpec.Outcome
import LungSpec.Spend
import LungSpec.System
/-! # LungSpec.InterpRun: what the interpreter's loop decides after a model call, as pure functions (decision 0043, slice: `Lung.Interp`)

`Lung.Interp.drive` and `moneyStep` performed the machine's actions and also decided inside: whether the events a model call produced end in a priced reply, which
step of the money's plan stops the run, whether the call's events are one reply that may be given the reminder, and what the call's events become once the reminder is
(or is not) stored; `readTree` branched on the exit code of `git status`. All of that is here, as total functions of typed data; the interpreter reads the world (the
journal, the store, `git`) and performs, and decides nothing.

* **Priced** (`priced`): a call's usage and reported cost are priced only when its last event is a reply; a typed provider failure (or no event) prices nothing
  (`priced_reply`, `priced_failed`, `priced_nil`).
* **Stopped** (`stopOf`): the plan's step stops the run exactly when it is `stop r`, and gives that `r` (`stopOf_stop`, `stopOf_continue`, `stopOf_ask`, `stopOf_extend`, `stopOf_eq_some`).
* **The reminder** (`reminderAsk`, `callProduced`): a reminder is asked for exactly when the call produced ONE reply (`reminderAsk_reply`, `reminderAsk_failed`,
  `reminderAsk_nil`, `reminderAsk_two`), and the call's events become the machine's inputs with nothing before them unless a reminder is stored
  (`callProduced_none`, `callProduced_unasked`), and the reminder, when stored, goes ahead of the reply (`callProduced_reminder`).
* **The work tree** (`treeOf`): the porcelain text only when `git` succeeded (`treeOf_ok`, `treeOf_failed`).

Not proved: that the interpreter calls these in this order, and `git` itself. `scripts/test_core.sh`, `test_core_gate.sh`, `test_core_steer.sh` and `test_core_recover.sh` run the
interpreter at the process boundary. -/
namespace LungSpec.InterpRun
open LungSpec LungSpec.System

/-! ## The money after a call -/

/-- The usage and the reported cost of a call, when there is a reply to price: the LAST event of the call is a reply. A call that got no reply (a typed provider failure)
spends nothing new, so nothing is priced. -/
def priced {α β : Type} (evs : List SEvent) (usage : α) (reported : β) : Option (α × β) :=
  match evs.getLast? with
  | some (.llmReply _ _ _ _) => some (usage, reported)
  | _ => none

theorem priced_reply {α β : Type} (pre : List SEvent) (t : Payload) (u : Nat) (cs : List ToolCall) (tr : Bool) (usage : α) (reported : β) :
    priced (pre ++ [.llmReply t u cs tr]) usage reported = some (usage, reported) := by
  simp [priced, List.getLast?_append]

theorem priced_failed {α β : Type} (pre : List SEvent) (f : ProviderFailure) (usage : α) (reported : β) :
    priced (pre ++ [.llmFailed f]) usage reported = none := by
  simp [priced, List.getLast?_append]

theorem priced_nil {α β : Type} (usage : α) (reported : β) : priced [] usage reported = none := rfl

/-- The reason a plan's step stops the run, if it does. -/
def stopOf : Spend.Step → Option Spend.StopReason
  | .stop r => some r
  | _ => none

theorem stopOf_stop (r : Spend.StopReason) : stopOf (.stop r) = some r := rfl
theorem stopOf_continue : stopOf .continue = none := rfl
theorem stopOf_ask : stopOf .ask = none := rfl
theorem stopOf_extend : stopOf .extend = none := rfl

/-- **The run stops exactly when the step is a stop, for the reason it names.** -/
theorem stopOf_eq_some (s : Spend.Step) (r : Spend.StopReason) : stopOf s = some r ↔ s = .stop r := by
  cases s <;> simp [stopOf]

/-- Non-vacuity: a fuse stops the run and a continue does not. -/
example : stopOf (.stop .fuse) = some .fuse ∧ stopOf .continue = none := ⟨rfl, rfl⟩

/-! ## The reminder -/

/-- A reminder may be asked for only when the call produced exactly ONE event and it is a reply: the event with its tool calls and whether it was cut off. -/
def reminderAsk : List SEvent → Option (SEvent × List ToolCall × Bool)
  | [.llmReply t u cs tr] => some (.llmReply t u cs tr, cs, tr)
  | _ => none

theorem reminderAsk_reply (t : Payload) (u : Nat) (cs : List ToolCall) (tr : Bool) :
    reminderAsk [.llmReply t u cs tr] = some (.llmReply t u cs tr, cs, tr) := rfl

theorem reminderAsk_failed (f : ProviderFailure) : reminderAsk [.llmFailed f] = none := rfl

theorem reminderAsk_nil : reminderAsk [] = none := rfl

theorem reminderAsk_two (a b : SEvent) (rest : List SEvent) : reminderAsk (a :: b :: rest) = none := by
  cases a <;> cases rest <;> rfl

/-- What a call's events become as the machine's inputs (none carries a journal id): with a stored reminder the reminder goes ahead of the one reply
(`Outcome.reminderEvents`); in every other case the events are passed on as they came. -/
def callProduced (parent : ActorId) (rem : Option Payload) (evs : List SEvent) : List (SEvent × Option String) :=
  match reminderAsk evs with
  | some (ev, _, _) => (Outcome.reminderEvents parent rem ev).map (·, none)
  | none => evs.map (·, none)

/-- **Nothing stored, nothing added**: with no reminder the events pass on exactly as they came. -/
theorem callProduced_none (parent : ActorId) (evs : List SEvent) : callProduced parent none evs = evs.map (·, none) := by
  rcases evs with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rfl
  · cases a <;> simp [callProduced, reminderAsk, Outcome.reminderEvents]
  · cases a <;> cases r <;> simp [callProduced, reminderAsk]

/-- A call that was not one reply passes on as it came, whatever was stored. -/
theorem callProduced_unasked (parent : ActorId) (rem : Option Payload) (evs : List SEvent) (h : reminderAsk evs = none) :
    callProduced parent rem evs = evs.map (·, none) := by
  simp [callProduced, h]

/-- **A stored reminder goes ahead of the reply**, as a delivery from the owner to the agent. -/
theorem callProduced_reminder (parent : ActorId) (h n : Nat) (t : Payload) (u : Nat) (cs : List ToolCall) (tr : Bool) :
    callProduced parent (some (.ref h n)) [.llmReply t u cs tr]
      = [(.deliver .owner ⟨parent, .ref h n⟩, none), (.llmReply t u cs tr, none)] := rfl

/-! ## The work tree -/

/-- What `git status --porcelain` printed, when `git` exited with success (`none`: it failed). -/
def treeOf (code : UInt32) (out : String) : Option String := if code = 0 then some out else none

theorem treeOf_ok (out : String) : treeOf 0 out = some out := by simp [treeOf]

theorem treeOf_failed (code : UInt32) (out : String) (h : code ≠ 0) : treeOf code out = none := by simp [treeOf, h]

/-- Non-vacuity: a failing `git` (exit 128) gives nothing, and the hypothesis `code ≠ 0` holds there. -/
example : treeOf 128 "x" = none := treeOf_failed 128 "x" (by decide)

end LungSpec.InterpRun
