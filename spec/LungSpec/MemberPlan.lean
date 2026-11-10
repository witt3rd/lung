import LungSpec.JsonRead
/-! # A member's plan: the generic records through which a verb asks for processes

Generic, for every agent core: a `Proc` (which member, its command line, its environment) and a `Plan` (the reply a verb gave, and the effects it asks for: the state to
write back, the record to save, the message to queue, the process to start, the decision to post, the note to write, the listing to show). `Plan` names none of a
fleet's own types: the reply, the state, the record and the priority of a note are its parameters, so the record says nothing of which fleet it is.

Moved from `LungSpec.ChiefPlan` with every field unchanged (a `Proc` already named no fleet; a `Plan` is now generic in its reply, state, record and note priority), so that
`LungSpec.OffGate` is core: the chief's fleet instantiation is `ChiefPlan.Plan`. -/
open Lean

namespace LungSpec.MemberPlan

/-- A process to start: which member, which kind of member, its command line and environment (`none`: unset). -/
structure Proc where
  issue : Nat
  kind  : String
  cmd   : String
  args  : List String
  env   : List (String × Option String)

/-- What a verb asks the handler to do. A refusal (a `refusal` field that is `some`) asks for nothing. -/
structure Plan (Reply State Rec Prio : Type) where
  reply   : Reply
  refusal : Option Reply := none
  sync  : Option State := none
  save  : Option Rec := none
  inbox : Option (Nat × String) := none
  start : Option Proc := none
  decision : Option (Nat × Nat × String) := none
  note  : Option (Prio × Nat × String) := none
  shown : Option String := none

end LungSpec.MemberPlan
