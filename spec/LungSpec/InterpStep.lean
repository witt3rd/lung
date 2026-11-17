import LungSpec.InterpRun
/-! # LungSpec.InterpStep: what the interpreter's loop decides between two effects of one model call, as pure functions (decision 0043, slice: `Lung.Interp.drive`, second pass)

`Lung.Interp.drive` branched on a Bool inside the loop (`if stopped then pure () else ...`): whether the rest of a model call (the reminder and the events it produces) is
performed once the money's plan has been consulted. That choice is here, as total functions of typed data; the interpreter performs the effects and asks.

* **Goes on** (`goesOn`): the rest of a call is performed exactly when the money did not stop the run (`goesOn_stopped`, `goesOn_free`, `goesOn_iff`).
* **Reported** (`reportedOf`): the typed fact that the run has ended is exactly that a report exists (`reportedOf_none`, `reportedOf_some`).

Not proved: that the interpreter asks these in this order. `scripts/test_core.sh`, `test_core_gate.sh`, `test_core_steer.sh` and `test_core_recover.sh` run the interpreter at the process boundary. -/
namespace LungSpec.InterpStep

/-- The rest of a model call (the one reminder, the events the call becomes) is performed exactly when the run was not stopped by its money. -/
def goesOn (stopped : Bool) : Bool := !stopped

theorem goesOn_stopped : goesOn true = false := rfl

theorem goesOn_free : goesOn false = true := rfl

/-- **The call goes on exactly when the run was not stopped.** -/
theorem goesOn_iff (stopped : Bool) : goesOn stopped = true ↔ stopped = false := by
  cases stopped <;> simp [goesOn]

/-- Non-vacuity: both answers occur. -/
example : goesOn false = true ∧ goesOn true = false := ⟨rfl, rfl⟩

/-- The run has ended exactly when a report exists (`HostDrive.firstReport`'s typed fact, read from the report cell). -/
def reportedOf {α : Type} (r : Option α) : Bool := r.isSome

theorem reportedOf_none {α : Type} : reportedOf (none : Option α) = false := rfl

theorem reportedOf_some {α : Type} (a : α) : reportedOf (some a) = true := rfl

/-- Non-vacuity: a report that exists is a run that ended. -/
example : reportedOf (some "done") = true := reportedOf_some "done"

end LungSpec.InterpStep
