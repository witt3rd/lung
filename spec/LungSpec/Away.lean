import LungSpec.System
/-! # Away state (rung-fleet `away-state-is-a-record-fact`; decision 0007 addendum A.7)

Whether the principal is watching is a fact in the chief's own record (the last `away` record of its queue journal), so it survives a restart and is not a
flag in a process. While the principal is away the chief surfaces only what needs them: a decision to make, work ready for review, a failure, a missing
credential. Progress is kept (the record has it) but not pushed. -/
namespace LungSpec

inductive Notice where
  | decision | review | failure | credential | progress | info
  deriving DecidableEq, Repr

/-- What needs the principal even when they are away. -/
def Notice.urgent : Notice → Bool
  | .decision | .review | .failure | .credential => true
  | .progress | .info => false

/-- Is this notice pushed to the principal? -/
def surfaced (away : Bool) (n : Notice) : Bool := !away || n.urgent

/-- The away state a record yields: the last `away` record wins; with none, the principal is present. -/
def awayOf (records : List Bool) : Bool := records.getLastD false

theorem present_surfaces_all (n : Notice) : surfaced false n = true := rfl

theorem urgent_always_surfaced (away : Bool) (n : Notice) (h : n.urgent = true) : surfaced away n = true := by
  simp [surfaced, h]

/-- **Away surfaces only what needs the principal.** -/
theorem away_surfaces_only_urgent (n : Notice) (h : surfaced true n = true) : n.urgent = true := by
  simpa [surfaced] using h

theorem away_silences_progress : surfaced true .progress = false := rfl

/-- The state is the last record: setting it is final until the next record, and no other record changes it. -/
theorem awayOf_last (rs : List Bool) (b : Bool) : awayOf (rs ++ [b]) = b := by simp [awayOf]

/-- A record that sets the state to what it already is leaves it as it was (so recording a change only when it differs loses nothing). -/
theorem awayOf_same (rs : List Bool) (b : Bool) (h : awayOf rs = b) : awayOf (rs ++ [b]) = awayOf rs := by
  rw [awayOf_last, h]

end LungSpec
