module

/-!
`USER_STORIES.md` §3.4.1: “Show ownership and disposition for each resource,
report failed cleanup”. Narrow slice: one synchronous guest command, not a
whole Python strike. `impl/Lung/guest.py` `sh` currently waits for captured
output; `PyStrike.closeM` forgets the guest after `killAndWait`, whose IO
adapter catches both errors. Neither is proof of descendant retirement.

Port assumption: all observations concern the same non-reused command scope.
`empty` certifies no remaining owned processes and closed admission to the scope;
`transferred` requires an authorized recipient acknowledgement for every
remaining process, not a launch request. A transfer must also detach the
recipient's writers from command capture. Buffered output may still remain. The adapter
must monitor exit independently of pipe reads. This model does not prove OS
observations, eventual progress, or the success of external effects.
-/
@[expose] public section
namespace LungSpec.CommandSettlement

/-- incubating: candidate vbm-process. A wait error is not an exit status. -/
inductive Leader where
  | running | exited (status : UInt32) | unknown
  deriving DecidableEq

inductive Scope where
  | owned | empty | transferred | unknown
  deriving DecidableEq

inductive Output where
  | openPipes | drained | incomplete
  deriving DecidableEq

/-- A cancellation request is not evidence that termination took effect. -/
inductive Action where
  | monitor | retireOwned | reconcile | drain | reportIncomplete | complete (status : UInt32)
  deriving DecidableEq

/-- §3.4.1: an exited leader with a surviving pipe writer must not wait on
EOF before retiring that writer. Never target unknown or transferred owners.
`complete` reports the observed exit, including failure, not task success. -/
def next (leader : Leader) (scope : Scope) (output : Output) (cancel : Bool) : Action :=
  match scope, leader with
  | .unknown, _ | _, .unknown => .reconcile
  | .owned, .running => if cancel then .retireOwned else .monitor
  | .owned, .exited _ => .retireOwned
  | _, .running => .reconcile
  | _, .exited status => match output with
    | .openPipes => .drain
    | .incomplete => .reportIncomplete
    | .drained => .complete status

/-- §3.4.1: exit alone, EOF alone and cancellation alone cannot settle a command. -/
theorem complete_iff (l s o c status) :
    next l s o c = .complete status ↔
    l = .exited status ∧ (s = .empty ∨ s = .transferred) ∧ o = .drained := by
  cases l <;> cases s <;> cases o <;> cases c <;> simp [next]

/-- §3.4.1: no retirement on uncertain ownership or after acknowledged handoff. -/
theorem retire_only_owned (l s o c) (h : next l s o c = .retireOwned) : s = .owned := by
  cases l <;> cases s <;> cases o <;> simp_all [next]

/-- Counterexample to waiting for EOF first: the exited shell's orphan holds stderr. -/
example : next (.exited 1) .owned .openPipes false = .retireOwned := rfl
example : next .running .owned .openPipes true = .retireOwned := rfl
example : next (.exited 0) .empty .drained false = .complete 0 := rfl
example : next (.exited 1) .transferred .drained false = .complete 1 := rfl
example : next .unknown .empty .drained true = .reconcile := rfl

end LungSpec.CommandSettlement
end
