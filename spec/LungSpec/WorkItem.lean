import LungSpec.Actor
/-! # Work-item lifecycle (docs/plan.md S5-19)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

The typed protocol between a parent and the child it commissioned. Terminal states are absorbing; a
child waiting on its parent (needs a decision, paused, out of budget) leaves that state only by a
parent event; and every live item can always be failed, so nothing is stuck forever. Locked specification.
-/
namespace LungSpec

inductive WStatus where
  | commissioned | working | blocked | needsDecision | paused | budgetLimited
  | failed | succeeded
  deriving DecidableEq, Repr

inductive WEvent where
  | start | block | askDecision | exhaust | fail | succeed      -- from the child
  | decide | pause | resume | topUp                              -- from the parent
  deriving DecidableEq, Repr

def WEvent.fromParent : WEvent → Bool
  | .decide | .pause | .resume | .topUp => true
  | _ => false

def WStatus.terminal : WStatus → Bool
  | .failed | .succeeded => true
  | _ => false

/-- The legal transitions; `none` is an illegal event (the item is left unchanged). -/
def wnext : WStatus → WEvent → Option WStatus
  | .commissioned, .start => some .working
  | .commissioned, .fail => some .failed
  | .working, .block => some .blocked
  | .working, .askDecision => some .needsDecision
  | .working, .pause => some .paused
  | .working, .exhaust => some .budgetLimited
  | .working, .fail => some .failed
  | .working, .succeed => some .succeeded
  | .blocked, .resume => some .working
  | .blocked, .fail => some .failed
  | .needsDecision, .decide => some .working
  | .needsDecision, .fail => some .failed
  | .paused, .resume => some .working
  | .paused, .fail => some .failed
  | .budgetLimited, .topUp => some .working
  | .budgetLimited, .fail => some .failed
  | _, _ => none

/-- Total step: an illegal event changes nothing. -/
def wstep (s : WStatus) (e : WEvent) : WStatus := (wnext s e).getD s

/-- Terminal states are absorbing. -/
theorem wterminal_absorbing (s : WStatus) (h : s.terminal = true) (e : WEvent) : wnext s e = none := by
  cases s <;> simp [WStatus.terminal] at h <;> cases e <;> rfl

theorem wstep_terminal (s : WStatus) (h : s.terminal = true) (e : WEvent) : wstep s e = s := by
  simp [wstep, wterminal_absorbing s h e]

/-- Success is only ever reached from working. -/
theorem succeed_only_from_working (s s' : WStatus) (e : WEvent) (h : wnext s e = some s')
    (hs : s' = .succeeded) : s = .working := by
  subst hs; cases s <;> cases e <;> simp [wnext] at h ⊢

/-- A waiting child resumes only by a parent event. -/
theorem waiting_needs_parent (s : WStatus) (e : WEvent)
    (hw : s = .needsDecision ∨ s = .paused ∨ s = .budgetLimited ∨ s = .blocked)
    (h : wnext s e = some .working) : e.fromParent = true := by
  rcases hw with rfl | rfl | rfl | rfl <;> cases e <;> simp [wnext, WEvent.fromParent] at h ⊢

/-- A live item can always be failed: nothing is stuck forever. -/
theorem fail_always_possible (s : WStatus) (h : s.terminal = false) : wnext s .fail ≠ none := by
  cases s <;> simp [WStatus.terminal, wnext] at h ⊢

/-- A new item starts commissioned and is not terminal. -/
theorem commissioned_live : WStatus.commissioned.terminal = false := rfl

end LungSpec
