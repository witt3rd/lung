import LungSpec.Actor
/-! # Continuation ladder and bounded autonomy (docs/plan.md S6)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

What an agent does when its turn would end. The ladder is ordered: a steer beats a follow-up beats an open
goal beats autonomous continuation, and the autonomous rung is bounded. An agent cannot finish while
descendants are unsettled (structured concurrency) or while a verifier gate it cannot overrule has not
passed. Locked specification.
-/
namespace LungSpec

inductive Rung | steer | followUp | goal | autonomous
  deriving DecidableEq, Repr

structure Wants where
  steer      : Bool
  followUp   : Bool
  goalOpen   : Bool
  autonomous : Bool    -- the agent's policy allows self-continuation
  hooks      : Nat     -- autonomous continuations already taken this run
  maxHooks   : Nat

/-- The rung to continue on, highest first; `none` = the turn may end. -/
def ladder (w : Wants) : Option Rung :=
  if w.steer then some .steer
  else if w.followUp then some .followUp
  else if w.goalOpen then some .goal
  else if w.autonomous ∧ w.hooks < w.maxHooks then some .autonomous
  else none

theorem steer_first (w : Wants) (h : w.steer = true) : ladder w = some .steer := by
  simp [ladder, h]

theorem followUp_beats_lower (w : Wants) (h1 : w.steer = false) (h2 : w.followUp = true) :
    ladder w = some .followUp := by simp [ladder, h1, h2]

theorem goal_beats_autonomous (w : Wants) (h1 : w.steer = false) (h2 : w.followUp = false)
    (h3 : w.goalOpen = true) : ladder w = some .goal := by simp [ladder, h1, h2, h3]

/-- Autonomous continuation is bounded by the hook cap, so it cannot run forever. -/
theorem autonomous_bounded (w : Wants) (h : ladder w = some .autonomous) : w.hooks < w.maxHooks := by
  unfold ladder at h
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  split at h
  · rename_i hc; exact hc.2
  · cases h

/-- Nothing wanted and nothing to take: the turn ends. -/
theorem ends_when_idle (w : Wants) (h1 : w.steer = false) (h2 : w.followUp = false)
    (h3 : w.goalOpen = false) (h4 : w.autonomous = false) : ladder w = none := by
  simp [ladder, h1, h2, h3, h4]

/-- May the agent finish? Never while descendants are unsettled, never before its verifier passes. -/
def mayFinish (unsettled : Nat) (verifierRequired verifierPassed : Bool) : Bool :=
  decide (unsettled = 0) && (!verifierRequired || verifierPassed)

theorem finish_needs_settled {u : Nat} {vr vp : Bool} (h : mayFinish u vr vp = true) : u = 0 := by
  simp [mayFinish] at h; exact h.1

theorem finish_needs_verifier {u : Nat} {vp : Bool} (h : mayFinish u true vp = true) : vp = true := by
  simp [mayFinish] at h; exact h.2

/-- A full policy step: a turn ends only if no rung applies and it may finish; otherwise it continues
(or waits for its descendants). -/
inductive Outcome | continueOn (r : Rung) | waitForChildren | finish | blockedByVerifier
  deriving DecidableEq, Repr

def turnEnd (w : Wants) (unsettled : Nat) (vr vp : Bool) : Outcome :=
  match ladder w with
  | some r => .continueOn r
  | none =>
    if unsettled ≠ 0 then .waitForChildren
    else if mayFinish unsettled vr vp then .finish else .blockedByVerifier

theorem finish_is_safe (w : Wants) (u : Nat) (vr vp : Bool) (h : turnEnd w u vr vp = .finish) :
    u = 0 ∧ ladder w = none ∧ mayFinish u vr vp = true := by
  unfold turnEnd at h
  cases hl : ladder w with
  | some r => simp [hl] at h
  | none =>
    simp only [hl] at h
    split at h
    · cases h
    · split at h
      · rename_i h1 h2; exact ⟨by simpa using h1, rfl, h2⟩
      · cases h

end LungSpec
