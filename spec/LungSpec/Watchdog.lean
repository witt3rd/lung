import LungSpec.Tools
/-! # Watchdog (docs/plan.md, super-agent item 4)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

A control loop *outside* the supervision tree, driven by a clock tick, that judges whether each worker is
making progress (not merely alive) and acts on a stall. Its only authority is to observe, steer or cancel:
it holds no tool capability at all, so it cannot do the workers' work, and its interventions are bounded and
then escalated. Locked specification.
-/
namespace LungSpec

/-- What the watchdog sees of one worker. `progress` is a monotone counter of substantive steps (a model reply,
a tool result, a context change); `since` is when it last advanced. -/
structure Obs where
  worker   : ActorId
  running  : Bool       -- the worker has an item in flight
  progress : Nat
  since    : Nat        -- time `progress` last advanced
  nudges   : Nat        -- interventions already made on this stall

/-- Stalled: running, and no progress for at least `stallMs`. (A finished or idle worker is never stalled.) -/
def stalled (now stallMs : Nat) (o : Obs) : Bool :=
  o.running && decide (o.since + stallMs ≤ now)

inductive WAction where
  | steer (w : ActorId)        -- a gentle message: "you seem stuck, say what you are doing"
  | cancel (w : ActorId)       -- end the item
  | escalate (w : ActorId)     -- tell the worker's parent; the watchdog stops meddling
  deriving DecidableEq

/-- One observation: nudge a stalled worker up to `maxNudges` times, then cancel it, then escalate. -/
def judge (now stallMs maxNudges : Nat) (o : Obs) : Option WAction :=
  if stalled now stallMs o then
    if o.nudges < maxNudges then some (.steer o.worker)
    else if o.nudges = maxNudges then some (.cancel o.worker)
    else some (.escalate o.worker)
  else none

/-- A worker that is making progress, finished or idle is left alone. -/
theorem healthy_untouched (now stallMs maxNudges : Nat) (o : Obs) (h : stalled now stallMs o = false) :
    judge now stallMs maxNudges o = none := by
  simp [judge, h]

/-- Only a worker whose progress is old enough is ever touched. -/
theorem action_needs_stall (now stallMs maxNudges : Nat) (o : Obs) (a : WAction)
    (h : judge now stallMs maxNudges o = some a) : stalled now stallMs o = true := by
  unfold judge at h
  split at h
  · rename_i hs; exact hs
  · cases h

/-- Interventions are bounded: after `maxNudges` steers and one cancel the watchdog only escalates. -/
theorem escalates_after_cancel (now stallMs maxNudges : Nat) (o : Obs) (hs : stalled now stallMs o = true)
    (hn : maxNudges < o.nudges) : judge now stallMs maxNudges o = some (.escalate o.worker) := by
  have : ¬ o.nudges < maxNudges := by omega
  have h2 : ¬ o.nudges = maxNudges := by omega
  simp [judge, hs, this, h2]

/-- The action is always about the worker observed (it cannot reach any other). -/
def WAction.target : WAction → ActorId
  | .steer w | .cancel w | .escalate w => w

theorem action_targets_observed (now stallMs maxNudges : Nat) (o : Obs) (a : WAction)
    (h : judge now stallMs maxNudges o = some a) : a.target = o.worker := by
  unfold judge at h
  split at h
  · split at h
    · cases h; rfl
    · split at h <;> (cases h; rfl)
  · cases h

/-- The watchdog's tool authority is empty: under its ruleset every tool is denied (default deny, no rules). -/
def watchdogRules : List (ToolName → Option Verdict) := []

theorem watchdog_has_no_tools (t : ToolName) : verdict watchdogRules t = .deny := by
  simp [watchdogRules, verdict]

/-- Ticks are paced: at most one per period, so the control loop cannot spin. -/
def shouldTick (now lastTick period : Nat) : Bool := decide (lastTick + period ≤ now)

theorem ticks_paced (now lastTick period : Nat) (h : shouldTick now lastTick period = true) :
    lastTick + period ≤ now := by
  simpa [shouldTick] using h

end LungSpec
