import LungSpec.Roles
import LungSpec.Delegation
/-! # The validator (docs/decisions/0005-fleet-model.md; rung-fleet props 3.5)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

Completion is judged by a **validator** disjoint from the worker (`Task.step`: `done_needs_disjoint_validator`).
Here is what a validator may do: it reads and cannot write, so it cannot "fix" what it is judging, and it
holds strictly less authority than the coder it checks (`validator_attenuated`). Its context is fresh (a new
agent, never the coder's). Locked specification.
-/
namespace LungSpec

/-- The read-only tools: read_file (0) and recall (2). -/
def isReadTool (t : ToolName) : Bool := decide (t = 0 ∨ t = 2)

/-- What each kind of crew may do. A coder executes; a validator only reads. -/
def crewPolicy : CrewKind → List (ToolName → Option Verdict)
  | .coder => rolePolicy .crew
  | .validator => [fun t => if isReadTool t then some .allow else none]

/-- **A validator cannot write**: every non-read tool is denied. -/
theorem validator_cannot_write (t : ToolName) (h : isReadTool t = false) :
    verdict (crewPolicy .validator) t = .deny := by
  simp [crewPolicy, verdict, h]

theorem validator_can_read (t : ToolName) (h : isReadTool t = true) :
    verdict (crewPolicy .validator) t = .allow := by
  simp [crewPolicy, verdict, h]

/-- **A validator holds less authority than a coder**: whatever it may do, the coder may do. -/
theorem validator_attenuated (t : ToolName) (h : verdict (crewPolicy .validator) t = .allow) :
    verdict (crewPolicy .coder) t = .allow := by
  have hr : isReadTool t = true := by
    cases hc : isReadTool t
    · simp [validator_cannot_write t hc] at h
    · rfl
  have : isExecTool t = true := by
    simp only [isReadTool, decide_eq_true_eq] at hr
    rcases hr with rfl | rfl <;> decide
  exact crew_can_execute t this

/-- Neither kind of crew can dispatch. -/
theorem crew_kinds_cannot_dispatch (k : CrewKind) : verdict (crewPolicy k) dispatchTool = .deny := by
  cases k
  · exact crew_cannot_dispatch
  · exact validator_cannot_write _ (by decide)

end LungSpec
