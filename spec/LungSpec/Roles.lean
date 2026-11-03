import LungSpec.Topology
import LungSpec.Tools
/-! # Separation of duties by role (docs/plan.md, super-agent item 6)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

The router layers (principal, chief, steward) *dispatch*: they commission, route and report, and hold no
execution tool. Only crew *execute*, and crew cannot dispatch. This is enforced by the tool ruleset, not by a
prompt (their experiment: a single session left to decide whether to delegate often did the work itself).
Locked specification.
-/
namespace LungSpec

/-- Tool ids: execution tools are below 100; dispatch (commission / route / report) is 100. -/
def dispatchTool : ToolName := 100

def isExecTool (t : ToolName) : Bool := decide (t < 100)

/-- What each role may do. Default deny. -/
def rolePolicy : Role → List (ToolName → Option Verdict)
  | .crew => [fun t => if isExecTool t then some .allow else none]
  | .principal | .chief | .steward => [fun t => if t = dispatchTool then some .allow else none]

/-- **The router layers execute nothing**: every execution tool is denied to principal, chief and steward. -/
theorem router_cannot_execute (r : Role) (hr : r ≠ .crew) (t : ToolName) (ht : isExecTool t = true) :
    verdict (rolePolicy r) t = .deny := by
  have h1 : t < 100 := by simpa [isExecTool] using ht
  have hne : t ≠ dispatchTool := Nat.ne_of_lt h1
  cases r <;> simp_all [rolePolicy, verdict]

/-- **Crew cannot dispatch**: no commissioning, routing or reporting-as-router. -/
theorem crew_cannot_dispatch : verdict (rolePolicy .crew) dispatchTool = .deny := by
  simp [rolePolicy, verdict, isExecTool, dispatchTool]

/-- Crew can execute (the policy is not vacuous). -/
theorem crew_can_execute (t : ToolName) (ht : isExecTool t = true) : verdict (rolePolicy .crew) t = .allow := by
  simp [rolePolicy, verdict, ht]

/-- No role holds both duties: dispatch and execution are never both allowed to one role. -/
theorem no_role_does_both (r : Role) (t u : ToolName) (ht : verdict (rolePolicy r) t = .allow)
    (hu : verdict (rolePolicy r) u = .allow) : ¬ (isExecTool t = true ∧ t ≠ dispatchTool ∧ u = dispatchTool) := by
  rintro ⟨h1, h2, h3⟩
  subst h3
  cases r <;> simp_all [rolePolicy, verdict, isExecTool, dispatchTool]

end LungSpec
