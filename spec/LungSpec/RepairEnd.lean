import LungSpec.AgentEnd
import VbmOrchestrator

/-! Story 2.2.4, assignment 8018. A failed continuation left the old signed
success intact. Assuming a single writer appends to the same journal, the
prior length separates current outcomes from history. Never slice billing. -/
namespace LungSpec.RepairEnd
open VbmOrchestrator

variable {RoundEvent : Type}

def since (n : Nat) (session : Bool) (es : List Entry) : AgentEnd.End :=
  { AgentEnd.endOf session es with outcome := AgentEnd.selectOutcome session (es.drop n) }

theorem fresh (prior added : List Entry) (session : Bool) :
    (since prior.length session (prior ++ added)).outcome = AgentEnd.selectOutcome session added := by
  simp [since]

theorem unchanged (prior : List Entry) (session : Bool) :
    (since prior.length session prior).outcome = none := by
  simp [since, AgentEnd.selectOutcome_nil]

theorem cumulative (n : Nat) (session : Bool) (es : List Entry) :
    (since n session es).spent = (AgentEnd.endOf session es).spent ∧
    (since n session es).spentKnown = (AgentEnd.endOf session es).spentKnown := ⟨rfl, rfl⟩

/-- On resume only, snapshot the authenticated prefix before launching the
child. Journal verification failures propagate, never default to offset zero. -/
def withReader (journal scratchHome : String) (mode : AgentMode)
    (run : (String → Bool → Option String → IO AgentEnd.End) → IO RoundEvent) : IO RoundEvent := do
  match mode with
  | .first => run @AgentEnd.ioReadEnd
  | .resume _ =>
    let n := (← AgentEnd.ioOpenReadOnly journal (some scratchHome)).2.size
    run fun path session home => do
      let (_, es) ← AgentEnd.ioOpenReadOnly path home
      return since n session es.toList

theorem first (j h : String) (run : (String → Bool → Option String → IO AgentEnd.End) → IO RoundEvent) :
    withReader j h .first run = run @AgentEnd.ioReadEnd := rfl

theorem resume (j h : String) (fb : Feedback)
    (run : (String → Bool → Option String → IO AgentEnd.End) → IO RoundEvent) :
    withReader j h (.resume fb) run = (do
      let (_, prior) ← AgentEnd.ioOpenReadOnly j (some h)
      run fun path session home => do
        let (_, es) ← AgentEnd.ioOpenReadOnly path home
        return since prior.size session es.toList) := rfl
end LungSpec.RepairEnd
