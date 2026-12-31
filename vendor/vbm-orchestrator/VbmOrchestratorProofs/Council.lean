module

public import VbmOrchestrator.Council

namespace VbmOrchestrator.Council
@[expose] public section

/-- Exact authorization in a pending review through `receive`. Direction
one excludes missing, duplicated, stale, failed and blocking reviews;
direction two excludes an implementation that refuses everything. -/
theorem push_iff (cfg : Config) (scope : Scope) (n : Nat) (d : Delivery) (c : String)
    (spent : Nat) (rs : List Receipt) (target : String) :
    let s : State := ⟨.reviewing n d c, spent⟩
    Action.push target ∈ (step cfg s (receive cfg scope s rs)).2 ↔
      target = c ∧ Bound cfg scope n c rs ∧ (rs.map Receipt.answer).any answerFailed = false ∧
      (rs.map Receipt.answer).flatMap answerFixes = [] := by
  dsimp only
  by_cases h : Bound cfg scope n c rs
  · have len : (rs.map Receipt.answer).length = cfg.reviewers.length := by
      simpa using congrArg List.length h.2.2.2.2.1
    simp only [receive, h, ite_true, true_and]
    generalize rs.map Receipt.answer = answers at len ⊢
    cases hf : answers.any answerFailed <;> cases hx : answers.flatMap answerFixes <;>
      simp [step, onReviewed, hf, hx, len, feedback, resumeOrFuse, ask, close] <;>
      repeat' first | split | simp
  · simp [receive, h, step, onReviewed, answerFailed, close]

private def sample : Scope := ⟨"task", "base", "policy", "author"⟩
private def pair : Config := ⟨10, ["correctness", "rules"]⟩
private def first : Receipt := ⟨sample, 1, "validated", "correctness", "A", .ok []⟩
private def second : Receipt := ⟨sample, 1, "validated", "rules", "B", .ok []⟩
private def actions (rs : List Receipt) :=
  let s : State := ⟨.reviewing 1 ⟨"original", .done []⟩ "validated", 1⟩
  (step pair s (receive pair sample s rs)).2

example : actions [first, second] = [.push "validated"] := by decide
example : actions [] = [.cleanup] := by decide
example : actions [first] = [.cleanup] := by decide
example : actions [first, { second with role := first.role }] = [.cleanup] := by decide
example : actions [first, { second with reviewer := first.reviewer }] = [.cleanup] := by decide
example : actions [first, { second with reviewer := sample.author }] = [.cleanup] := by decide
example : actions [first, { second with candidate := "original" }] = [.cleanup] := by decide
example : actions [first, { second with round := 2 }] = [.cleanup] := by decide
example : actions [first, { second with scope := { sample with base := "old" } }] = [.cleanup] := by decide
example : actions [first, { second with scope := { sample with policy := "old" } }] = [.cleanup] := by decide
example : actions [first, { second with answer := .error ⟨"offline"⟩ }] = [.cleanup] := by decide
example : actions [first, { second with answer := .ok [⟨"claim", .fix, "missing premise"⟩] }] =
    [.runAgent 2 (.resume (.findings [⟨"claim", .fix, "missing premise"⟩]))] := by decide

end
end VbmOrchestrator.Council
