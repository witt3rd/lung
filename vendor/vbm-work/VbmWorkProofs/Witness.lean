module

public import VbmWork.Outcome
public import VbmWork.Review
public import VbmWork.Task
import VbmWorkProofs.Outcome
import VbmWorkProofs.Review
import VbmWorkProofs.Task

/-! # Non-vacuity witnesses for `VbmWorkProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Outcome`, `Review`, and `Task` are satisfiable. -/

namespace VbmWorkProofs

open VbmWork

@[expose] public section

/-! ### Outcome witnesses -/

/-- Witness: `Tag.name_ofName` and `Kind.name_ofName` hypotheses hold. -/
example :
    Tag.ofName "blocked" = some .blocked ∧
    Kind.ofName "redBase" = some .redBase ∧
    (Outcome.blocked .budget "the allowance is spent" [⟨"call-1", ""⟩]).ok = true ∧
    (Outcome.doneWithAssumptions ["the base is green"] []).ok = true ∧
    (Outcome.needsClarification "which file?" "the first" []).ok = true := by
  refine ⟨rfl, rfl, by decide, by decide, by decide⟩

/-- Witness: `Tag.ofName_eq_none` and `Kind.ofName_eq_none` hypotheses hold on unknown names. -/
example :
    (∀ t : Tag, t.name ≠ "unknown") ∧ Tag.ofName "unknown" = none ∧
    (∀ k : Kind, k.name ≠ "unknown") ∧ Kind.ofName "unknown" = none := by
  exact ⟨fun t => by cases t <;> decide, rfl, fun k => by cases k <;> decide, rfl⟩

/-! ### Review witnesses -/

/-- Witness: `Severity.ofName?_eq_none`, `verdict_fix`, `verdict_notes`, and `unreviewed_not_clean` hypotheses hold. -/
example :
    ("other" ≠ "fix" ∧ "other" ≠ "note") ∧ Severity.ofName? "other" = none ∧
    ([⟨"VbmWork.verdict", .fix, "missing"⟩] : Review) ≠ [] ∧
    verdict [⟨"VbmWork.verdict", .fix, "missing"⟩] = .blocked ∧
    ([⟨"VbmWork.hasFix", .note, "style"⟩] : Review) ≠ [] ∧
    (∀ f ∈ ([⟨"VbmWork.hasFix", .note, "style"⟩] : Review), f.severity ≠ .fix) ∧
    verdict [⟨"VbmWork.hasFix", .note, "style"⟩] = .notes ∧
    verdictOf (.error ⟨"not json"⟩) = .unreviewed ∧
    verdictOf (.error ⟨"not json"⟩) ≠ .clean := by
  refine ⟨⟨by decide, by decide⟩, Severity.ofName?_eq_none (by decide) (by decide),
    by decide, rfl, by decide, by decide, verdict_notes (by decide) (by decide), rfl,
    error_not_clean ⟨"not json"⟩⟩

/-! ### Task witnesses -/

/-- Witness: `ChangeClass.name_ofName`, `ChangeClass.ofName_eq_none`, `Task.ok_iff`, `Task.no_intent`, and `Task.no_done_when` hypotheses hold. -/
example :
    ChangeClass.ofName "impl" = some .impl ∧
    (∀ c : ChangeClass, c.name ≠ "unknown") ∧ ChangeClass.ofName "unknown" = none ∧
    (Task.mk "docs-fix-1" "a-project" "fix the readme" "the readme builds" [] .docs).ok = true ∧
    (Task.mk "docs-fix-1" "a-project" "" "the readme builds" [] .docs).intent = "" ∧
    (Task.mk "docs-fix-1" "a-project" "" "the readme builds" [] .docs).ok = false ∧
    (Task.mk "docs-fix-1" "a-project" "fix the readme" "" [] .docs).doneWhen = "" ∧
    (Task.mk "docs-fix-1" "a-project" "fix the readme" "" [] .docs).ok = false := by
  refine ⟨rfl, fun c => by cases c <;> decide, rfl, by decide, rfl, Task.no_intent _ rfl, rfl, Task.no_done_when _ rfl⟩

end

end VbmWorkProofs
