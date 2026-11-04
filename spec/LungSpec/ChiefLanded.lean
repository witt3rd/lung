import LungSpec.Chief
/-! # What counts as "the work landed" (decision 0007: the evidence leaves the handler)

`Chief.verb` closes an ask only on proof its work landed (`Chief.close_needs_landed`), and takes that proof as a Boolean input, `landed`. The handler computed
that Boolean from the record, `git` and `gh` inside `Chief.call`: which asks need no evidence, when a branch counts as judged on main, and what `gh pr view`
must have printed. This module decides it; the handler only runs `gh` when the plan asks for it and hands over what it printed.

The rule (unchanged): an ask that is not yet verified (not `done`) needs nothing here (the machine refuses it on its own terms); a verified ask that
delivered a pull request has landed **only if that pull request is MERGED on GitHub** (a squash merge leaves the branch unreachable from main, so no ancestor
guess); a verified ask with no pull request has landed only if it was judged on main itself.

* **`landed_evidence`**: for a verified ask, `landedOf` is true only on one of the two kinds of evidence: `gh` exited 0 and printed `MERGED` for its pull
  request, or there is no pull request and the ref judged is main (or none).
* **`landed_closes`**: through `Chief.close_needs_landed`, a close the machine accepts for a verified ask has that evidence.
* **`gh_failure_never_lands`, `open_never_lands`**: a `gh` that failed, or any state but `MERGED`, never counts.

What is **not** proved: that `gh` tells the truth, or that a pull request URL names the right pull request. `impl/Lung/LandedCheck.lean` pins the table. -/
namespace LungSpec.ChiefLanded
open LungSpec

/-- What the handler must find out before the proof is known. -/
inductive Need
  | settled (landed : Bool)   -- decided without asking the world
  | prState                   -- ask `gh` for the state of the ask's pull request

/-- What is needed, from the item's stage (`none`: the record has no such ask), pull request and judged ref. -/
def need (stage : Option Stage) (pr ref : String) : Need :=
  match stage with
  | none => .settled true
  | some st =>
    if st ≠ .done then .settled true
    else if pr.isEmpty then .settled (ref.isEmpty || ref == "main")
    else .prState

/-- What `gh pr view PR --json state --jq .state` gave: its exit code and what it printed. -/
structure GhRead where
  rc  : UInt32
  out : String

/-- Has the pull request merged, as `gh` says? -/
def merged (g : GhRead) : Bool := g.rc == 0 && g.out.trimAscii.toString == "MERGED"

/-- The proof the machine is given. `gh` is `none` when it was not asked. -/
def landedOf (n : Need) (gh : Option GhRead) : Bool :=
  match n with
  | .settled b => b
  | .prState => match gh with | some g => merged g | none => false

theorem gh_failure_never_lands (g : GhRead) (h : g.rc ≠ 0) : merged g = false := by
  simp [merged, h]

theorem open_never_lands (g : GhRead) (h : g.out.trimAscii.toString ≠ "MERGED") : merged g = false := by
  simp only [merged, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  right
  exact h

/-- A verified ask with a pull request is not landed unless `gh` was asked and said MERGED. -/
theorem pr_needs_gh (pr ref : String) (h : pr.isEmpty = false) : need (some .done) pr ref = .prState := by
  simp [need, h]

theorem no_gh_no_landing : landedOf .prState none = false := rfl

/-- **The evidence for a verified ask**: landed means its pull request is MERGED, or there is none and the judged ref is main (or none). -/
theorem landed_evidence (pr ref : String) (gh : Option GhRead) (h : landedOf (need (some .done) pr ref) gh = true) :
    (pr.isEmpty = false ∧ ∃ g, gh = some g ∧ g.rc = 0 ∧ g.out.trimAscii.toString = "MERGED") ∨
    (pr.isEmpty = true ∧ (ref.isEmpty = true ∨ ref = "main")) := by
  cases hp : pr.isEmpty
  · left
    refine ⟨rfl, ?_⟩
    simp only [need, hp] at h
    simp at h
    cases gh with
    | none => simp [landedOf] at h
    | some g => exact ⟨g, rfl, by simpa [landedOf, merged, hp] using h⟩
  · right
    refine ⟨rfl, ?_⟩
    simpa [need, landedOf, hp] using h

/-- **A close the machine accepts for a verified ask has that evidence** (`Chief.close_needs_landed`, with the proof the handler computed). -/
theorem landed_closes (s : Chief.State) (n : Nat) (gh : Option GhRead) (st : Chief.State) (acts : List Chief.Act) (it : Chief.Item)
    (hf : s.find n = some it) (hd : it.task.stage = .done) (pr ref : String)
    (h : Chief.verb s (.close n (landedOf (need (some it.task.stage) pr ref) gh)) = ⟨st, .closed n, acts⟩) :
    (pr.isEmpty = false ∧ ∃ g, gh = some g ∧ g.rc = 0 ∧ g.out.trimAscii.toString = "MERGED") ∨ (pr.isEmpty = true ∧ (ref.isEmpty = true ∨ ref = "main")) := by
  have hL : landedOf (need (some it.task.stage) pr ref) gh = true := by
    cases hl : landedOf (need (some it.task.stage) pr ref) gh
    · rw [hd] at hl
      simp [Chief.verb, hf, hd, hl] at h
    · rfl
  rw [hd] at hL
  exact landed_evidence pr ref gh hL

end LungSpec.ChiefLanded
