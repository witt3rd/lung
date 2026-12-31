import LungSpec.CouncilPort

/-! Story 1.2.5: the supervisor supplies an accepted catalog. The selector
is a trusted decision port over the exact validated change, not a path or
prose classifier in the driver. Selection cannot discharge earlier review
obligations. Only a new undertaking starts with a fresh set. -/
namespace LungSpec.CouncilSelection
open LeanJson.Compat VbmOrchestrator

structure Rules where
  policy : CouncilPort.Policy
  selector : Option String
  required : List String

/-- An existing fixed roster requires every member. A selector requires an
explicit list of mandatory roles, even if that list is empty. No malformed
selection configuration falls back to the fixed case. -/
def rules (raw : String) : Option Rules := do
  let p ← CouncilPort.policy raw
  guard (p.roles.all fun r => r.trimAscii.toString == r)
  let j ← (Json.parse raw).toOption
  match j.getObjVal? "selector", j.getObjVal? "required" with
  | .error _, .error _ => return ⟨p, none, p.roles⟩
  | .ok sel, .ok _ =>
    let cmd ← sel.getStr?.toOption
    let required ← (j.getObjValAs? (List String) "required").toOption
    guard (cmd.toList.head? == some '/' && decide required.Nodup && required.all p.roles.contains)
    return ⟨p, some cmd, required⟩
  | _, _ => none

/-- Validate the complete selection, then put it in catalog order. Unknown,
duplicate or empty replies are errors, not permission to skip the review. -/
def roster (catalog required prior chosen : List String) : Option (List String) :=
  if chosen ≠ [] ∧ chosen.Nodup ∧ catalog.Nodup ∧
      (∀ r ∈ required ++ prior ++ chosen, r ∈ catalog) then
    some (catalog.filter fun r => (required ++ prior ++ chosen).contains r)
  else none

theorem exact (catalog required prior chosen out : List String)
    (h : roster catalog required prior chosen = some out) :
    out ≠ [] ∧ out.Nodup ∧ ∀ r, r ∈ out ↔ r ∈ required ∨ r ∈ prior ∨ r ∈ chosen := by
  unfold roster at h
  split at h
  · rename_i valid
    cases h
    obtain ⟨ne, _, nd, covers⟩ := valid
    have mem : ∀ r, r ∈ catalog.filter (fun r => (required ++ prior ++ chosen).contains r) ↔
        r ∈ required ++ prior ++ chosen := by
      intro r
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨And.right, fun hr => ⟨covers r hr, hr⟩⟩
    refine ⟨?_, nd.filter _, ?_⟩
    · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil chosen ne
      exact List.ne_nil_of_mem ((mem r).mpr (by simp [hr]))
    · intro r; rw [mem]; simp
  · contradiction

theorem catalog_order (catalog required prior chosen out : List String)
    (h : roster catalog required prior chosen = some out) : out.Sublist catalog := by
  unfold roster at h
  split at h
  · cases h; exact List.filter_sublist
  · contradiction

example : roster ["a","b","c","d"] ["b"] ["a"] ["c"] = some ["a","b","c"] := by decide
example : roster ["a"] ["a"] [] [] = none := by decide
example : roster ["a"] [] [] ["b"] = none := by decide
example : roster ["a"] [] [] ["a","a"] = none := by decide

/-- The selector must load its accepted definitions, inspect the validated
base-to-commit diff and echo this entire subject with its typed selection. -/
def subject (r : Rules) (delivery : String) (round : Nat) (a : InlineAcceptance.Candidate)
    (prior : List String) : Json := Json.mkObj [
  ("delivery", .str delivery), ("round", toJson round), ("author", .str r.policy.author),
  ("policy", .str r.policy.revision), ("base", .str a.base), ("commit", .str a.commit),
  ("tree", .str a.tree), ("catalog", toJson r.policy.roles),
  ("required", toJson r.required), ("prior", toJson prior)]

def answer (request : Json) (out : IO.Process.Output) : Option (List String) := do
  guard (out.exitCode == 0)
  let j ← (Json.parse out.stdout).toOption
  guard ((j.getObjVal? "request").toOption == some request)
  (j.getObjValAs? (List String) "selected").toOption

/-- A failed response is never a roster, even with mandatory roles. -/
def choose {m : Type → Type} [Monad m] (call : String → String → Json → m IO.Process.Output)
    (r : Rules) (delivery : String) (round : Nat) (prior : List String) (commit : String)
    (approved : Option (InlineAcceptance.Candidate × String)) : m (Option (List String)) := do
  let some (a, dir) := approved | return none
  if a.commit != commit then return none
  let request := subject r delivery round a prior
  let selected ← match r.selector with
    | none => pure (some r.required)
    | some cmd => do pure (answer request (← call cmd dir request))
  return selected.bind (roster r.policy.roles r.required prior)

theorem absent {m : Type → Type} [Monad m] (call : String → String → Json → m IO.Process.Output)
    (r : Rules) (delivery : String) (round : Nat) (prior : List String) (c : String) :
    choose call r delivery round prior c none = pure none := rfl

/-- For an automatic selection, authorization needs a successful call on
this exact candidate and a complete admissible roster. -/
theorem automatic (call : String → String → Json → IO.Process.Output)
    (r : Rules) (delivery : String) (round : Nat) (prior : List String) (c dir cmd : String)
    (a : InlineAcceptance.Candidate) (out : List String) (h : r.selector = some cmd) :
    choose (m := Id) call r delivery round prior c (some (a,dir)) = some out ↔
      a.commit = c ∧ ∃ selected,
        answer (subject r delivery round a prior) (call cmd dir (subject r delivery round a prior)) = some selected ∧
        roster r.policy.roles r.required prior selected = some out := by
  by_cases hc : a.commit = c
  · simp [choose, h, hc, bind, pure]
    exact Option.bind_eq_some_iff
  · simp [choose, bne_iff_ne.mpr hc, hc, pure]

private def sample : Rules := ⟨⟨"/review","P","author",["a","b"]⟩,some "/select",[]⟩
example : sample.selector = some "/select" := rfl
#guard (rules "{\"command\":\"/review\",\"revision\":\"P\",\"author\":\"A\",\"roles\":[\"x\"],\"selector\":\"/select\"}").isNone
#guard (rules "{\"command\":\"/review\",\"revision\":\"P\",\"author\":\"A\",\"roles\":[\"x\",\"x\"]}").isNone
private def exercise (base : String) : Option (List String) := choose (m := Id) (fun _ _ _ =>
  ⟨0, (Json.mkObj [("request",subject sample "job" 1 ⟨base,"C","T"⟩ ["a"]),
    ("selected",toJson ["b"])]).compress, ""⟩) sample "job" 1 ["a"] "C" (some (⟨"B","C","T"⟩,"repo"))
#guard exercise "B" == some ["a","b"]
#guard exercise "old" == none
end LungSpec.CouncilSelection
