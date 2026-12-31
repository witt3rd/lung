module

public import VbmOrchestrator.Step

/-! Decision 0001, obligations 4 and 7. The review port authenticates the
reviewer and supplies receipts in policy order, not completion order. The
policy revision identifies the accepted definitions (including skills).
These are identifiers, never model prose. Equality checks binding, not the
truth of a supplied identity or the adequacy of a selected policy. -/
namespace VbmOrchestrator.Council
@[expose] public section

structure Scope where
  task : String
  base : String
  policy : String
  author : String
  deriving DecidableEq

structure Receipt where
  scope : Scope
  round : Nat
  candidate : String
  role : String
  reviewer : String
  answer : ReviewAnswer

/-- Match the validated commit, not the worker's pre-rebase commit. A role
is one obligation; one reviewer cannot fill two slots or review its own work. -/
def Bound (cfg : Config) (scope : Scope) (round : Nat) (candidate : String)
    (rs : List Receipt) : Prop :=
  cfg.reviewers ≠ [] ∧ cfg.reviewers.Nodup ∧ "" ∉ cfg.reviewers ∧
  "" ∉ [scope.task, scope.base, scope.policy, scope.author, candidate] ∧
  rs.map Receipt.role = cfg.reviewers ∧ (rs.map Receipt.reviewer).Nodup ∧
  ∀ r ∈ rs, r.scope = scope ∧ r.round = round ∧ r.candidate = candidate ∧
    r.reviewer ≠ "" ∧ r.reviewer ≠ scope.author

instance (cfg : Config) (scope : Scope) (round : Nat) (c : String) (rs : List Receipt) :
    Decidable (Bound cfg scope round c rs) := by unfold Bound; infer_instance

/-- Use the pending phase to supply round and candidate. No receipt can
choose them. A malformed batch becomes a failed review, never a clean one. -/
def receive (cfg : Config) (scope : Scope) (s : State) (rs : List Receipt) : Event :=
  match s.phase with
  | .reviewing n _ c =>
    if Bound cfg scope n c rs then .reviewed (rs.map Receipt.answer)
    else .reviewed [.error ⟨"review obligations not met"⟩]
  | _ => .reviewed [.error ⟨"no review pending"⟩]

end
end VbmOrchestrator.Council
