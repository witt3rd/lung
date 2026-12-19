module
public import LungSpec.GrantNarrowing

/-! Restricted worker admission. The trusted database port supplies the login
and all current bindings for that login, never a caller-filtered subset. A hint
can reject a mismatch but cannot select a binding. No SQL grant is issued here. -/
namespace LungSpec.WorkerPrincipal
open LungSpec.GrantNarrowing
@[expose] public section

structure Scope where
  tenant : String
  project : String
  host : String
  deriving DecidableEq, Repr

structure Binding where
  login : String
  scope : Scope
  grants : GrantSet
  deriving DecidableEq, Repr

/-- Classification includes effective, inherited and assumable privileges. Unknown
    privilege state is not a restricted login. Never derive this from a profile. -/
inductive Login where
  | unknown
  | privileged
  | restricted (name : String)
  deriving DecidableEq, Repr

/-- Closed worker operations, not caller-supplied capability strings. -/
inductive Op where
  | profile | inspectQueue | capacity | claim | renew | finish | recover
  | route | allowance | plan | report
  deriving DecidableEq, Repr

def capability : Op → Capability
  | .profile => ⟨"worker.profile"⟩
  | .inspectQueue => ⟨"worker.inspectQueue"⟩
  | .capacity => ⟨"worker.capacity"⟩
  | .claim => ⟨"worker.claim"⟩
  | .renew => ⟨"worker.renew"⟩
  | .finish => ⟨"worker.finish"⟩
  | .recover => ⟨"worker.recover"⟩
  | .route => ⟨"worker.route"⟩
  | .allowance => ⟨"worker.allowance"⟩
  | .plan => ⟨"worker.plan"⟩
  | .report => ⟨"worker.report"⟩

def resolve (login : Login) (rows : List Binding) : Option Binding :=
  match login, rows with
  | .restricted name, [b] =>
    if name = b.login ∧ name ≠ "" ∧ b.scope.tenant ≠ "" ∧ b.scope.project ≠ "" ∧ b.scope.host ≠ ""
    then some b else none
  | _, _ => none

/-- The ceiling and complete policy chain come from the authority for this scope.
    This is necessary, not sufficient: leases and capacity are separate fences. -/
def allows (login : Login) (rows : List Binding) (target : Scope) (op : Op)
    (ceiling : GrantSet) (chain : List GrantSet) : Bool :=
  match resolve login rows with
  | none => false
  | some b => decide (target = b.scope ∧ capability op ∈ effectiveGrant ceiling chain b.grants)

theorem resolved_iff (login : Login) (rows : List Binding) (b : Binding) :
    resolve login rows = some b ↔ login = .restricted b.login ∧ rows = [b] ∧
      b.login ≠ "" ∧ b.scope.tenant ≠ "" ∧ b.scope.project ≠ "" ∧ b.scope.host ≠ "" := by
  cases login <;> cases rows with
  | nil => simp [resolve]
  | cons a rest => cases rest <;> simp [resolve] <;> grind

theorem allows_iff (login : Login) (rows : List Binding) (target : Scope) (op : Op)
    (ceiling : GrantSet) (chain : List GrantSet) :
    allows login rows target op ceiling chain = true ↔
    ∃ b, resolve login rows = some b ∧ target = b.scope ∧ capability op ∈ ceiling ∧
      (∀ s ∈ chain, capability op ∈ s) ∧ capability op ∈ b.grants := by
  cases h : resolve login rows <;> simp [allows, h, mem_effectiveGrant]

private def fixture : Binding := ⟨"worker", ⟨"tenant", "project", "host"⟩, [capability .profile]⟩
example : let b := fixture
    allows (.restricted b.login) [b] b.scope .profile b.grants [b.grants] = true ∧
    allows (.restricted b.login) [b,b] b.scope .profile b.grants [] = false ∧
    allows (.restricted b.login) [b] { b.scope with host := "other" } .profile b.grants [] = false ∧
    allows (.restricted b.login) [b] b.scope .profile b.grants [[]] = false ∧
    allows .privileged [b] b.scope .profile b.grants [] = false := by decide +kernel

end
end LungSpec.WorkerPrincipal
