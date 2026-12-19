module

/-! Independent task acceptance request, §§1–5 and Minimal records.
Only the coordinator constructs this snapshot under the release fence. Authentication,
durable commit, trusted clock, current ownership and atomic ref update are port premises,
not properties of worker-supplied data. This module grants no git capability. -/
@[expose] public section
namespace LungSpec.TaskAcceptance

structure Subject where
  tenant : String
  project : String
  repo : String
  target : String
  task : String
  generation : Nat
  attempt : String
  lease : Nat
  base : String
  commit : String
  tree : String
  deriving DecidableEq

structure Binding where
  subject : Subject
  owner : String
  policy : String
  revision : Nat
  policyDigest : String
  scopeDigest : String
  packetDigest : String
  runnerDigest : String
  environmentDigest : String
  limitsDigest : String
  issuer : String
  deriving DecidableEq

inductive Verdict | passed | rejected | unavailable | stale deriving DecidableEq
structure Receipt where
  binding : Binding
  issuer : String
  issued : Nat
  expires : Nat
  evidence : String
  verdict : Verdict

inductive Requirement | unknown | exempt | required (binding : Binding)
structure Snapshot where
  subject : Subject
  requirement : Requirement
  now : Nat
  ordinaryGates : Bool
  currentOwner : Bool
  singleTask : Bool
  scopePassed : Bool
  authenticatedDurable : Option Receipt
  revoked : Bool

/-- §4: exact identity, including attempt, expected base and tree; half-open validity. -/
def Valid (s : Snapshot) (b : Binding) (r : Receipt) : Prop :=
  s.singleTask = true ∧ s.scopePassed = true ∧ s.revoked = false ∧
  b.subject = s.subject ∧ r.binding = b ∧ r.issuer = b.issuer ∧ r.evidence ≠ "" ∧
  r.issued ≤ s.now ∧ s.now < r.expires ∧ r.verdict = .passed

instance (s : Snapshot) (b : Binding) (r : Receipt) : Decidable (Valid s b r) := by
  unfold Valid; infer_instance

def authorize (s : Snapshot) : Bool :=
  s.ordinaryGates && s.currentOwner && match s.requirement with
  | .unknown => false
  | .exempt => true
  | .required b => match s.authenticatedDurable with
    | none => false
    | some r => decide (Valid s b r)

/-- §4: every required grant has a matching prior pass, not just a successful build. -/
theorem required_iff (s : Snapshot) (b : Binding) (h : s.requirement = .required b) :
    authorize s = true ↔ s.ordinaryGates = true ∧ s.currentOwner = true ∧
      ∃ r, s.authenticatedDurable = some r ∧ Valid s b r := by
  cases hr : s.authenticatedDurable <;> simp [authorize, h, hr, and_assoc]

private def subject : Subject := ⟨"t", "p", "r", "ref", "task", 1, "a", 1, "B", "C", "T"⟩
private def binding : Binding := ⟨subject, "owner", "policy", 1, "d", "scope", "packet", "runner", "env", "limits", "issuer"⟩
private def pass : Receipt := ⟨binding, "issuer", 1, 3, "evidence", .passed⟩
private def good : Snapshot := ⟨subject, .required binding, 2, true, true, true, true, some pass, false⟩
example : good.requirement = .required binding ∧ authorize good = true := ⟨rfl, by decide⟩
example : authorize { good with requirement := .unknown } = false := by decide
example : authorize { good with subject := { subject with base := "other" } } = false := by decide
example : authorize { good with now := 3 } = false := by decide
example : authorize { good with revoked := true } = false := by decide
example : authorize { good with authenticatedDurable := none } = false := by decide
example : authorize { good with authenticatedDurable := some { pass with verdict := .unavailable } } = false := by decide
example : authorize { good with authenticatedDurable := some { pass with verdict := .rejected } } = false := by decide
end LungSpec.TaskAcceptance
end
