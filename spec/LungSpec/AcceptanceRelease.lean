module
public import LungSpec.TaskAcceptance

/-! Independent task acceptance request §§3–5: no publication from a worker's report.
A coordinator operates on one validated submission. Only a fresh, fenced release
attempt can push. Unknown delivery is reconciled, never retried by this machine. -/
@[expose] public section
namespace LungSpec.TaskAcceptance

inductive Observation where
  | landed | moved | unknown
  deriving DecidableEq

inductive Action where
  | block
  | reconcile
  | publish (candidate base : String)
  deriving DecidableEq

/-- The store must serialize acquisition against revocation and ownership changes.
`fresh` means the release intent was durably reserved for this exact snapshot.
A recovered intent is never fresh, even if the previous process died before push. -/
inductive Reservation where
  | unavailable
  | existing
  | fresh (snapshot : Snapshot)

def action (submission : Subject) : Reservation → Action
  | .unavailable => .block
  | .existing => .reconcile
  | .fresh s => if s.subject = submission ∧ authorize s = true then
      .publish submission.commit submission.base else .block

/-- §4: the only publish action names exactly the submitted pair and requires a
matching current receipt for the entire subject, including tree and task lease. -/
theorem publish_required (x : Subject) (s : Snapshot) (b : Binding) (c base : String)
    (hr : s.requirement = .required b)
    (hp : action x (.fresh s) = .publish c base) :
    s.subject = x ∧ x.commit = c ∧ x.base = base ∧
    ∃ r, s.authenticatedDurable = some r ∧ Valid s b r := by
  simp only [action] at hp
  split at hp
  · rename_i h
    cases hp
    exact ⟨h.1, rfl, rfl, ((required_iff s b hr).mp h.2).2.2⟩
  · contradiction

/-- The trusted coordinator supplies all ports; a task cannot select the executable.
`observe` reconciles the expected remote, not the exit code. The fence is held
through reconciliation; on uncertain delivery its durable intent remains open. -/
structure ReleasePorts (m : Type → Type) where
  reserve : Subject → m Reservation
  push : List String → m Unit
  observe : Subject → m Observation

/-- `none` denotes refusal before any publication attempt. No fallback argv. -/
def release {m : Type → Type} [Monad m] (p : ReleasePorts m) (x : Subject) : m (Option Observation) := do
  match action x (← p.reserve x) with
  | .block => return none
  | .reconcile => return some (← p.observe x)
  | .publish c base =>
    p.push ["--push", c, "--expected-base", base]
    return some (← p.observe x)

private def x : Subject := ⟨"t", "p", "r", "ref", "task", 1, "a", 1, "B", "C", "T"⟩
private def b : Binding := ⟨x, "owner", "policy", 1, "d", "scope", "packet", "runner", "env", "limits", "issuer"⟩
private def s : Snapshot := ⟨x, .required b, 2, true, true, true, true,
  some ⟨b, "issuer", 1, 3, "evidence", .passed⟩, false⟩
example : s.requirement = .required b ∧ action x (.fresh s) = .publish "C" "B" := ⟨rfl, by decide⟩
example : action x .existing = .reconcile := rfl
example : action x .unavailable = .block := rfl
example : action { x with lease := 2 } (.fresh s) = .block := by decide
example : action { x with tree := "other" } (.fresh s) = .block := by decide
example : action x (.fresh { s with currentOwner := false }) = .block := by decide
example : action x (.fresh { s with singleTask := false }) = .block := by decide
end LungSpec.TaskAcceptance
end
