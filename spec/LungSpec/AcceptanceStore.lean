module
public import LungSpec.AcceptanceRelease

/-! Independent task acceptance §§3–5. Only the trusted coordinator may construct
an assessment from authenticated storage and (independently) the validated tree.
The database performs the final lease, time and revocation check at reservation.
An ambiguous store response never authorizes a second push. -/
@[expose] public section
namespace LungSpec.TaskAcceptance

structure Assessment where
  snapshot : Snapshot
  bindingId : String
  receiptId : String
  queue : String
  message : Nat
  holder : String

def reserveSql : String :=
  "select lung_acceptance.reserve(:'receipt',:'binding',:'tenant',:'project',:'item',:'generation'," ++
  ":'run',:'queue',:'message',:'lease',:'holder',:'base',:'candidate',:'tree',:'environment');"

def parameters (a : Assessment) (x : Subject) (b : Binding) : List (String × String) :=
  [("receipt", a.receiptId), ("binding", a.bindingId), ("tenant", x.tenant), ("project", x.project),
   ("item", x.task), ("generation", toString x.generation), ("run", x.attempt), ("queue", a.queue),
   ("message", toString a.message), ("lease", toString x.lease), ("holder", a.holder),
   ("base", x.base), ("candidate", x.commit), ("tree", x.tree), ("environment", b.environmentDigest)]

/-- Do not consume a receipt when the ordinary gates, scope, or exact binding failed.
Exemption is not authority to use the independent publication channel. -/
def reservationRequest (x : Subject) (a : Assessment) : Option (List (String × String)) :=
  match a.snapshot.requirement with
  | .required b => if a.snapshot.subject = x ∧ authorize a.snapshot = true then
      some (parameters a x b) else none
  | _ => none

def reservationOf (a : Assessment) : Option String → Reservation
  | some "fresh" => .fresh a.snapshot
  | some "existing" => .existing
  | _ => .unavailable

structure Coordinator (m : Type → Type) where
  query : String → List (String × String) → m (Option String)
  push : List String → m Unit
  observe : Subject → m Observation

/-- The query port returns `fresh` only after commit, never from an open transaction.
The transport has no path from a failed reservation to an ordinary push. -/
def coordinatorPorts {m : Type → Type} [Monad m] (p : Coordinator m) (a : Assessment) : ReleasePorts m where
  reserve x := do
    let some args := reservationRequest x a | return .unavailable
    return reservationOf a (← p.query reserveSql args)
  push := p.push
  observe := p.observe

theorem absent_blocks (a : Assessment) (x : Subject) :
    action x (reservationOf a none) = .block := rfl

theorem duplicate_reconciles (a : Assessment) (x : Subject) :
    action x (reservationOf a (some "existing")) = .reconcile := rfl

/-- No SQL request for a worker-selected substitute revision, even with a valid pass. -/
theorem request_subject (x : Subject) (a : Assessment) (args : List (String × String))
    (h : reservationRequest x a = some args) : a.snapshot.subject = x ∧ authorize a.snapshot = true := by
  unfold reservationRequest at h
  split at h <;> try contradiction
  split at h
  · assumption
  · contradiction

private def x : Subject := ⟨"t", "p", "r", "ref", "task", 1, "a", 1, "B", "C", "T"⟩
private def b : Binding := ⟨x, "owner", "policy", 1, "d", "scope", "packet", "runner", "env", "limits", "issuer"⟩
private def a : Assessment := ⟨⟨x, .required b, 2, true, true, true, true,
  some ⟨b, "issuer", 1, 3, "evidence", .passed⟩, false⟩, "binding", "receipt", "queue", 1, "holder"⟩
example : reservationRequest x a = some (parameters a x b) := rfl
example : reservationRequest {x with commit := "other"} a = none := by decide
example : action x (reservationOf a (some "passed")) = .block := rfl
end LungSpec.TaskAcceptance
end
