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
  "begin; lock table lung_acceptance.project_policies, lung_acceptance.bindings, " ++
  "lung_acceptance.revocations, lung_acceptance.receipts in share mode; " ++
  "select lung_acceptance.reserve(:'receipt',:'binding',:'tenant',:'project',:'item',:'generation'," ++
  ":'run',:'queue',:'message',:'lease',:'holder',:'base',:'candidate',:'tree',:'environment') " ++
  "from lung_acceptance.bindings b join lung_acceptance.receipts r using(binding_id) " ++
  "where b.binding_id=:'binding' and r.receipt_id=:'receipt' and b.repository=:'repository' " ++
  "and b.target_ref=:'target' and b.owner_id=:'owner' and b.policy_id=:'policy' " ++
  "and b.revision=:'revision' and b.policy_digest=:'policy_digest' and b.scope_digest=:'scope' " ++
  "and b.packet_digest=:'packet' and b.runner_digest=:'runner' and b.limits_digest=:'limits' " ++
  "and b.issuer::text=:'issuer' and r.evidence_digest=:'evidence' " ++
  "and r.issued_at >= (select p.recorded_at from lung_acceptance.project_policies p " ++
  "where p.project_id=b.project_id and p.tenant_id=b.tenant_id order by p.revision desc limit 1) " ++
  "and not exists (select 1 from lung_acceptance.project_policies p where p.project_id=b.project_id " ++
  "and p.tenant_id<>b.tenant_id); commit;"

def parameters (a : Assessment) (x : Subject) (b : Binding) : List (String × String) :=
  [("receipt", a.receiptId), ("binding", a.bindingId), ("tenant", x.tenant), ("project", x.project),
   ("item", x.task), ("generation", toString x.generation), ("run", x.attempt), ("queue", a.queue),
   ("message", toString a.message), ("lease", toString x.lease), ("holder", a.holder),
   ("base", x.base), ("candidate", x.commit), ("tree", x.tree), ("environment", b.environmentDigest),
   ("repository", x.repo), ("target", x.target), ("owner", b.owner), ("policy", b.policy),
   ("revision", toString b.revision), ("policy_digest", b.policyDigest), ("scope", b.scopeDigest),
   ("packet", b.packetDigest), ("runner", b.runnerDigest), ("limits", b.limitsDigest),
   ("issuer", b.issuer), ("evidence", (a.snapshot.authenticatedDurable.map (·.evidence)).getD "")]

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

/-- An unrelated later tip cannot prove non-delivery. `diverged` requires a
trusted negative ancestry check against the fetched branch, not just inequality. -/
inductive RemoteEvidence where
  | tip (oid : String)
  | diverged (oid : String)
  | unavailable

def classify (x : Subject) : RemoteEvidence → Observation × String
  | .unavailable => (.unknown, "")
  | .tip oid => if oid = x.commit ∧ oid ≠ "" then (.landed, oid) else (.unknown, oid)
  | .diverged oid => if oid = x.commit ∨ oid = x.base ∨ oid = "" then (.unknown, oid) else (.moved, oid)

def observationSql : String :=
  "insert into lung_acceptance.observations(receipt_id,outcome,observed_oid) " ++
  "select i.receipt_id, :'outcome', nullif(:'oid','') from lung_acceptance.intents i " ++
  "join lung_acceptance.receipts r using(receipt_id) where i.receipt_id=:'receipt' " ++
  "and r.binding_id=:'binding' and r.commit_oid=:'candidate' returning 'recorded';"

def recorded (o : Observation) (answer : Option String) : Observation :=
  if answer = some "recorded" then o else .unknown

structure Coordinator (m : Type → Type) where
  query : String → List (String × String) → m (Option String)
  push : List String → m Unit
  observe : Subject → m RemoteEvidence

/-- The query port returns `fresh` only after commit, never from an open transaction.
The transport has no path from a failed reservation to an ordinary push. -/
def coordinatorPorts {m : Type → Type} [Monad m] (p : Coordinator m) (a : Assessment) : ReleasePorts m where
  reserve x := do
    let some args := reservationRequest x a | return .unavailable
    return reservationOf a (← p.query reserveSql args)
  push := p.push
  observe x := do
    let (o, oid) := classify x (← p.observe x)
    let outcome := match o with | .landed => "landed" | .moved => "moved" | .unknown => "unknown"
    return recorded o (← p.query observationSql [("receipt", a.receiptId), ("binding", a.bindingId),
      ("candidate", x.commit), ("outcome", outcome), ("oid", oid)])

theorem observation_loss (o : Observation) : recorded o none = .unknown := by cases o <;> rfl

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
example : classify x (.tip "C") = (.landed, "C") := by decide
example : classify x (.tip "later") = (.unknown, "later") := by decide
example : classify x (.diverged "B") = (.unknown, "B") := by decide
example : classify x (.diverged "other") = (.moved, "other") := by decide
end LungSpec.TaskAcceptance
end
