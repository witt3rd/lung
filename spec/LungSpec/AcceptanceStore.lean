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
  reserved : Bool := false

def reserveSql : String :=
  "begin; select lung_acceptance.reserve_checked(:'receipt',:'binding',:'run',:'queue',:'message'," ++
  ":'lease',:'holder',:'base',:'candidate',:'tree',jsonb_build_object(" ++
  "'tenant',:'tenant','project',:'project','item',:'item','generation',:'generation'::bigint," ++
  "'repository',:'repository','target',:'target','owner',:'owner','policy',:'policy'," ++
  "'revision',:'revision'::bigint,'policy_digest',:'policy_digest','scope',:'scope','packet',:'packet'," ++
  "'runner',:'runner','limits',:'limits','issuer',:'issuer','environment',:'environment','evidence',:'evidence')); commit;"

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
  "select lung_acceptance.observe_checked(:'receipt',:'binding',:'candidate',:'outcome',:'oid');"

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
    -- An existing intent only authorizes observation, even after expiry/revocation.
    if a.reserved then return .existing
    let some args := reservationRequest x a | return .unavailable
    return reservationOf a (← p.query reserveSql args)
  push := p.push
  observe x := do
    let (o, oid) := classify x (← p.observe x)
    let outcome := match o with | .landed => "landed" | .moved => "moved" | .unknown => "unknown"
    return recorded o (← p.query observationSql [("receipt", a.receiptId), ("binding", a.bindingId),
      ("candidate", x.commit), ("outcome", outcome), ("oid", oid)])

/-- Review 2 §2, cases 12/13: recovery only observes, irrespective of receipt
validity. It does not request a fresh grant or enter the push branch. -/
theorem recovery_only_observes {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : Coordinator m) (a : Assessment) (x : Subject) :
    release (coordinatorPorts p {a with reserved := true}) x =
      (do return some (← (coordinatorPorts p {a with reserved := true}).observe x)) := by
  simp [release, coordinatorPorts, action]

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
  some ⟨b, "issuer", 1, 3, "evidence", .passed⟩, false⟩, "binding", "receipt", "queue", 1, "holder", false⟩
example : reservationRequest x a = some (parameters a x b) := rfl
example : (coordinatorPorts (m := Id) ⟨fun _ _ => some "fresh", fun _ => (), fun _ => .unavailable⟩
    {a with reserved := true}).reserve x = .existing := rfl
example : reservationRequest {x with commit := "other"} a = none := by decide
example : action x (reservationOf a (some "passed")) = .block := rfl
example : classify x (.tip "C") = (.landed, "C") := by decide
example : classify x (.tip "later") = (.unknown, "later") := by decide
example : classify x (.diverged "B") = (.unknown, "B") := by decide
example : classify x (.diverged "other") = (.moved, "other") := by decide
end LungSpec.TaskAcceptance
end
