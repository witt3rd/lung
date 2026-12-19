import LungSpec.AcceptanceStore
import LungSpec.WorkSteps
import LungSpec.WorkOutcome
import LungSpec.OrchestrateLanderRead

/-! Independent acceptance request §§2–5: the supervisor chooses the assessor and
private checkout. Only its authenticated ledger row supplies verdict and binding.
The assessor is a trusted port responsible for sandbox, scope and validated pin;
its response carries identities only, never a publication command or verdict. -/
namespace LungSpec.AcceptanceEntry
open LeanJson.Compat LungSpec.TaskAcceptance LungSpec.WorkSteps

/-- Request §2: the trusted service client receives delivery coordinates only.
Never give it the supervisor environment, report file, or arbitrary claim body.
The client must resolve its own service identity and authenticate the delivery. -/
structure Delivery where
  project : String
  task : String
  message : Nat
  generation : Nat
  queue : String
  holder : String

def delivery (claim : Json) (queue holder : String) : Option Delivery := do
  let body ← WorkRun.member claim "body"
  let project ← strKey body "project"
  let task ← strKey claim "claimed"
  let message ← natKey claim "msg"
  let generation ← natKey claim "gen"
  guard (![project, task, queue, holder].any String.isEmpty && message > 0 && generation > 0)
  return ⟨project, task, message, generation, queue, holder⟩

def Delivery.request (d : Delivery) : Json :=
  Json.mkObj [("project", Json.str d.project), ("task", Json.str d.task),
    ("message", toJson d.message), ("generation", toJson d.generation),
    ("queue", Json.str d.queue), ("holder", Json.str d.holder)]

def assessorProcess (client : String) (d : Delivery) : IO.Process.SpawnArgs :=
  { cmd := "/usr/bin/env", cwd := some "/",
    args := #["-i", "LUNG_ACCEPTANCE_REQUEST=" ++ d.request.compress, client] }

/-- No inherited environment entries can be forwarded by the argument builder;
`env -i` semantics and OS isolation are deployment premises. -/
theorem assessor_args (client : String) (d : Delivery) :
    (assessorProcess client d).args = #["-i", "LUNG_ACCEPTANCE_REQUEST=" ++ d.request.compress, client] := rfl

structure Ticket where
  receipt : String
  candidate : String
  base : String
  tree : String

def ticket (code : UInt32) (raw : String) : Option Ticket := do
  guard (code == 0)
  let j ← parseJson raw
  let s ← (OrchestrateLanderRead.Summary.ofJson j).toOption
  guard (s.result == .validated && s.exit == 0)
  let c ← s.sha
  let base ← strKey j "validated_base"
  let tree ← strKey j "validated_tree"
  let receipt ← strKey j "receipt_id"
  guard (![c,base,tree,receipt].any String.isEmpty)
  return ⟨receipt,c,base,tree⟩

/-- The claim is not authority for a verdict or a target. Bind the database read
also to the supervisor's project, task, generation and validated object IDs. -/
def lookup : String :=
  "select (to_jsonb(b) || jsonb_build_object('run_id',r.run_id,'environment',r.environment_digest," ++
  "'verdict',r.verdict,'issuer_actual',r.issued_by,'evidence',r.evidence_digest," ++
  "'issued',floor(extract(epoch from r.issued_at))::bigint,'expires',floor(extract(epoch from r.expires_at))::bigint," ++
  "'clock',floor(extract(epoch from clock_timestamp()))::bigint))::text " ++
  "from lung_acceptance.receipts r join lung_acceptance.bindings b using(binding_id) " ++
  "join lung.projects p on p.project_id=b.project_id join lung.items i on i.item_id=b.item_id and i.project_id=b.project_id " ++
  "where r.receipt_id=:'receipt' and b.requirement='required' and p.slug=:'project' and b.item_id::text=:'task' " ++
  "and r.commit_oid=:'candidate' and r.tree_oid=:'tree' and r.base_oid=:'base' and r.lease_generation=:'lease' " ++
  "and not exists(select 1 from lung_acceptance.revocations v where v.receipt_id=r.receipt_id);"

def queryArgs (claim : Json) (t : Ticket) : Option (List (String × String)) := do
  let body ← WorkRun.member claim "body"
  let project ← strKey body "project"
  let task ← strKey claim "claimed"
  let lease ← natKey claim "gen"
  return [("receipt",t.receipt),("candidate",t.candidate),("tree",t.tree),("base",t.base),
    ("task",task),("project",project),("lease",toString lease)]

/-- Only a typed negative from the designated issuer produces a repair report.
No private fixture, raw runner output or per-field mismatch crosses this port. -/
def negativeReport (row : String) : Option Json := do
  let j ← parseJson row
  guard ((← strKey j "issuer_actual") == (← strKey j "issuer"))
  match ← strKey j "verdict" with
  | "rejected" => some (WorkOutcome.poolEnd "acceptanceRejected")
  | "unavailable" => some (WorkOutcome.poolEnd "acceptanceUnavailable")
  | "stale" => some (WorkOutcome.poolEnd "acceptanceStale")
  | _ => none

def assessment (claim : Json) (t : Ticket) (holder queue raw : String) : Option Assessment := do
  let j ← parseJson raw
  let str := strKey j
  let num := natKey j
  let x : Subject := ⟨← str "tenant_id", ← str "project_id", ← str "repository", ← str "target_ref",
    ← str "item_id", ← num "generation", ← str "run_id", ← natKey claim "gen", t.base,t.candidate,t.tree⟩
  let b : Binding := ⟨x, ← str "owner_id", ← str "policy_id", ← num "revision", ← str "policy_digest",
    ← str "scope_digest", ← str "packet_digest", ← str "runner_digest", ← str "environment", ← str "limits_digest", ← str "issuer"⟩
  guard ((← str "verdict") == "passed")
  let r : Receipt := ⟨b, ← str "issuer_actual", ← num "issued", ← num "expires", ← str "evidence", .passed⟩
  return ⟨⟨x,.required b,← num "clock",true,true,true,true,some r,false⟩, ← str "binding_id",t.receipt,queue,← natKey claim "msg",holder⟩

/-- Exact `git ls-remote --refs` output. Any ambiguity is unknown, not moved. -/
def observed (x : Subject) (code : UInt32) (raw : String) : RemoteEvidence :=
  if code == 0 && raw == x.commit ++ "\trefs/heads/" ++ x.target ++ "\n" then .tip x.commit else .unavailable

/-- One supervisor-managed clone per attempt, using origin and the bound target.
The trusted lander installation must enforce that same remote and target. -/
def checkoutMatches (x : Subject) (url tree : IO.Process.Output) : Bool :=
  url.exitCode == 0 && url.stdout == x.repo ++ "\n" && tree.exitCode == 0 &&
    tree.stdout == x.tree ++ "\n" && !x.repo.isEmpty && !x.target.isEmpty

def absolute (p : Option String) : Option String := do
  let path ← p
  guard (path.toList.head? == some '/')
  return path

def report (candidate : String) : Option Observation → Option Json
  | some .landed => some (Json.mkObj [("outcome",Json.mkObj [("outcome","done"),("citations",Json.arr #[])]),
      ("landed",Json.str candidate)])
  | some .unknown | none => none
  | some .moved => some (WorkOutcome.poolEnd "acceptanceStale")

theorem unknown_no_report (c : String) : report c (some .unknown) = none := rfl
example : ticket 1 "{}" = none := rfl
example : absolute (some "./runner") = none := by decide
example : absolute (some "/runner") = some "/runner" := by decide

/-- §5: success reports are impossible for unknown, moved or blocked attempts. -/
theorem report_landed (c : String) (o : Option Observation)
    (h : report c o = report c (some .landed)) : o = some .landed := by
  have hn : report c (some .moved) ≠ report c (some .landed) := by
    intro he
    have hx := congrArg (fun r => r.bind (fun j => strKey j "landed")) he
    change (none : Option String) = some c at hx
    contradiction
  cases o with
  | none => contradiction
  | some v => cases v <;> first | rfl | exact (hn h).elim | contradiction

example : report "C" (some .landed) = report "C" (some .landed) := rfl
end LungSpec.AcceptanceEntry
