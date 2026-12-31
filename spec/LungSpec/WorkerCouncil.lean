import LungSpec.CouncilSelection
import LungSpec.WorkerPolicy

/-! Story 1.2.5. On the operator-profile LAN an assigned council is separate
from beneficiary acceptance. Only operator history sets the project catalog
and author grant. Executables come from the supervisor, never the queue. -/
namespace LungSpec.WorkerCouncil
open LeanJson.Compat InlineAcceptance

/-- The absence of a project policy is explicit. An enrolled project with no
matching current grant or lease returns no row, not an exemption. JSON null
is a refusal. Only first deliveries spend a named grant; no retry authority. -/
def query : String := "
with project as (
 select p.project_id,p.slug,
   (select h.payload->'review_council' from lung.project_provider_history h
    where h.project_id=p.project_id and h.payload ? 'review_council'
    order by h.version desc,h.recorded_at desc limit 1) as council,
   (select h.payload->'task_budget'->'assignments'->:'item' from lung.project_provider_history h
    where h.project_id=p.project_id and h.payload ? 'task_budget'
    order by h.version desc,h.recorded_at desc limit 1) as terms
 from lung.projects p where p.slug=:'project' and p.status='active'
)
select 'unconfigured' from project where council is null
union all
select jsonb_build_object('policy',p.council,'author',p.terms->'review_author',
  'body',q.message,'delivery',jsonb_build_object('message',q.msg_id,'generation',q.read_ct,
  'project',p.slug,'task',i.slug))::text
from project p join lung.items i on i.project_id=p.project_id and i.slug=:'item'
join lung.initiatives n on n.initiative_id=i.initiative_id and n.project_id=p.project_id
join pgmq.q_pool q on q.message->>'item_id'=i.item_id::text and q.message->>'id'=i.slug
join lung.hold l on l.q='pool' and l.msg_id=q.msg_id and l.gen=q.read_ct
where session_user::text='h_'||l.host and q.vt>clock_timestamp() and q.read_ct=1
 and p.terms->>'kind' in ('impl','salvage') and p.terms->>'project'=p.slug
 and p.terms->>'review_revision'=p.council->>'revision'
 and p.terms->>'deliverable_id'=i.deliverable_id and n.status='active'
 and i.status in ('queued','claimed') and q.message->'retries'='0'::jsonb
 and p.terms->>'criterion_revision'=n.criterion_revision::text
 and q.message->>'criterion_revision'=n.criterion_revision::text
 and q.message->>'project_id'=p.project_id::text and q.message->>'project'=p.slug
 and q.message->'fuse_usd'=p.terms->'fuse_usd' and q.message->'allowance_usd'=p.terms->'allowance_usd'"

inductive Enrollment where
  | absent
  | required (policy : String)
  | refused
  deriving DecidableEq

def absolute (s : Option String) : Option String := s.filter (·.startsWith "/")

/-- Reconstruct from a closed field list. A malformed or partial automatic
policy cannot degrade to a fixed roster or inherit a candidate command. -/
def bind (body : Json) (delivery row : String) (selector reviewer : Option String) : Option String := do
  let j ← (Json.parse row).toOption
  let expected ← (Json.parse delivery).toOption
  guard (WorkerPolicy.sameDelivery expected (← (j.getObjVal? "delivery").toOption) body
    (← (j.getObjVal? "body").toOption))
  let p ← (j.getObjVal? "policy").toOption
  let raw := (Json.mkObj [("revision", ← (p.getObjVal? "revision").toOption),
    ("author", ← (j.getObjVal? "author").toOption), ("roles", ← (p.getObjVal? "roles").toOption),
    ("required", ← (p.getObjVal? "required").toOption), ("selector", .str (← absolute selector)),
    ("command", .str (← absolute reviewer))]).compress
  let _ ← CouncilSelection.rules raw
  return raw

def enrollment (body : Json) (delivery row selector reviewer lander : Option String) : Enrollment :=
  match row, delivery, absolute lander with
  | some "unconfigured", _, _ => .absent
  | some r, some d, some _ => ((bind body d r selector reviewer).map Enrollment.required).getD .refused
  | _, _, _ => .refused

theorem absent_iff (body : Json) (d r s w l : Option String) :
    enrollment body d r s w l = .absent ↔ r = some "unconfigured" := by
  unfold enrollment
  split <;> simp_all
  all_goals cases bind body _ _ s w <;> simp_all

theorem required_bound (body : Json) (d r s w l : Option String) (p : String)
    (h : enrollment body d r s w l = .required p) :
    ∃ row task path, r = some row ∧ d = some task ∧ absolute l = some path ∧
      bind body task row s w = some p := by
  unfold enrollment at h
  split at h <;> simp_all
  cases hb : bind body _ _ s w <;> simp_all

/-- Startup authority, not a review verdict. Hand policy to withCouncil;
CouncilPort.collect and Council.receive check the *later* judgments. -/
structure Exact where
  delivery : String
  lander : String
  assessment : Option Gate
  council : Option String

def exactRoute (request review assessor lander policy : Option String) : Option Exact := do
  let accepted ← request.mapM fun d => gateOf (some d) assessor lander
  let d ← request <|> review
  guard (!d.isEmpty && review.all (· == d))
  let path ← absolute lander
  match policy with
  | some raw =>
    let _ ← CouncilSelection.rules raw
    return ⟨d,path,accepted,some raw⟩
  | none =>
    guard review.isNone
    return ⟨d,path,accepted,none⟩

theorem missing_assessor (d : String) (other l p : Option String) :
    exactRoute (some d) other none l p = none := rfl

theorem missing_policy (d : String) (a l : Option String) :
    exactRoute none (some d) a l none = none := by
  simp [exactRoute, guard, failure, Option.mapM, Bind.bind]

theorem preserved (request review assessor lander policy : Option String) (g : Exact)
    (h : exactRoute request review assessor lander policy = some g) :
    g.council = policy ∧ review.all (· == g.delivery) = true ∧
    (review.isSome → policy.isSome) ∧
    (∀ d, request = some d → ∃ k, gateOf (some d) assessor lander = some k ∧ g.assessment = some k) := by
  simp only [exactRoute, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨acc, ha, d, _, _, ok, path, _, rest⟩ := h
  have eq : review.all (· == d) = true := by unfold guard at ok; split at ok <;> simp_all
  have keep : ∀ x, request = some x → ∃ k, gateOf (some x) assessor lander = some k ∧ acc = some k := by
    intro x hx; subst request; simp [Option.mapM] at ha
    obtain ⟨k,hk,hacc⟩ := ha; exact ⟨k,hk,hacc.symm⟩
  cases policy with
  | none =>
    cases review <;> simp [guard, failure] at rest
    subst g; exact ⟨rfl,rfl,by simp,keep⟩
  | some raw =>
    cases hr : CouncilSelection.rules raw <;> simp [hr] at rest
    subst g; exact ⟨rfl,eq,by simp,keep⟩

#guard (exactRoute (some "d") none (some "/a") (some "/l") none).isSome

private def sample := "{\"author\":\"a\",\"policy\":{\"revision\":\"r\",\"roles\":[\"proof\"],\"required\":[]},\"body\":{},\"delivery\":{}}"
#guard (bind (Json.mkObj []) "{}" sample (some "/select") (some "/review")).isSome
#guard (do
  let p ← bind (Json.mkObj []) "{}" sample (some "/select") (some "/review")
  let g ← exactRoute none (some "d") none (some "/land") (some p)
  return g.assessment.isNone) == some true
#guard (do
  let p ← bind (Json.mkObj []) "{}" sample (some "/select") (some "/review")
  let g ← exactRoute (some "d") (some "d") (some "/assess") (some "/land") (some p)
  return g.assessment.isSome && g.council == some p) == some true
#guard (exactRoute (some "d") (some "other") (some "/a") (some "/l") none).isNone
#guard (exactRoute (some "d") none (some "/a") (some "/l") (some "{}")).isNone
#guard (bind .null "{}" sample (some "/select") (some "/review")).isNone
#guard (bind (Json.mkObj []) "{}" sample none (some "/review")).isNone
#guard enrollment .null none none none none none == .refused
#guard enrollment .null none (some "unconfigured") none none none == .absent
end LungSpec.WorkerCouncil
