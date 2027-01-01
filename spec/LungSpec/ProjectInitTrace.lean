import LungSpec.ProjectInitMandate
import LungSpec.QueueCli

/-! Product practice, database-publication.md, “Hand off only an authorized gap”:
trace current checklist work in both directions without deriving acceptance.
The SQL port supplies project-local rows in one snapshot. A historical ID
match is a lead only; even a named story is not proof of historical intent. -/
namespace LungSpec.MandateTrace
open LeanJson.Compat

abbrev Lookup := QueueCli.TraceKey

private def str (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
private def rows (j : Json) (k : String) :=
  ((j.getObjValD k).getArr?.toOption.getD #[]).toList

/-- An explicit checklist reference supersedes the old equal-ID convention.
A malformed explicit reference never falls back to matching the deliverable. -/
def named (d : Json) (id : String) : Bool :=
  if (d.getObjVal? "story_id").isOk then str d "story_id" == id else str d "id" == id

theorem explicit_only (d : Json) (id : String) (h : (d.getObjVal? "story_id").isOk = true) :
    named d id = true ↔ str d "story_id" = id := by simp [named,h]

private def exampleLink := Json.mkObj [("story_id",.str "S"),("id",.str "D")]
#guard (exampleLink.getObjVal? "story_id").isOk && named exampleLink "S" && !named exampleLink "D"
#guard !named (Json.mkObj [("story_id",.null),("id",.str "D")]) "D"

/-- Only a recorded landing with a full exact commit supports reverse lookup.
The returned SHA is an outcome claim, not independent recipient verification. -/
def landed (attempt : Json) (sha : String) : Bool :=
  ReviewLaunch.oid sha && str attempt "outcome" == "landed" && str attempt "commit" == sha

theorem landed_iff (a : Json) (s : String) : landed a s = true ↔
    ReviewLaunch.oid s = true ∧ str a "outcome" = "landed" ∧ str a "commit" = s := by
  simp [landed,and_assoc]

private def sha1 := "0123456789012345678901234567890123456789"
#guard landed (Json.mkObj [("outcome",.str "landed"),("commit",.str sha1)]) sha1
#guard !landed (Json.mkObj [("outcome",.str "blocked"),("commit",.str sha1)]) sha1

/-- Both directions use the very same edges. The current goal and the
published epic's historical initiative reference must also agree. -/
def related (goal : String) (epic story work : Json) : Bool :=
  str work "goal_id" == goal && named (work.getObjValD "criterion") (str story "id") &&
    (rows epic "history").any fun h => str h "initiative_id" == str work "initiative_id"

def select (byKey : Lookup) (key goal : String) (epic story : Json) (work : List Json) :=
  work.filter fun w => related goal epic story w && match byKey with
    | .story => str story "id" == key
    | .item => str w "item_id" == key
    | .commit => (rows w "attempts").any (landed · key)

theorem lookup_in_story (how : Lookup) (key goal : String) (e s : Json) (ws : List Json) :
    select how key goal e s ws ⊆ select .story (str s "id") goal e s ws := by
  intro w hw
  simp only [select,List.mem_filter,Bool.and_eq_true] at hw ⊢
  exact ⟨hw.1, hw.2.1, by simp⟩

/-- Preserve an empty forward journey, but never invent a reverse edge. -/
def render (byKey : Lookup) (key pid raw : String) : Except String Json := do
  let doc ← Json.parse raw
  let state ← doc.getObjVal? "state"
  let card ← state.getObjVal? "mandate"
  unless str state "project_id" == pid && Mandate.valid state card &&
      ["revision","mission_blob","stories_blob"].all (fun k => ReviewLaunch.oid (str card k)) do
    throw "invalid project or mandate"
  let work := (← (← doc.getObjVal? "work").getArr?).toList
  let mut paths := #[]
  for (goal,g) in (← (← card.getObjVal? "goals").getObj?).toList do
    for e in rows g "epics" do
      for s in rows e "stories" do
        let hits := select byKey key goal e s work
        if !hits.isEmpty || (byKey == .story && str s "id" == key) then
          paths := paths.push (Json.mkObj [("goal_id",.str goal),("objective",g.getObjValD "objective"),
            ("results",e.getObjValD "results"),("epic_id",e.getObjValD "id"),("story",s),
            ("work",.arr hits.toArray)])
  if paths.isEmpty then throw "no matching current story path"
  return Json.mkObj [("project_id",.str pid),("mission",state.getObjValD "mission"),
    ("revision",card.getObjValD "revision"),("stories_blob",card.getObjValD "stories_blob"),
    ("paths",.arr paths)]

/-- Archive and outcome share the pool message and generation. No join on
free-form reports, abbreviated commit, or unscoped item names. Missing or
stale attempts stay absent. Marks are separate from the editorial verdict. -/
def sql := r#"with archived as materialized (
 select a.message,a.msg_id,o.gen,o.body from pgmq.a_pool a join lung.outcome o
 on o.q='pool' and o.msg_id=a.msg_id and o.gen=a.read_ct
 where a.message->'project_id'=to_jsonb(:'pid'::uuid) and a.message ? 'criterion_revision'
) select jsonb_build_object('state',("# ++ Mandate.snapshot ++ r#"),'work',coalesce((
select jsonb_agg(jsonb_build_object('goal_id',g.goal_id,'initiative_id',i.initiative_id,
 'initiative',i.slug,'initiative_status',i.status,'item_id',t.item_id,'item',t.slug,'item_status',t.status,
 'criterion_revision',i.criterion_revision,'criterion',d,'link',case when d ? 'story_id' then 'explicit' else 'same_id_only' end,
 'lineage',array(select jsonb_build_object('supersedes',l.supersedes_item_id,'resolved_by_item',l.resolved_by_item_id,
   'resolved_by_commit',l.resolved_by_commit) from lung.item_lineage l where l.item_id=t.item_id
   and not exists(select from unnest(array[l.supersedes_item_id,l.resolved_by_item_id]) ref where ref is not null
     and not exists(select from lung.items peer where peer.project_id=p.project_id and peer.item_id=ref)) order by l.lineage_id),
 'marks',array(select jsonb_build_object('id',m.mark_id,'status',m.status,'commit',m.commit_sha)
   from lung.deliverable_marks m where m.initiative_id=i.initiative_id and m.deliverable_id=t.deliverable_id
   and m.criterion_revision=i.criterion_revision order by m.recorded_at,m.mark_id),
 'attempts',array(select jsonb_build_object('message',a.msg_id,'generation',a.gen,'outcome',a.body->'outcome',
   'kind',a.body->'kind','commit',a.body->'landedCommit','spent_pico',a.body->'spentPico','spent_exact',a.body->'spentExact')
   from archived a where a.message->'item_id'=to_jsonb(t.item_id) and a.message->'project'=to_jsonb(p.slug)
   and a.message->'goal'=to_jsonb(g.slug) and a.message->'initiative'=to_jsonb(i.slug)
   and a.message->'id'=to_jsonb(t.slug) and a.message->'criterion_revision'=to_jsonb(i.criterion_revision)
   and a.message->'done_when'=d->'done_when' and a.body->'project'=to_jsonb(p.slug)
   and a.body->'id'=to_jsonb(t.slug) order by a.msg_id)) order by t.item_id)
from lung.projects p join lung.goals g using(project_id)
join lung.initiatives i using(project_id,goal_id) join lung.items t using(project_id,initiative_id)
cross join lateral (select case when jsonb_typeof(i.deliverables)='array' then i.deliverables else '[]'::jsonb end as criteria) cl
cross join lateral jsonb_array_elements(cl.criteria) d
where p.project_id=:'pid'::uuid and i.criterion_revision is not null and t.deliverable_id<>'' and d->'id'=to_jsonb(t.deliverable_id)
 and jsonb_typeof(d->'done_when')='string' and d->>'done_when'<>''
 and (select count(*) from jsonb_array_elements(cl.criteria) x where x->'id'=d->'id')=1
),'[]'::jsonb))"#

end LungSpec.MandateTrace
