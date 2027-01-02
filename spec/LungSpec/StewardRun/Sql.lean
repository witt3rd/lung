import LeanJson.Compat
import LungSpec.ImpactOutcomes
import LungSpec.DirectionAdmission
import LungSpec.StewardAskPersist
import LungSpec.StewardPlanSubmit
import LungSpec.QueueCli

/-! # LungSpec.StewardRun.Sql: SQL templates and `-v` parameter bindings for `LungSpec.StewardRun`

Pure, total parameterised SQL queries/statements and named `psql` `-v` variable bindings
used by `Lung.Steward` (`Ports IO`) and proved in `LungSpec.StewardRun`:

- `uuidFromTag` and `WorkDeliverable` (re-exported into `LungSpec.StewardRun`)
- `insertImpactOutcomeSql` / `impactOutcomeVars`
- Read queries: `selectGoalsSql`, `selectInitiativesSql`, `selectItemsSql`, `selectAsksSql`,
  `selectCursorSql`, `selectSeenWakesSql`, `selectProjectBudgetSql`, `selectFreeSlotsSql`
- Ask/item/initiative/deliverable/incident/host/cursor statements and bindings:
  `askPersistVars`, `updateItemStatusSql`, `completeInitiativeSql`, `parkInitiativeNextStepSql`,
  `createRetryItemSql`, `createRetryItemVars`, `createPlannedItemSql`, `createPlannedItemVars`,
  `addPlannedItemDepSql`, `recordDeliverableSql`, `recordDeliverableVars`,
  `submitPlanProcSig`, `decodePlanSubmitHead`, `recordIncidentSql`, `drainHostSql`, `saveCursorSql`
- Key-shape and non-vacuity theorems (`askPersistVars_keys_and_flags`,
  `recordDeliverableVars_keys_and_itemId`, `witness_steward_sql_vars`,
  `decodePlanSubmitHead_none`).

Generic: no host, project, person, or vendor is named; everything is data. -/

namespace LungSpec.StewardRun

open LeanJson.Compat

/-- Pure, kernel-reducible deterministic UUID from a tag string (FNV-1a 64-bit). -/
def uuidFromTag (tag : String) : String :=
  let h := tag.toList.foldl (fun acc c => (acc * 1099511628211) ^^^ c.toNat) 14695981039346656037
  let hex (n w : Nat) : String :=
    let ds := Nat.toDigits 16 n
    let pad := List.replicate (w - ds.length) '0'
    String.ofList (pad ++ ds.take w)
  let a := hex (h % 0xffffffff) 8
  let b := hex ((h / 17 + 0x1234) % 0xffff) 4
  let c := "4" ++ hex ((h / 31 + 0x567) % 0xfff) 3
  let d := "8" ++ hex ((h / 53 + 0x89a) % 0xfff) 3
  let e := hex ((h * 6364136223846793005 + 1442695040888963407) % 0xffffffffffff) 12
  s!"{a}-{b}-{c}-{d}-{e}"

/-- Typed deliverable record inserted into `lung.work_deliverables`. -/
structure WorkDeliverable where
  itemId : Option String
  projectId : String
  commitSha : String
  commitSummary : String
  filesChanged : List String
  docsUpdated : List String
  unlockedItems : List String
  deriving DecidableEq, Repr

/-- Parameterised SQL for idempotently recording an `ImpactOutcomes.OutcomeFact` into `lung.impact_outcome`. -/
def insertImpactOutcomeSql : String :=
  "insert into lung.impact_outcome " ++
  "(outcome_id, decision_id, acting_agent, recorder_id, outcome_kind, commit_sha, image_digest, window_ref) " ++
  "values (:'outcome_id'::uuid, :'decision_id'::uuid, :'acting_agent', :'recorder_id', :'outcome_kind', " ++
  "nullif(:'commit_sha', ''), nullif(:'image_digest', ''), :'window_ref') " ++
  "on conflict (outcome_id) do nothing"

/-- Named psql `-v` bindings for `insertImpactOutcomeSql`. -/
def impactOutcomeVars (f : ImpactOutcomes.OutcomeFact) : List (String × String) :=
  [ ("outcome_id", uuidFromTag s!"outcome:{f.outcomeId}")
  , ("decision_id", f.decisionId)
  , ("acting_agent", f.actingAgent)
  , ("recorder_id", f.recorderId)
  , ("outcome_kind", f.kind.toName)
  , ("commit_sha", f.commitSha.getD "")
  , ("image_digest", f.imageDigest.getD "")
  , ("window_ref", f.windowRef.getD "") ]

/-! ## SQL templates and parameter bindings for `Ports` -/

/-- Goal-only logins and minimal queue installations retain their existing
projection. Never grant scope access to read the optional scorecard. A failed
query of an accessible table still fails rather than becoming an empty result. -/
def selectGoalsSql : String :=
  "select coalesce(has_table_privilege(to_regclass('lung.scopes'),'SELECT'),false) as has_scopes \\gset\n" ++
  "\\if :has_scopes\nwith project_scope as (select metadata from lung.scopes where project_id=:'project_id'::uuid and kind='project' and status='active')\n" ++
  "\\else\nwith project_scope as (select null::jsonb as metadata where false)\n\\endif\n" ++
  "select json_build_object('project_id',g.project_id,'goal_id',g.goal_id,'slug', g.slug, 'title', g.title, 'metric', g.metric, 'priority', g.priority, 'target', g.target, " ++
  "'scorecard', (select jsonb_build_object('mission',metadata->>'problem_statement', " ++
  "'revision',metadata->'mandate'->>'revision','stories_blob',metadata->'mandate'->>'stories_blob', " ++
  "'mission_blob',metadata->'mandate'->>'mission_blob','objective',metadata->'mandate'->'goals'->(g.goal_id::text)) " ++
  "from project_scope where metadata->'mandate'->'goals' ? g.goal_id::text), " ++
  "'initiatives', (select json_object_agg(i.slug,i.status order by i.slug) from lung.initiatives i " ++
  "where i.project_id=g.project_id and i.goal_id=g.goal_id))::text from lung.goals g " ++
  "where g.project_id = :'project_id'::uuid and g.slug <> 'unassigned' and to_jsonb(g)->>'horizon' is distinct from 'archived' order by g.priority, g.slug"

/-- Parameterised SQL query for active `lung.initiatives` joined with `lung.goals`. -/
def selectInitiativesSql : String :=
  "select json_build_object('initiative_id', i.initiative_id::text, 'slug', i.slug, 'title', i.title, " ++
  "'criterion_revision',to_jsonb(i)->'criterion_revision', 'waiting_on_kind', i.waiting_on_kind, " ++
  "'summary', i.summary, 'deliverables', coalesce(to_jsonb(i)->'deliverables','[]'::jsonb), 'status', i.status, 'next_step', i.next_step, 'next_step_note', i.next_step_note, " ++
  "'priority', i.priority, 'goal_slug', coalesce(g.slug, ''), 'goal_title', coalesce(g.title, ''), " ++
  "'goal_priority', coalesce(g.priority, 0))::text " ++
  "from lung.initiatives i left join lung.goals g on g.goal_id = i.goal_id " ++
  "where i.project_id = :'project_id'::uuid and i.status = 'active' and coalesce(i.waiting_on_kind, 'none') <> 'ask' order by coalesce(g.priority, 0), i.priority, i.slug"

/-- Parameterised SQL query for `lung.items` joined with `lung.item_deps`, `lung.initiatives`, and `lung.goals`. -/
def selectItemsSql : String :=
  "select json_build_object('item_id', i.item_id::text, 'slug', i.slug, 'title', i.title, " ++
  "'files', coalesce(to_json(i.files), '[]'::json), " ++
  "'deliverable_id',to_jsonb(i)->'deliverable_id', 'criteria', case when to_jsonb(i)->>'deliverable_id' is not null then array(" ++
  "select d->'done_when' from jsonb_array_elements(to_jsonb(ini)->'deliverables') d " ++
  "where d->'id' = to_jsonb(i)->'deliverable_id') end, " ++
  "'deps', coalesce((select json_agg(d_it.slug order by d_it.slug) from lung.item_deps d join lung.items d_it on d_it.item_id = d.depends_on_item_id where d.item_id = i.item_id), '[]'::json), " ++
  "'priority', i.priority, 'status', i.status, 'initiative_active', coalesce(ini.status = 'active', true), " ++
  "'initiative_id', coalesce(i.initiative_id::text, ''), 'initiative_slug', coalesce(ini.slug, ''), " ++
  "'goal_slug', coalesce(g.slug, ''))::text " ++
  "from lung.items i left join lung.initiatives ini on ini.initiative_id = i.initiative_id " ++
  "left join lung.goals g on g.goal_id = ini.goal_id " ++
  "where i.project_id = :'project_id'::uuid order by i.priority, i.slug"

/-- Parameterised SQL query for `lung.asks`. -/
def selectAsksSql : String :=
  "select json_build_object('ask_id', ask_id::text, 'question', question, 'reason_code', reason_code, 'status', status, 'priority_rank', priority_rank, 'thread_key', thread_key)::text from lung.asks where project_id = :'project_id'::uuid order by priority_rank, ask_id"

/-- Parameterised SQL query for `lung.steward_cursors`. -/
def selectCursorSql : String :=
  "select json_build_object('at_us', (extract(epoch from last_seen_outcome_at) * 1000000)::bigint, 'msg_id', last_seen_outcome_msg_id, 'last_reported_status', last_reported_status)::text from lung.steward_cursors where project_id = :'project_id'::uuid and steward_identity_id = :'steward_id'::uuid"

/-- Parameterised SQL query for seen `wake_id`s across `steward_shadow_proposals` and `steward_reports`. -/
def selectSeenWakesSql : String :=
  "select distinct wake_id from lung.steward_shadow_proposals where project_id = :'project_id'::uuid " ++
  "union all " ++
  "select distinct (report_body->>'wake_id') from lung.steward_reports " ++
  "where project_id = :'project_id'::uuid and coalesce(report_body->>'wake_id', '') <> ''"

/-- Parameterised SQL query for project budget (`amount_pico`, `window_s`). -/
def selectProjectBudgetSql : String :=
  "select json_build_object(" ++
  "'grant_event', " ++ DirectionAdmission.stampSql ++ ", " ++
  "'task_budget', (select h.payload->'task_budget' from lung.project_provider_history h " ++
  "where h.project_id=:'project_id'::uuid and h.payload ? 'task_budget' order by h.version desc, h.recorded_at desc limit 1), " ++
  "'amount_pico', coalesce(" ++
  "(select (h.payload->>'budget_amount_pico')::bigint from lung.project_provider_history h where h.project_id = :'project_id'::uuid and (h.payload->>'budget_amount_pico') ~ '^[0-9]+$' order by h.recorded_at desc, h.version desc limit 1), " ++
  "(select (p.adapter->>'budget_amount_pico')::bigint from lung.project_providers p where p.project_id = :'project_id'::uuid and (p.adapter->>'budget_amount_pico') ~ '^[0-9]+$' order by p.priority asc limit 1), " ++
  "(select max((hp.limits->>'fuse_pico')::bigint) from lung.host_profiles hp where (hp.limits->>'fuse_pico') ~ '^[0-9]+$'), " ++
  "500000000000000), " ++
  "'window_s', coalesce(" ++
  "(select (h.payload->>'budget_window_s')::bigint from lung.project_provider_history h where h.project_id = :'project_id'::uuid and (h.payload->>'budget_window_s') ~ '^[0-9]+$' order by h.recorded_at desc, h.version desc limit 1), " ++
  "(select (p.adapter->>'budget_window_s')::bigint from lung.project_providers p where p.project_id = :'project_id'::uuid and (p.adapter->>'budget_window_s') ~ '^[0-9]+$' order by p.priority asc limit 1), " ++
  "604800))::text from (select :'project_id'::uuid project_id) p " ++
  "where exists (select 1 from lung.project_providers where project_id = :'project_id'::uuid) " ++
  "or exists (select 1 from lung.project_provider_history where project_id = :'project_id'::uuid) " ++
  "or exists (select 1 from lung.goals where project_id = :'project_id'::uuid)"

/-- Parameterised SQL query for effective `free_slots` from `lung.capacity_projection` (decision 0084, `LungSpec.Capacity`),
    combining fixed + elastic pools bounded by the fractal Scope DAG (`lung.scopes.slot_cap`). -/
def selectFreeSlotsSql : String :=
  "select case when to_regprocedure('lung.capacity_projection(uuid,text,text[])') is not null " ++
  "then lung.capacity_projection(nullif(:'project_id', '')::uuid, :'q'::text, '{}'::text[])::text " ++
  "else json_build_object('free_slots', coalesce((select sum(greatest(1, coalesce((hp.limits->>'slots')::int, (hp.limits->>'lanes')::int, 1))) from lung.host_profiles hp), 0))::text end"

/-- Named psql `-v` bindings for `StewardAskPersist.insertAskSql`. -/
def askPersistVars (a : StewardAskPersist.AskPersistRow) : List (String × String) :=
  let sd := match a.silenceDefault with
    | .wait => "wait"
    | .declineAndPark => "decline_and_park"
  let controlsJson := Json.mkObj [
    ("actions", Json.arr (a.controls.map Json.str).toArray)
  ]
  let evJson := Json.mkObj (a.evidenceRefs.map fun (k, v) => (k, .str v))
  let optsJson := Json.arr (a.options.map StewardAskPersist.AskOption.toJson).toArray
  [
    ("ask_id", a.askId),
    ("tenant_id", a.tenantId),
    ("project_id", a.projectId),
    ("question", a.question),
    ("reason_code", a.reasonCode),
    ("why_yours", a.whyYours),
    ("worst_consequence", a.worstConsequence.toJson.compress),
    ("options", optsJson.compress),
    ("silence_default", sd),
    ("controls", controlsJson.compress),
    ("evidence_refs", evJson.compress),
    ("floored", if a.floored then "true" else "false"),
    ("priority_rank", toString a.priorityRank),
    ("thread_key", a.threadKey)
  ]

/-- Parameterised SQL statement for updating item status and touching its initiative. -/
def updateItemStatusSql : String :=
  "with upd as (update lung.items set status = :'status', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and slug = :'slug' returning initiative_id) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from upd where initiative_id is not null)"

/-- Recheck the legacy guard at the write and acknowledge only an actual transition.
    On schemas predating 0043 there is no checklist column. -/
def completeInitiativeSql : String :=
  "update lung.initiatives i set status = 'completed', next_step = 'none', updated_at = now(), version = version + 1 " ++
  "where project_id = :'project_id'::uuid and initiative_id = :'initiative_id'::uuid and status = 'active' " ++
  "and not exists (select from jsonb_array_elements(to_jsonb(i)->'deliverables') d " ++
  "where coalesce(d->>'status','open') not in ('landed','waived')) " ++
  "and not exists (select from lung.items w where w.initiative_id=i.initiative_id " ++
  "and w.status in ('draft','ready','queued','claimed')) returning true"

/-- Parameterised SQL statement for parking an initiative (`next_step = 'none'`) when a planner returns `items = []` with `recommended_status`. -/
def parkInitiativeNextStepSql : String :=
  "update lung.initiatives set next_step = 'none', next_step_note = :'note', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and initiative_id = :'initiative_id'::uuid and next_step <> 'none'"

/-- Parameterised SQL statement for creating a retry item and recording `item_lineage`. -/
def createRetryItemSql : String :=
  "with ins as (insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority) values (:'new_id'::uuid, :'project_id'::uuid, nullif(:'initiative_id', '')::uuid, :'slug', :'title', 'queued', array(select jsonb_array_elements_text(:'files'::jsonb)), :'priority'::int) on conflict (project_id, slug) do nothing returning item_id, initiative_id), lin as (insert into lung.item_lineage (item_id, supersedes_item_id, remediation_note) select item_id, :'old_id'::uuid, :'note' from ins on conflict (item_id, supersedes_item_id) do nothing), rewire_ins as (insert into lung.item_deps (project_id, item_id, depends_on_item_id) select d.project_id, d.item_id, ins.item_id from lung.item_deps d cross join ins where d.project_id = :'project_id'::uuid and d.depends_on_item_id = :'old_id'::uuid on conflict do nothing), rewire_del as (delete from lung.item_deps d using ins where d.project_id = :'project_id'::uuid and d.depends_on_item_id = :'old_id'::uuid) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from ins where initiative_id is not null)"

/-- Named psql `-v` bindings for `createRetryItemSql`. -/
def createRetryItemVars (pid newId initId slug title : String) (files : List String)
    (priority : Nat) (oldId note : String) : List (String × String) :=
  let filesJson := (Json.arr (files.map Json.str).toArray).compress
  [
    ("project_id", pid),
    ("new_id", newId),
    ("initiative_id", initId),
    ("slug", slug),
    ("title", title),
    ("files", filesJson),
    ("priority", toString priority),
    ("old_id", oldId),
    ("note", note)
  ]

/-- Parameterised SQL statement for inserting a planned item. -/
def createPlannedItemSql : String :=
  "with ins as (insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority) values (:'item_id'::uuid, :'project_id'::uuid, nullif(:'initiative_id', '')::uuid, :'slug', :'title', 'ready', array(select jsonb_array_elements_text(:'files'::jsonb)), :'priority'::int) on conflict (project_id, slug) do nothing returning initiative_id) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from ins where initiative_id is not null)"

/-- Named psql `-v` bindings for `createPlannedItemSql`. -/
def createPlannedItemVars (pid itemId initId slug title : String) (files : List String)
    (priority : Nat) : List (String × String) :=
  let filesJson := (Json.arr (files.map Json.str).toArray).compress
  [
    ("project_id", pid),
    ("item_id", itemId),
    ("initiative_id", initId),
    ("slug", slug),
    ("title", title),
    ("files", filesJson),
    ("priority", toString priority)
  ]

/-- Parameterised SQL statement for inserting a planned item dependency edge. -/
def addPlannedItemDepSql : String :=
  "insert into lung.item_deps (project_id, item_id, depends_on_item_id) select :'project_id'::uuid, i.item_id, d.item_id from lung.items i join lung.items d on d.project_id = :'project_id'::uuid and d.slug = :'dep_slug' where i.project_id = :'project_id'::uuid and i.slug = :'item_slug' and i.item_id <> d.item_id on conflict (item_id, depends_on_item_id) do nothing"

/-- Parameterised SQL statement for inserting into `lung.work_deliverables`. -/
def recordDeliverableSql : String :=
  "insert into lung.work_deliverables (item_id, scope_id, project_id, commit_sha, commit_summary, files_changed, docs_updated, unlocked_items) " ++
  "select nullif(:'item_id', '')::uuid, " ++
  "(select s.scope_id from lung.scopes s where s.project_id = :'project_id'::uuid order by case when s.kind = 'project' then 0 else 1 end, s.created_at asc, s.scope_id asc limit 1), " ++
  ":'project_id'::uuid, :'commit_sha', :'commit_summary', " ++
  "array(select jsonb_array_elements_text(:'files_changed'::jsonb)), " ++
  "array(select jsonb_array_elements_text(:'docs_updated'::jsonb)), " ++
  "array(select jsonb_array_elements_text(:'unlocked_items'::jsonb)) " ++
  "where not exists (select 1 from lung.work_deliverables where commit_sha = :'commit_sha') " ++
  "on conflict do nothing"

/-- Named psql `-v` bindings for `recordDeliverableSql`. -/
def recordDeliverableVars (wd : WorkDeliverable) : List (String × String) :=
  let filesJson := (Json.arr (wd.filesChanged.map Json.str).toArray).compress
  let docsJson := (Json.arr (wd.docsUpdated.map Json.str).toArray).compress
  let unlockedJson := (Json.arr (wd.unlockedItems.map Json.str).toArray).compress
  [
    ("item_id", wd.itemId.getD ""),
    ("project_id", wd.projectId),
    ("commit_sha", wd.commitSha),
    ("commit_summary", wd.commitSummary),
    ("files_changed", filesJson),
    ("docs_updated", docsJson),
    ("unlocked_items", unlockedJson)
  ]

/-- Signature checked via `to_regprocedure` before calling `StewardPlanSubmit.submitPlanSql`. -/
def submitPlanProcSig : String := "public.lung_steward_submit_plan(jsonb,text)"

/-- Decode `queryHead` output from `StewardPlanSubmit.submitPlanSql`, returning `none` when the RPC is absent. -/
def decodePlanSubmitHead : Except QueueCli.Err (Option String) → Except QueueCli.Err (Option StewardPlanSubmit.PlanSubmitResult)
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some raw) =>
    if raw.trimAscii.toString.isEmpty then .ok none
    else ((StewardPlanSubmit.decodePlanSubmitResult raw).map some).mapError (fun r => .refused r.message)

/-- Parameterised SQL statement for recording an incident and occurrence. -/
def recordIncidentSql : String :=
  "with ins as (insert into lung.incidents (incident_id, pattern_key, title, status) values (:'incident_id'::uuid, :'pattern_key', :'title', 'open') on conflict do nothing returning incident_id), inc as (select incident_id from ins union all select incident_id from lung.incidents where pattern_key = :'pattern_key' and status <> 'resolved' limit 1) insert into lung.incident_occurrences (incident_id, q, msg_id, item_id) select incident_id, :'q', :'msg_id'::bigint, :'item_id' from inc on conflict (incident_id, q, msg_id) do nothing"

/-- Parameterised SQL statement for draining a worker host in `lung.capacity_pools` after consecutive setup timeouts. -/
def drainHostSql : String :=
  "update lung.capacity_pools set draining = true, updated_at = now() where pool_id = :'host_id' and not draining"

/-- Parameterised SQL statement for upserting `lung.steward_cursors`. -/
def saveCursorSql : String :=
  "insert into lung.steward_cursors (project_id, steward_identity_id, last_seen_outcome_at, last_seen_outcome_msg_id, last_reported_status, updated_at) values (:'project_id'::uuid, :'steward_id'::uuid, to_timestamp(:'at_us'::double precision / 1000000.0), :'msg_id'::bigint, :'status_key', now()) on conflict (project_id, steward_identity_id) do update set last_seen_outcome_at = excluded.last_seen_outcome_at, last_seen_outcome_msg_id = excluded.last_seen_outcome_msg_id, last_reported_at = now(), last_reported_status = excluded.last_reported_status, updated_at = now()"

/-- `askPersistVars` encodes the expected SQL `-v` parameter keys and formats `silence_default` and `floored`. -/
theorem askPersistVars_keys_and_flags (a : StewardAskPersist.AskPersistRow) :
    (askPersistVars a).map (·.1) =
      ["ask_id", "tenant_id", "project_id", "question", "reason_code", "why_yours",
       "worst_consequence", "options", "silence_default", "controls", "evidence_refs",
       "floored", "priority_rank", "thread_key"] := by
  rfl

/-- `recordDeliverableVars` encodes the expected SQL `-v` parameter keys and uses `""` when `itemId = none`. -/
theorem recordDeliverableVars_keys_and_itemId (wd : WorkDeliverable) :
    (recordDeliverableVars wd).map (·.1) =
      ["item_id", "project_id", "commit_sha", "commit_summary",
       "files_changed", "docs_updated", "unlocked_items"] ∧
    (recordDeliverableVars wd).lookup "item_id" = some (wd.itemId.getD "") := by
  exact ⟨rfl, rfl⟩

/-- Non-vacuity witness: `askPersistVars`, `createRetryItemVars`, `createPlannedItemVars`, and `recordDeliverableVars`
    produce exact `-v` bindings for `insertAskSql`, `createRetryItemSql`, `createPlannedItemSql`, and `recordDeliverableSql`. -/
theorem witness_steward_sql_vars :
    let askRow : StewardAskPersist.AskPersistRow := {
      askId := "a1"
      tenantId := "t1"
      projectId := "p1"
      question := "Set budget?"
      reasonCode := "budget_missing"
      whyYours := "Owner sets budget"
      worstConsequence := { likelihood := "high", severity := "high", reversibility := "hard", summary := "spend unbounded" }
      options := [{ id := "approve", label := "Approve", recommended := true }]
      silenceDefault := .declineAndPark
      controls := ["approve"]
      evidenceRefs := [("wake", "w1")]
      status := .open
      stage := .proposed
      floored := true
      priorityRank := 1
      threadKey := "steward:p1:budget_missing"
    }
    let wd : WorkDeliverable := {
      itemId := none
      projectId := "p1"
      commitSha := "abc1234"
      commitSummary := "Ship"
      filesChanged := ["a.lean"]
      docsUpdated := []
      unlockedItems := ["it2"]
    }
    (askPersistVars askRow).lookup "silence_default" = some "decline_and_park" ∧
    (askPersistVars askRow).lookup "floored" = some "true" ∧
    (createRetryItemVars "p1" "n1" "i1" "s-retry" "Title" ["a.lean"] 2 "o1" "retry").lookup "priority" = some "2" ∧
    (createPlannedItemVars "p1" "it1" "i1" "s1" "Title" ["a.lean"] 3).lookup "priority" = some "3" ∧
    (recordDeliverableVars wd).lookup "item_id" = some "" ∧
    (recordDeliverableVars wd).lookup "commit_sha" = some "abc1234" := by
  decide +kernel

#guard (createPlannedItemVars "p1" "it1" "i1" "s1" "Title" ["a.lean"] 3).lookup "files" == some "[\"a.lean\"]"
#guard (recordDeliverableVars { itemId := none, projectId := "p1", commitSha := "abc1234", commitSummary := "Ship", filesChanged := ["a.lean"], docsUpdated := [], unlockedItems := ["it2"] }).lookup "unlocked_items" == some "[\"it2\"]"

/-- `decodePlanSubmitHead` returns `.ok none` when `queryHead` returns `none`. -/
theorem decodePlanSubmitHead_none :
    decodePlanSubmitHead (.ok none) = .ok none := rfl

#guard (decodePlanSubmitHead (.ok (some "   "))).toOption == some none

/- Non-vacuity witness (`Json.parse` is well-founded so `#guard` runs the compiled path):
   `decodePlanSubmitHead` refuses `ok = false` and decodes valid `public.lung_steward_submit_plan` JSON. -/
#guard
  let okJson := "{\"ok\":true,\"actor\":\"plan_wave\",\"project_id\":\"p1\",\"initiative_id\":\"u1\",\"initiative_slug\":\"init-1\",\"items_submitted\":2,\"items_inserted\":2,\"deps_inserted\":1,\"recommended_status\":null}"
  let badJson := "{\"ok\":false}"
  !(decodePlanSubmitHead (.ok (some badJson))).isOk &&
  match decodePlanSubmitHead (.ok (some okJson)) with
  | .ok (some res) =>
    res == {
      actor := "plan_wave"
      projectId := "p1"
      initiativeId := "u1"
      initiativeSlug := "init-1"
      itemsSubmitted := 2
      itemsInserted := 2
      depsInserted := 1
      recommendedStatus := none
    }
  | _ => false

end LungSpec.StewardRun
