import Lung.BlockedDigestPort
import Lung.PoolQueue
import Lung.StewardShadow
import LungSpec.StewardRun
import Std.Time
/-! # Lung.Steward: `lung-steward` shadow-mode handler (self-governance slice 0, part 7)

A BOUNDARY over `LungSpec.StewardRun.run`:
* Reads wake JSON from `--wake-file PATH` or `--wake-json JSON` or stdin.
* Reads `goals`, `items` (with `item_deps` and `initiatives.status`), `asks`, `steward_cursors`, seen `wake_id`s,
  `lung.snapshot`, and `lung.outcomes` through parameterised `psql` (`-v` variables, never spliced).
* Writes proposed actions to `lung.steward_shadow_proposals`, reports to `lung.steward_reports` and the owner's inbox,
  and posts its own delayed successor `timerWake` to the steward's inbox.
* Never calls `lung.send` on `pool`.
* Decides nothing (`deciding = 0` under G2): every branch, parser, and constructor lives in `LungSpec.StewardRun`.
-/
namespace Lung.Steward
open Lung.PoolQueue Lung.StewardShadow LungSpec.StewardRun

private def queryRows (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err (List String)) := do
  pure ((← run c sql vars).map LungSpec.QueueCli.rows)

private def gitShowAt (repo rev relPath : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "git", args := #["-C", repo, "show", s!"{rev}:{relPath}"] }
  pure (if out.exitCode == 0 then some out.stdout else none)

private def readPlanFromRepo (repo relPath : String) : List String → IO (Option String)
  | [] => pure none
  | rev :: rest => do
    match ← gitShowAt repo rev relPath with
    | some txt => pure (some txt)
    | none => readPlanFromRepo repo relPath rest

private def readPlanFromRepos (relPath : String) (revs : List String) : List String → IO (Except String (Option String))
  | [] => pure (.ok none)
  | repo :: rest => do
    let ex ← System.FilePath.pathExists repo
    if !ex then readPlanFromRepos relPath revs rest
    else
      match ← readPlanFromRepo repo relPath revs with
      | some txt => pure (.ok (some txt))
      | none =>
        discard <| IO.Process.output { cmd := "git", args := #["-C", repo, "fetch", "origin", "main"] }
        match ← readPlanFromRepo repo relPath revs with
        | some txt => pure (.ok (some txt))
        | none => readPlanFromRepos relPath revs rest

private def readCommitMetaFromRepo (repo sha : String) : IO (Option CommitMeta) := do
  let sumOut ← IO.Process.output { cmd := "git", args := #["-C", repo, "show", "-s", "--format=%s", sha] }
  let filesOut ← IO.Process.output { cmd := "git", args := #["-C", repo, "diff-tree", "--root", "--no-commit-id", "--name-only", "-r", "-m", "--first-parent", sha] }
  pure (parseCommitMeta sumOut.exitCode sumOut.stdout filesOut.exitCode filesOut.stdout)

private def readCommitMetaFromRepos (sha : String) : List String → IO (Except String (Option CommitMeta))
  | [] => pure (.ok none)
  | repo :: rest => do
    let ex ← System.FilePath.pathExists repo
    if !ex then readCommitMetaFromRepos sha rest
    else
      match ← readCommitMetaFromRepo repo sha with
      | some cm => pure (.ok (some cm))
      | none =>
        discard <| IO.Process.output { cmd := "git", args := #["-C", repo, "fetch", "origin", "main"] }
        match ← readCommitMetaFromRepo repo sha with
        | some cm => pure (.ok (some cm))
        | none => readCommitMetaFromRepos sha rest

/-- `LungSpec.StewardRun.Ports IO` backed by `Lung.PoolQueue.Conn`. -/
def ports (c : Conn) (profJson : LeanJson.Compat.Json := .null) (home : String := "") : Ports IO where
  queryGoals pid := queryRows c
    "select json_build_object('slug', slug, 'metric', metric, 'priority', priority, 'target', target)::text from lung.goals where project_id = :'project_id'::uuid and slug <> 'unassigned' order by priority, slug"
    [("project_id", pid)]
  queryInitiatives pid := queryRows c
    ("select json_build_object('initiative_id', i.initiative_id::text, 'slug', i.slug, 'title', i.title, " ++
     "'summary', i.summary, 'status', i.status, 'next_step', i.next_step, 'next_step_note', i.next_step_note, " ++
     "'priority', i.priority, 'goal_slug', coalesce(g.slug, ''), 'goal_title', coalesce(g.title, ''), " ++
     "'goal_priority', coalesce(g.priority, 0))::text " ++
     "from lung.initiatives i left join lung.goals g on g.goal_id = i.goal_id " ++
     "where i.project_id = :'project_id'::uuid and i.status = 'active' order by coalesce(g.priority, 0), i.priority, i.slug")
    [("project_id", pid)]
  queryItems pid := queryRows c
    ("select json_build_object('item_id', i.item_id::text, 'slug', i.slug, 'title', i.title, " ++
     "'files', coalesce(to_json(i.files), '[]'::json), " ++
     "'deps', coalesce((select json_agg(d_it.slug order by d_it.slug) from lung.item_deps d join lung.items d_it on d_it.item_id = d.depends_on_item_id where d.item_id = i.item_id), '[]'::json), " ++
     "'priority', i.priority, 'status', i.status, 'initiative_active', coalesce(ini.status = 'active', true), " ++
     "'initiative_id', coalesce(i.initiative_id::text, ''), 'initiative_slug', coalesce(ini.slug, ''), " ++
     "'goal_slug', coalesce(g.slug, ''))::text " ++
     "from lung.items i left join lung.initiatives ini on ini.initiative_id = i.initiative_id " ++
     "left join lung.goals g on g.goal_id = ini.goal_id " ++
     "where i.project_id = :'project_id'::uuid order by i.priority, i.slug")
    [("project_id", pid)]
  queryAsks pid := queryRows c
    "select json_build_object('ask_id', ask_id::text, 'question', question, 'reason_code', reason_code, 'status', status, 'priority_rank', priority_rank, 'thread_key', thread_key)::text from lung.asks where project_id = :'project_id'::uuid order by priority_rank, ask_id"
    [("project_id", pid)]
  queryCursor pid sid := do
    let sql := "select json_build_object('at_us', (extract(epoch from last_seen_outcome_at) * 1000000)::bigint, 'msg_id', last_seen_outcome_msg_id, 'last_reported_status', last_reported_status)::text from lung.steward_cursors where project_id = :'project_id'::uuid and steward_identity_id = :'steward_id'::uuid"
    match ← run c sql [("project_id", pid), ("steward_id", sid)] with
    | .error e => pure (.error e)
    | .ok out => pure (.ok (LungSpec.QueueCli.rows out).head?)
  querySeenWakes pid := queryRows c
    ("select distinct wake_id from lung.steward_shadow_proposals where project_id = :'project_id'::uuid " ++
     "union all " ++
     "select distinct (report_body->>'wake_id') from lung.steward_reports " ++
     "where project_id = :'project_id'::uuid and coalesce(report_body->>'wake_id', '') <> ''")
    [("project_id", pid)]
  queryProjectBudget pid := do
    let sql :=
      "select json_build_object(" ++
      "'amount_pico', coalesce(" ++
      "(select (h.payload->>'budget_amount_pico')::bigint from lung.project_provider_history h where h.project_id = :'project_id'::uuid and (h.payload->>'budget_amount_pico') ~ '^[0-9]+$' order by h.recorded_at desc, h.version desc limit 1), " ++
      "(select (p.adapter->>'budget_amount_pico')::bigint from lung.project_providers p where p.project_id = :'project_id'::uuid and (p.adapter->>'budget_amount_pico') ~ '^[0-9]+$' order by p.priority asc limit 1), " ++
      "(select max((hp.limits->>'fuse_pico')::bigint) from lung.host_profiles hp where (hp.limits->>'fuse_pico') ~ '^[0-9]+$'), " ++
      "500000000000000), " ++
      "'window_s', coalesce(" ++
      "(select (h.payload->>'budget_window_s')::bigint from lung.project_provider_history h where h.project_id = :'project_id'::uuid and (h.payload->>'budget_window_s') ~ '^[0-9]+$' order by h.recorded_at desc, h.version desc limit 1), " ++
      "(select (p.adapter->>'budget_window_s')::bigint from lung.project_providers p where p.project_id = :'project_id'::uuid and (p.adapter->>'budget_window_s') ~ '^[0-9]+$' order by p.priority asc limit 1), " ++
      "604800))::text " ++
      "where exists (select 1 from lung.project_providers where project_id = :'project_id'::uuid) " ++
      "or exists (select 1 from lung.project_provider_history where project_id = :'project_id'::uuid) " ++
      "or exists (select 1 from lung.goals where project_id = :'project_id'::uuid)"
    match ← run c sql [("project_id", pid)] with
    | .error e => pure (.error e)
    | .ok out => pure (.ok (LungSpec.QueueCli.rows out).head?)
  queryFreeSlots q := do
    let sql :=
      "select json_build_object('free_slots', " ++
      "coalesce((select sum(greatest(1, coalesce((hp.limits->>'slots')::int, (hp.limits->>'lanes')::int, 1))) from lung.host_profiles hp), 0))::text"
    match ← run c sql [("q", q)] with
    | .error e => pure (.error e)
    | .ok out => pure (.ok (LungSpec.QueueCli.rows out).head?)
  snapshot q := snapshot c q
  outcomes q := outcomes c q
  writeProposal p := writeShadowProposal c p
  writeAsk a := do
    let sd := match a.silenceDefault with
      | .wait => "wait"
      | .declineAndPark => "decline_and_park"
    let controlsJson := LeanJson.Compat.Json.mkObj [
      ("actions", LeanJson.Compat.Json.arr (a.controls.map LeanJson.Compat.Json.str).toArray)
    ]
    let evJson := LeanJson.Compat.Json.mkObj (a.evidenceRefs.map fun (k, v) => (k, .str v))
    let optsJson := LeanJson.Compat.Json.arr (a.options.map LungSpec.StewardAskPersist.AskOption.toJson).toArray
    let vars := [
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
    pure ((← run c LungSpec.StewardAskPersist.insertAskSql vars).map fun _ => ())
  writeReport r := writeStewardReport c r
  sendInbox q id body delay := send c q id body delay
  sendPool q id body delay := send c q id body delay
  updateItemStatus pid slug status := do
    let sql := "with upd as (update lung.items set status = :'status', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and slug = :'slug' returning initiative_id) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from upd where initiative_id is not null)"
    pure ((← run c sql [("project_id", pid), ("slug", slug), ("status", status)]).map fun _ => ())
  completeInitiative pid initId := do
    let sql := "update lung.initiatives set status = 'completed', next_step = 'none', updated_at = now(), version = version + 1 where project_id = :'project_id'::uuid and initiative_id = :'initiative_id'::uuid and status <> 'completed'"
    pure ((← run c sql [("project_id", pid), ("initiative_id", initId)]).map fun _ => ())
  createRetryItem pid newId initId slug title files priority oldId note := do
    let filesJson := (LeanJson.Compat.Json.arr (files.map LeanJson.Compat.Json.str).toArray).compress
    let sql := "with ins as (insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority) values (:'new_id'::uuid, :'project_id'::uuid, nullif(:'initiative_id', '')::uuid, :'slug', :'title', 'queued', array(select jsonb_array_elements_text(:'files'::jsonb)), :'priority'::int) on conflict (project_id, slug) do nothing returning item_id, initiative_id), lin as (insert into lung.item_lineage (item_id, supersedes_item_id, remediation_note) select item_id, :'old_id'::uuid, :'note' from ins on conflict (item_id, supersedes_item_id) do nothing) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from ins where initiative_id is not null)"
    pure ((← run c sql [("project_id", pid), ("new_id", newId), ("initiative_id", initId), ("slug", slug), ("title", title), ("files", filesJson), ("priority", toString priority), ("old_id", oldId), ("note", note)]).map fun _ => ())
  createPlannedItem pid itemId initId slug title files priority := do
    let filesJson := (LeanJson.Compat.Json.arr (files.map LeanJson.Compat.Json.str).toArray).compress
    let sql := "with ins as (insert into lung.items (item_id, project_id, initiative_id, slug, title, status, files, priority) values (:'item_id'::uuid, :'project_id'::uuid, nullif(:'initiative_id', '')::uuid, :'slug', :'title', 'ready', array(select jsonb_array_elements_text(:'files'::jsonb)), :'priority'::int) on conflict (project_id, slug) do nothing returning initiative_id) update lung.initiatives set updated_at = now() where initiative_id in (select initiative_id from ins where initiative_id is not null)"
    pure ((← run c sql [("project_id", pid), ("item_id", itemId), ("initiative_id", initId), ("slug", slug), ("title", title), ("files", filesJson), ("priority", toString priority)]).map fun _ => ())
  addPlannedItemDep pid itemSlug depSlug := do
    let sql := "insert into lung.item_deps (project_id, item_id, depends_on_item_id) select :'project_id'::uuid, i.item_id, d.item_id from lung.items i join lung.items d on d.project_id = :'project_id'::uuid and d.slug = :'dep_slug' where i.project_id = :'project_id'::uuid and i.slug = :'item_slug' and i.item_id <> d.item_id on conflict (item_id, depends_on_item_id) do nothing"
    pure ((← run c sql [("project_id", pid), ("item_slug", itemSlug), ("dep_slug", depSlug)]).map fun _ => ())
  readPlanFile projSlug shaOpt relPath :=
    readPlanFromRepos relPath (gitRevCandidates shaOpt) (repoCandidates profJson home projSlug)
  readCommitMeta projSlug sha :=
    readCommitMetaFromRepos sha (repoCandidates profJson home projSlug)
  recordDeliverable wd := do
    let filesJson := (LeanJson.Compat.Json.arr (wd.filesChanged.map LeanJson.Compat.Json.str).toArray).compress
    let docsJson := (LeanJson.Compat.Json.arr (wd.docsUpdated.map LeanJson.Compat.Json.str).toArray).compress
    let unlockedJson := (LeanJson.Compat.Json.arr (wd.unlockedItems.map LeanJson.Compat.Json.str).toArray).compress
    let sql :=
      "insert into lung.work_deliverables (item_id, scope_id, project_id, commit_sha, commit_summary, files_changed, docs_updated, unlocked_items) " ++
      "select nullif(:'item_id', '')::uuid, " ++
      "(select s.scope_id from lung.scopes s where s.project_id = :'project_id'::uuid order by case when s.kind = 'project' then 0 else 1 end, s.created_at asc, s.scope_id asc limit 1), " ++
      ":'project_id'::uuid, :'commit_sha', :'commit_summary', " ++
      "array(select jsonb_array_elements_text(:'files_changed'::jsonb)), " ++
      "array(select jsonb_array_elements_text(:'docs_updated'::jsonb)), " ++
      "array(select jsonb_array_elements_text(:'unlocked_items'::jsonb)) " ++
      "where not exists (select 1 from lung.work_deliverables where commit_sha = :'commit_sha') " ++
      "on conflict do nothing"
    let vars := [
      ("item_id", wd.itemId.getD ""),
      ("project_id", wd.projectId),
      ("commit_sha", wd.commitSha),
      ("commit_summary", wd.commitSummary),
      ("files_changed", filesJson),
      ("docs_updated", docsJson),
      ("unlocked_items", unlockedJson)
    ]
    pure ((← run c sql vars).map fun _ => ())
  recordIncident incId patKey title q msgId itemSlug := do
    let sql := "with ins as (insert into lung.incidents (incident_id, pattern_key, title, status) values (:'incident_id'::uuid, :'pattern_key', :'title', 'open') on conflict (pattern_key) where status <> 'resolved' do nothing returning incident_id), inc as (select incident_id from ins union all select incident_id from lung.incidents where pattern_key = :'pattern_key' and status <> 'resolved' limit 1) insert into lung.incident_occurrences (incident_id, q, msg_id, item_id) select incident_id, :'q', :'msg_id'::bigint, :'item_id' from inc on conflict (incident_id, q, msg_id) do nothing"
    pure ((← run c sql [("incident_id", incId), ("pattern_key", patKey), ("title", title), ("q", q), ("msg_id", toString msgId), ("item_id", itemSlug)]).map fun _ => ())
  saveCursor pid sid atUs msgId statusKey := do
    let sql := "insert into lung.steward_cursors (project_id, steward_identity_id, last_seen_outcome_at, last_seen_outcome_msg_id, last_reported_status, updated_at) values (:'project_id'::uuid, :'steward_id'::uuid, to_timestamp(:'at_us'::double precision / 1000000.0), :'msg_id'::bigint, :'status_key', now()) on conflict (project_id, steward_identity_id) do update set last_seen_outcome_at = excluded.last_seen_outcome_at, last_seen_outcome_msg_id = excluded.last_seen_outcome_msg_id, last_reported_at = now(), last_reported_status = excluded.last_reported_status, updated_at = now()"
    pure ((← run c sql [("project_id", pid), ("steward_id", sid), ("at_us", toString atUs), ("msg_id", toString msgId), ("status_key", statusKey)]).map fun _ => ())
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

private def readFileE (path : String) : IO (Except String String) := do
  try pure (.ok (← IO.FS.readFile path))
  catch e => pure (.error s!"cannot read wake file {path}: {e}")

private def runBlockedDigestCmd (c : Conn) (cfg : BlockedDigestArgs) : IO UInt32 := do
  let portCfg : Lung.BlockedDigestPort.Config := {
    projectId := cfg.projectId
    stewardIdentityId := cfg.stewardIdentityId
    recipient := cfg.recipient
    targetInbox := cfg.targetInbox
    poolQueue := cfg.poolQueue
    requeue := cfg.requeue
  }
  match ← Lung.BlockedDigestPort.runWake c portCfg with
  | .error e =>
    IO.eprintln e.message
    pure e.exit.toUInt32
  | .ok (.quiet (atUs, msgId)) =>
    IO.println (LeanJson.Compat.Json.mkObj [
      ("status", .str "quiet"),
      ("at_us", LeanJson.Compat.toJson atUs),
      ("msg_id", LeanJson.Compat.toJson msgId)
    ]).compress
    pure 0
  | .ok (.woken wake (atUs, msgId) sentId) =>
    IO.println (LeanJson.Compat.Json.mkObj [
      ("status", .str "woken"),
      ("idempotency_key", .str wake.idempotencyKey),
      ("next_at_us", LeanJson.Compat.toJson atUs),
      ("next_msg_id", LeanJson.Compat.toJson msgId),
      ("sent_msg_id", LeanJson.Compat.toJson sentId),
      ("blocked_count", LeanJson.Compat.toJson wake.notice.blocked.length),
      ("exhausted_count", LeanJson.Compat.toJson wake.notice.exhausted.length)
    ]).compress
    pure 0

def main (args : List String) : IO UInt32 := do
  let home := LungSpec.ServeRun.homeOf (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_HOME")) (← IO.getEnv "HOME")
  let profPath := LungSpec.QueueConn.profilePathOf (← IO.getEnv "LUNG_HOST_PROFILE") home
  let profText ← (try IO.FS.readFile profPath catch _ => pure "")
  let profJson := LungSpec.QueueConn.profileJson profText
  let conn ← match ← connFromHost with
    | .ok c => pure c
    | .error why => do IO.eprintln s!"lung-steward: {why}"; return 2
  runMainM args readFileE (do (← IO.getStdin).readToEnd)
    (runBlockedDigestCmd conn)
    (fun wakeRaw mode => do pure (← run (ports conn profJson home) wakeRaw mode).toUInt32)
    IO.eprintln

end Lung.Steward
