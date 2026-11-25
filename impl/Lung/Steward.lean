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

/-- `LungSpec.StewardRun.Ports IO` backed by `Lung.PoolQueue.Conn`. -/
def ports (c : Conn) : Ports IO where
  queryGoals pid := queryRows c
    "select json_build_object('slug', slug, 'metric', metric, 'priority', priority, 'target', target)::text from lung.goals where project_id = :'project_id'::uuid and slug <> 'unassigned' order by priority, slug"
    [("project_id", pid)]
  queryItems pid := queryRows c
    ("select json_build_object('slug', i.slug, 'title', i.title, 'files', coalesce(to_json(i.files), '[]'::json), " ++
     "'deps', coalesce((select json_agg(d_it.slug order by d_it.slug) from lung.item_deps d join lung.items d_it on d_it.item_id = d.depends_on_item_id where d.item_id = i.item_id), '[]'::json), " ++
     "'priority', i.priority, 'status', i.status, 'initiative_active', coalesce(ini.status = 'active', true))::text " ++
     "from lung.items i left join lung.initiatives ini on ini.initiative_id = i.initiative_id " ++
     "where i.project_id = :'project_id'::uuid order by i.priority, i.slug")
    [("project_id", pid)]
  queryAsks pid := queryRows c
    "select json_build_object('ask_id', ask_id::text, 'question', question, 'reason_code', reason_code, 'status', status, 'priority_rank', priority_rank)::text from lung.asks where project_id = :'project_id'::uuid order by priority_rank, ask_id"
    [("project_id", pid)]
  queryCursor pid sid := do
    let sql := "select json_build_object('at_us', (extract(epoch from last_seen_outcome_at) * 1000000)::bigint, 'msg_id', last_seen_outcome_msg_id, 'last_reported_status', last_reported_status)::text from lung.steward_cursors where project_id = :'project_id'::uuid and steward_identity_id = :'steward_id'::uuid"
    match ← run c sql [("project_id", pid), ("steward_id", sid)] with
    | .error e => pure (.error e)
    | .ok out => pure (.ok (LungSpec.QueueCli.rows out).head?)
  querySeenWakes pid := queryRows c
    "select distinct wake_id from lung.steward_shadow_proposals where project_id = :'project_id'::uuid"
    [("project_id", pid)]
  snapshot q := snapshot c q
  outcomes q := outcomes c q
  writeProposal p := writeShadowProposal c p
  writeReport r := writeStewardReport c r
  sendInbox q id body delay := send c q id body delay
  saveCursor pid sid atUs msgId statusKey := do
    let sql := "insert into lung.steward_cursors (project_id, steward_identity_id, last_seen_outcome_at, last_seen_outcome_msg_id, last_reported_status, updated_at) values (:'project_id'::uuid, :'steward_id'::uuid, to_timestamp(:'at_us'::double precision / 1000000.0), :'msg_id'::bigint, :'status_key', now()) on conflict (project_id, steward_identity_id) do update set last_seen_outcome_at = excluded.last_seen_outcome_at, last_seen_outcome_msg_id = excluded.last_seen_outcome_msg_id, last_reported_at = now(), last_reported_status = excluded.last_reported_status, updated_at = now()"
    pure ((← run c sql [("project_id", pid), ("steward_id", sid), ("at_us", toString atUs), ("msg_id", toString msgId), ("status_key", statusKey)]).map fun _ => ())
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

private def readFileE (path : String) : IO (Except String String) := do
  try pure (.ok (← IO.FS.readFile path))
  catch e => pure (.error s!"cannot read wake file {path}: {e}")

def main (args : List String) : IO UInt32 := do
  let wakeRaw ← match ← readWakeM args readFileE (do (← IO.getStdin).readToEnd) with
    | .ok r => pure r
    | .error msg => do IO.eprintln s!"lung-steward: {msg}"; return 2
  let conn ← match ← connFromHost with
    | .ok c => pure c
    | .error why => do IO.eprintln s!"lung-steward: {why}"; return 2
  pure (← run (ports conn) wakeRaw).toUInt32

end Lung.Steward
