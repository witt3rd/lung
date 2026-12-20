import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.CaptainRoster
import LungSpec.FindingRequest
import LungSpec.Investigation
import LungSpec.EngagementResult
import LungSpec.QueueFindingPort
import LungSpec.QueueConn
import LungSpec.FleetViewRun
import LungSpec.FleetPublish
import LungSpec.HealthRun
import LungSpec.RegisterRun
import LungSpec.ProviderConfig
import LungSpec.StewardAgreement
import LungSpec.StewardShadowGate
import LungSpec.StewardRun
import LungSpec.DecisionsRun
import LungSpec.HostProfileDb
import LungSpec.ProjectInit
import LungSpec.Doctor
import LungSpec.StateVersion
import LungSpec.SchemaCompat
import Lung.Http
import Std.Time
/-! # The pool's queue port: the store's verbs over `psql`

The port of the leased work queue (`VbmDispatcher.Pool`'s store laws: send once, claim with one winner, renew and finish fenced by the delivery number, snapshot, outcomes), implemented as a client of Postgres with the `lung` functions of
`pool/sql/lung.sql`. A BOUNDARY: it starts `psql` with the query on stdin and the values as `-v` variables (never spliced into the SQL text), and it decides nothing. Every answer is typed. The database being unreachable is `psql`'s EXIT CODE 2
(it could not connect), a query the database refused is exit code 3 (`ON_ERROR_STOP`), and nothing reads psql's words to tell them apart (the shell implementation, `pool/lung-q`, matched its error text for this).
The store's laws are `pool/conformance.sh`'s: `LUNG_Q=.lake/build/bin/lung-queue pool/conformance.sh` runs them against this implementation through the verbs of `Lung.PoolQueue.cli`. -/
namespace Lung.PoolQueue
open LeanJson.Compat

/-- How to reach the database: the client command (default `psql`, or any command that reads SQL on stdin) and the environment it runs with. -/
structure Conn where
  psql : Array String := #["psql"]
  env : Array (String × Option String) := #[]
  schemaVersion : Option String := none
  authority : LungSpec.QueueConn.Authority := .operatorProfile

/-- Why a verb gave no answer: `LungSpec.QueueCli.Err` (psql's exit code 2 is unreachable, every other failing code a refusal). -/
abbrev Err := LungSpec.QueueCli.Err

private def trimmed (s : String) : String := s.trimAscii.toString

/-- Prepend transaction-local `set_config('search_path', ...)` when `c.schemaVersion` is set, failing closed on invalid schema names. -/
def withSearchPath (c : Conn) (query : String) : Except Err String :=
  (LungSpec.StateVersion.withSearchPath c.schemaVersion query).mapError .refused

/-- Run a query: the text on stdin, the values as psql variables. The answer is psql's stdout (one value per line, `-qtA`), typed by the exit code alone. -/
def run (c : Conn) (query : String) (vars : List (String × String)) : IO (Except Err String) := do
  let fullQuery ← match withSearchPath c query with
    | .ok q => pure q
    | .error e => return .error e
  let (cmd, pre) := match c.psql.toList with
    | x :: rest => (x, rest.toArray)
    | [] => ("psql", #[])
  let args := pre ++ #["-X", "-qtA", "-v", "ON_ERROR_STOP=1"] ++ vars.foldl (fun a (k, v) => a ++ #["-v", s!"{k}={v}"]) #[]
  let child ← IO.Process.spawn { cmd, args, env := c.env, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr (fullQuery ++ "\n")
  stdin.flush
  let out ← child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let code ← child.wait
  match LungSpec.QueueCli.Err.ofCode code.toNat (trimmed err) with
  | none => pure (.ok (trimmed out))
  | some e => pure (.error e)

/-- A store answer read by a spec reader: the reader's own refusal is a refusal. -/
private def reading {α : Type} (r : Except Err String) (f : String → Except String α) : Except Err α :=
  r.bind fun s => (f s).mapError .refused

/-- Supported pool-DB schema version range `[1, 1]` for `lung.schema_version()` compatibility checks. -/
def supportedSchemaRange : LungSpec.SchemaCompat.Range := { min := 1, max := 1 }

/-- Query `select lung.schema_version()` and parse the schema version integer via `LungSpec.ServeRun.natOfText`, failing closed on empty/non-numeric output. -/
def querySchemaVersion (c : Conn) : IO (Except Err Nat) := do
  let r ← run c "select lung.schema_version()" []
  pure (reading r fun s =>
    match LungSpec.ServeRun.natOfText s with
    | some n => .ok n
    | none => .error s!"schema_version: invalid response '{s}'")

/-- Check `lung.schema_version()` against `range` using `LungSpec.SchemaCompat.check`, failing closed with `Err.refused` on out-of-range or invalid range. -/
def checkSchemaVersion (c : Conn) (range : LungSpec.SchemaCompat.Range := supportedSchemaRange) : IO (Except Err Nat) := do
  match ← querySchemaVersion c with
  | .error e => pure (.error e)
  | .ok observed =>
    match range.check observed with
    | .ok () => pure (.ok observed)
    | .error refusal => pure (.error (.refused refusal.message))

/-- `lung.send`: the message id, or none when this id was sent before (an id is sent once, ever). -/
def send (c : Conn) (q id : String) (body : String := "{}") (delay : Nat := 0) : IO (Except Err (Option Nat)) := do
  pure (reading (← run c "select lung.send(:'q', :'id', :'body'::jsonb, :'delay'::int)" [("q", q), ("id", id), ("body", body), ("delay", toString delay)]) LungSpec.QueueCli.readMsg)

/-- What a claim hands the claimant: the message, its delivery number (the fencing token of every renewal and of the finish) and the item's body. -/
abbrev Claimed := LungSpec.QueueCli.Claimed

/-- `lung.claim`: the item by id (`none`: the head of the queue, an inbox). `none` when nothing can be claimed (leased, delayed, absent, exhausted). -/
def claim (c : Conn) (q : String) (id : Option String) (lease : Nat) : IO (Except Err (Option Claimed)) := do
  let sql := s!"select json_build_object('msg_id', msg_id, 'gen', gen, 'body', body) from {c.authority.schema}.claim(:'q', nullif(:'id', ''), :'lease'::int)"
  pure (reading (← run c sql [("q", q), ("id", id.getD ""), ("lease", toString lease)]) LungSpec.QueueCli.readClaim)

/-- A query that answers one boolean: `t` true, `f` (or nothing) false, anything else is not an answer. -/
private def yes (c : Conn) (sql : String) (vars : List (String × String)) : IO (Except Err Bool) := do
  pure (reading (← run c sql vars) LungSpec.QueueCli.readBool)

/-- `lung.renew`: renewed (true), or refused (false: a stale delivery number, or not the holder). -/
def renew (c : Conn) (q : String) (msg gen lease : Nat) : IO (Except Err Bool) :=
  yes c s!"select {c.authority.schema}.renew(:'q', :'m'::bigint, :'g'::int, :'l'::int)" [("q", q), ("m", toString msg), ("g", toString gen), ("l", toString lease)]

/-- `lung.finish`: recorded (true; a retry after a lost reply is true again), or refused (false). -/
def finish (c : Conn) (q : String) (msg gen : Nat) (outcome : String) : IO (Except Err Bool) :=
  yes c s!"select {c.authority.schema}.finish(:'q', :'m'::bigint, :'g'::int, :'o'::jsonb)" [("q", q), ("m", toString msg), ("g", toString gen), ("o", outcome)]

/-- Every live message, one JSON row each: what `choose` reads. -/
def snapshot (c : Conn) (q : String) : IO (Except Err (List String)) := do
  let sql := s!"select json_build_object('msg_id', msg_id, 'gen', gen, 'visible', visible, 'exhausted', exhausted, 'host', host, 'enq_at', enq_at, 'vt_at', vt_at, 'db_now', db_now, 'body', body) from {c.authority.schema}.snapshot(:'q')"
  pure ((← run c sql [("q", q)]).map LungSpec.QueueCli.rows)

/-- Every finished message, one JSON row each. -/
def outcomes (c : Conn) (q : String) : IO (Except Err (List String)) := do
  let sql := s!"select json_build_object('msg_id', msg_id, 'id', id, 'gen', gen, 'host', host, 'at', at, 'body', body) from {c.authority.schema}.outcomes(:'q')"
  pure ((← run c sql [("q", q)]).map LungSpec.QueueCli.rows)

/-- Recent finished messages, filtered by time window (seconds) and bounded by row limit in Postgres. -/
def outcomesRecent (c : Conn) (q : String) (windowSecs : Nat := 604800) (limit : Nat := 500) : IO (Except Err (List String)) := do
  let sql := "select json_build_object('msg_id', msg_id, 'id', id, 'gen', gen, 'host', host, 'at', at, 'body', body) from lung.outcomes_recent(:'q', :'w'::bigint, :'n'::int)"
  pure ((← run c sql [("q", q), ("w", toString windowSecs), ("n", toString limit)]).map LungSpec.QueueCli.rows)

/-- A call against the world that answers, or none when it fails (a file that cannot be read, a path with no metadata). -/
private def attempt {α : Type} (x : IO α) : IO (Option α) := (do pure (some (← x))) <|> pure none

/-- The ports of `LungSpec.FleetViewRun`: an environment variable, a file's text, a directory's names, the queue's snapshot and outcomes, the clock and the output. Each is one call against the world; the program (`LungSpec.FleetViewRun.run`) is the spec's. -/
def fleetPorts (c : Conn) : LungSpec.FleetViewRun.Ports IO where
  env k := IO.getEnv k
  readFile path := attempt (IO.FS.readFile path)
  listDir dir := attempt (do pure ((← (System.FilePath.mk dir).readDir).toList.map (·.fileName)))
  snapshot := snapshot c "pool"
  outcomes := outcomesRecent c "pool"
  mtime path := attempt (do pure (← System.FilePath.metadata path).modified.sec)
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

/-- `lung-queue fleet-view TENANT`: the console's view of the live pool as one JSON document (`LungSpec.FleetViewRun.run`). The profile is `$LUNG_HOST_PROFILE` (default `$LUNG_HOME/host.json`), the charters are the files of `$LUNG_CHARTERS_DIR` (default `docs/charters`). -/
def fleetView (c : Conn) (tenant : String) : IO UInt32 := do
  pure (← LungSpec.FleetViewRun.run (fleetPorts c) tenant).toUInt32

/-- The ports of `LungSpec.FleetPublish`: `fleet-view`'s, the one `PUT` of the substrate's TLS client (a failure is the substrate's typed error text, read by `LungSpec.FleetPublish.responseOf`) and the write of the stored form (a temp file beside it, then a rename). -/
def publishPorts (c : Conn) : LungSpec.FleetPublish.Ports IO where
  view := fleetPorts c
  put url token timeoutMs body := do
    try pure (.ok (← Lung.httpRequest "PUT" url token "" "application/json" body timeoutMs.toUInt32))
    catch e => pure (.error (toString e))
  store path text := (do
    let tmp := path ++ ".tmp"
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
    pure true) <|> pure false

/-- `lung.today_summary`: lightweight KPIs, active workers, open asks, and top 10 recent blocks in Postgres. -/
def todaySummary (c : Conn) (asJson : Bool) : IO UInt32 := do
  let sql := "select lung.today_summary(:'q')::text"
  match ← run c sql [("q", "pool")] with
  | .error e => do IO.eprintln e.message; pure e.exit.toUInt32
  | .ok raw =>
    let _ := asJson
    IO.println raw
    pure 0

/-- `lung.items_page`: paginated, filtered queue + outcome rows directly in Postgres SQL. -/
def itemsPage (c : Conn) (limit offset : Nat) (status q project : Option String) : IO UInt32 := do
  let sql := "select lung.items_page(:'q', :'limit'::int, :'offset'::int, nullif(:'status', ''), nullif(:'q_filter', ''), nullif(:'project', ''))::text"
  let vars := [
    ("q", "pool"),
    ("limit", toString limit),
    ("offset", toString offset),
    ("status", status.getD ""),
    ("q_filter", q.getD ""),
    ("project", project.getD "")
  ]
  match ← run c sql vars with
  | .error e => do IO.eprintln e.message; pure e.exit.toUInt32
  | .ok raw =>
    IO.println raw
    pure 0

/-- `lung-queue fleet-publish TENANT`: the same view as `fleet-view`, sent to the console's edge ingest as one authenticated `PUT` (`LungSpec.FleetPublish.run`). The profile keys are `fleet_ingest_url`, `fleet_ingest_token_env` (the NAME of the variable that holds the bearer token) and `fleet_publish_timeout_ms`; the last published form is `$LUNG_HOME/fleet-published.json`. -/
def fleetPublish (c : Conn) (tenant : String) : IO UInt32 := do
  pure (← LungSpec.FleetPublish.run (publishPorts c) tenant).toUInt32


/-- The ports of `LungSpec.RegisterRun`: three read queries (goals, initiatives, asks), file read for seed import, and SQL exec. -/
def registerPorts (c : Conn) : LungSpec.RegisterRun.Ports IO where
  -- State-port queries carry the compiled-in `StateVersion.schemaVersion` when `c.schemaVersion` is set.
  queryGoals := do
    let sql := "select json_build_object('slug', slug, 'title', title, 'priority', priority) from lung.goals where slug <> 'unassigned' order by priority, slug"
    pure ((← run c sql []).map LungSpec.QueueCli.rows)
  queryInitiatives := do
    let sql := "select json_build_object('slug', i.slug, 'goal_slug', case when g.slug = 'unassigned' then null else g.slug end, 'title', i.title, 'status', i.summary, 'next_step', i.next_step_note, 'waits_on', i.waiting_on_ref, 'priority', i.priority) from lung.initiatives i left join lung.goals g on g.goal_id = i.goal_id where i.status not in ('completed', 'abandoned') order by i.priority, i.slug"
    pure ((← run c sql []).map LungSpec.QueueCli.rows)
  queryAsks := do
    let sql := "select json_build_object('ask_id', ask_id::text, 'question', question, 'reason_code', reason_code, 'status', status, 'priority_rank', priority_rank) from lung.asks where status = 'open' order by priority_rank, ask_id"
    pure ((← run c sql []).map LungSpec.QueueCli.rows)
  readFile path := attempt (IO.FS.readFile path)
  execSql sql := run c sql []
  out := IO.println
  errLine := IO.eprintln

/-- The ports of `LungSpec.ProviderConfig`: queries `lung.project_providers` and `lung.project_model_routes`, reads files, and executes transactional SQL. -/
def providerPorts (c : Conn) : LungSpec.ProviderConfig.Ports IO where
  queryProviders pidOpt := do
    pure ((← run c (LungSpec.ProviderConfig.selectProvidersSql pidOpt) []).map LungSpec.QueueCli.rows)
  queryRoutes pidOpt := do
    pure ((← run c (LungSpec.ProviderConfig.selectRoutesSql pidOpt) []).map LungSpec.QueueCli.rows)
  readFile path := attempt (IO.FS.readFile path)
  execSql sql := run c sql []
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

/-- The ports of `LungSpec.StewardAgreement.runReport`: queries compared shadow proposals from `lung.steward_shadow_proposals` and reads `LUNG_STEWARD_GATE_POLICY`. -/
def stewardReportPorts (c : Conn) : LungSpec.StewardAgreement.Ports IO where
  queryCompared projOpt := do
    let vars := match projOpt with
      | some pid => [("project_id", pid)]
      | none => []
    pure ((← run c (LungSpec.StewardAgreement.selectComparedSql projOpt) vars).map LungSpec.QueueCli.rows)
  readPolicyEnv := do pure (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_STEWARD_GATE_POLICY"))
  out := IO.println
  errLine := IO.eprintln

/-- `lung-queue steward-report [PROJECT]` with optional `LungSpec.StewardShadowGate` evaluation (`LUNG_STEWARD_GATE_FLOORS`) and `pgmq` trigger delivery (`LUNG_STEWARD_SHADOW_INBOX`). -/
def runStewardReport (c : Conn) (projOpt : Option String) : IO UInt32 := do
  let ports := stewardReportPorts c
  let floorsEnv := LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_STEWARD_GATE_FLOORS")
  match floorsEnv with
  | none => (LungSpec.StewardAgreement.runReport ports projOpt).map Nat.toUInt32
  | some rawFloors =>
    let policyEnv ← ports.readPolicyEnv
    let inboxEnv := LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_STEWARD_SHADOW_INBOX")
    let gateArgs ← match LungSpec.StewardRun.parseStewardShadowGateArgs rawFloors policyEnv inboxEnv (projOpt.getD "steward-shadow-gate") with
      | .error msg =>
        ports.errLine s!"lung-queue: steward-report: invalid LUNG_STEWARD_GATE_FLOORS: {msg}"
        return LungSpec.QueueCli.exitRefused.toUInt32
      | .ok a => pure a
    match ← ports.queryCompared projOpt with
    | .error e =>
      ports.errLine e.message
      pure e.exit.toUInt32
    | .ok lines =>
      match lines.mapM (fun l => Json.parse l >>= LungSpec.StewardAgreement.decodeObservation),
            LungSpec.StewardRun.evaluateStewardShadowGateLines gateArgs lines with
      | .error msg, _ | _, .error msg =>
        ports.errLine s!"lung-queue: steward-report: {msg}"
        pure LungSpec.QueueCli.exitRefused.toUInt32
      | .ok obs, .ok (_, trig?, gateJ) =>
        let baseJ := LungSpec.StewardAgreement.reportJson obs (some gateArgs.cfg.policy)
        let deliv ← match LungSpec.QueueCli.nonEmpty gateArgs.targetInbox, trig? with
          | some inbox, some msg =>
            match ← LungSpec.ShadowGate.sendTriggerM (run c) inbox msg 0 with
            | .error e =>
              ports.errLine e.message
              return e.exit.toUInt32
            | .ok .skipped => pure .skipped
            | .ok (.enqueued msgId) => pure (.enqueued msgId)
            | .ok .deduplicated => pure .deduplicated
          | _, _ => pure .skipped
        let shadowGateJ := LungSpec.StewardRun.shadowGateReportWithDelivery gateJ deliv
        ports.out (baseJ.mergeObj (Json.mkObj [("shadow_gate", shadowGateJ)])).compress
        pure LungSpec.QueueCli.exitOk.toUInt32

private def readDecisionPath (path : String) : IO (Except String (List (String × String))) := do
  let fp := System.FilePath.mk path
  if ← fp.isDir then
    try
      let wanted := LungSpec.DecisionsRun.selectDecisionFiles ((← fp.readDir).toList.map (·.fileName))
      let pairs ← wanted.mapM fun (name : String) => do
        let p := (fp / name).toString
        pure (p, ← IO.FS.readFile p)
      pure (.ok pairs)
    catch _ => pure (.error s!"cannot read directory {path}")
  else
    match ← attempt (IO.FS.readFile fp) with
    | some txt => pure (.ok [(path, txt)])
    | none => pure (.error s!"cannot read {path}")

/-- The ports of `LungSpec.HostProfileDb`: queries `lung.host_profiles`, reads `host.json` or multi-host JSON, and executes transactional SQL. -/
def hostsPorts (c : Conn) : LungSpec.HostProfileDb.Ports IO where
  queryHosts hostOpt := do
    pure ((← run c (LungSpec.HostProfileDb.selectHostsSql hostOpt) []).map LungSpec.QueueCli.rows)
  readFile path := attempt (IO.FS.readFile path)
  execSql sql := run c sql []
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

/-- The ports of `LungSpec.DecisionsRun`: queries `lung.decisions`, reads JSON or `00*.md` file(s)/dir, and executes transactional SQL. -/
def decisionsPorts (c : Conn) : LungSpec.DecisionsRun.Ports IO where
  queryDecisions projOpt := do
    pure ((← run c (LungSpec.DecisionsRun.selectBindingSql projOpt) []).map LungSpec.QueueCli.rows)
  readPath := readDecisionPath
  execSql sql := run c sql []
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

/-- The ports of `LungSpec.ProjectInit`: reads a project-init JSON file and executes transactional SQL. -/
def projectInitPorts (c : Conn) : LungSpec.ProjectInit.Ports IO where
  readFile path := attempt (IO.FS.readFile path)
  execSql sql := run c sql []
  out := IO.println
  errLine := IO.eprintln

private def hasCopilotLoginFile : IO Bool := do
  let prof := (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_AUTH_PROFILE")).getD "default"
  let home := LungSpec.ServeRun.homeOf (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_HOME")) (← IO.getEnv "HOME")
  let oauthDir := (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_OAUTH_DIR")).getD s!"{home}/oauth"
  let path := System.FilePath.mk s!"{oauthDir}/{prof}.json"
  path.pathExists

private def readDoctorHostId : IO (Option String) := do
  match LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_HOST") with
  | some h => pure (some h)
  | none =>
    let out ← (do pure (some (← IO.Process.output { cmd := "hostname", args := #["-s"] }).stdout)) <|> pure none
    pure (out.bind fun s => LungSpec.QueueCli.nonEmpty (some s.trimAscii.toString))

private def readMaybeFile (path : String) : IO (Option String) :=
  (try
    let txt ← IO.FS.readFile path
    pure (some txt)
  catch _ => pure none)

/-- The ports of `LungSpec.Doctor`: runs one read-only diagnostic SQL query, inspects credential env/OAuth existence, and verifies/pulls pinned Docker images. -/
def doctorPorts (c : Conn) : LungSpec.Doctor.Ports IO where
  probeDb := run c LungSpec.Doctor.probeSql []
  readCredEnv := do
    let hasLung := (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_API_KEY")).isSome
    let hasOr := (LungSpec.QueueCli.nonEmpty (← IO.getEnv "OPENROUTER_API_KEY")).isSome
    let hasCopilot ← hasCopilotLoginFile
    pure (hasLung, hasOr, hasCopilot)
  readHostId := readDoctorHostId
  readMaybeFile := readMaybeFile
  dockerInfoOk :=
    (do let out ← IO.Process.output { cmd := "docker", args := #["info"] }; pure (out.exitCode == 0)) <|> pure false
  dockerInspectOk img :=
    (do let out ← IO.Process.output { cmd := "docker", args := #["image", "inspect", img] }; pure (out.exitCode == 0)) <|> pure false
  dockerPullOk img :=
    (do let out ← IO.Process.output { cmd := "docker", args := #["pull", "-q", img] }; pure (out.exitCode == 0)) <|> pure false
  repoRoot := IO.getEnv "LUNG_REPO"
  out := IO.println
  errLine := IO.eprintln

def cancel (c : Conn) (q id : String) : IO (Except Err Bool) := yes c "select lung.cancel(:'q', :'id')" [("q", q), ("id", id)]
def release (c : Conn) (q : String) (msg : Nat) : IO (Except Err Bool) := yes c "select lung.release(:'q', :'m'::bigint)" [("q", q), ("m", toString msg)]
def closeQueue (c : Conn) (q : String) : IO (Except Err Bool) := yes c "select lung.close_queue(:'q')" [("q", q)]
def openQueue (c : Conn) (q : String) : IO (Except Err Unit) := do pure ((← run c "select lung.open_queue(:'q')" [("q", q)]).map fun _ => ())
def ping (c : Conn) : IO (Except Err String) := run c "select 'ok ' || session_user" []

/-! ## The command line: the verbs and exit codes of `pool/lung-q` -/

/-- Connection built solely from environment DB pointer variables (`LUNG_POOL_HOST` / `PGHOST`,
`LUNG_POOL_PORT` / `PGPORT`, `LUNG_POOL_DB` / `PGDATABASE`, `LUNG_POOL_USER` / `PGUSER`, `PGSSLMODE`),
without reading any local `host.json` file (decision 0080). -/
def connFromEnvOnly : IO (Except String Conn) := do
  let get (k : String) : IO (Option String) := do pure (LungSpec.QueueCli.nonEmpty (← IO.getEnv k))
  let firstEnv (a b : String) : IO (Option String) := do
    match ← get a with
    | some v => pure (some v)
    | none => get b
  let psql := LungSpec.QueueCli.clientOf (← get "LUNG_POOL_PSQL")
  let rest := ⟨← IO.getEnv "PGCONNECT_TIMEOUT", (← get "PGPASSWORD").isSome, ← IO.getEnv "PGPASSFILE", LungSpec.ServeRun.homeOf (← get "LUNG_HOME") (← IO.getEnv "HOME")⟩
  pure ((LungSpec.QueueConn.clientEnv Json.null
    (← firstEnv "LUNG_POOL_HOST" "PGHOST")
    (← firstEnv "LUNG_POOL_PORT" "PGPORT")
    (← firstEnv "LUNG_POOL_DB" "PGDATABASE")
    (← firstEnv "LUNG_POOL_USER" "PGUSER")
    (← IO.getEnv "PGSSLMODE") rest).map fun env => { psql, env := env.toArray })

/-- The connection, from the host profile and the environment: the address and the role are `LungSpec.QueueConn.addrOf`'s (the environment's `LUNG_POOL_HOST`, `LUNG_POOL_PORT`, `LUNG_POOL_DB`, `LUNG_POOL_USER` over the profile's `queue` and `id`; the role may be the profile's `queue.user`, and `PGSSLMODE` or `queue.sslmode` is handed to every `psql` as `PGSSLMODE`; a key in neither is
a refusal that names it, never a default). This only reads the profile file and the environment and adds what is the operator's: the connect timeout, and the password from `PGPASSWORD` or from `PGPASSFILE` (default `$LUNG_HOME/pool.pgpass`; the secret
store stays a port); `LUNG_POOL_PSQL` names another client command. -/
def connFromProfile (profilePath : String) : IO (Except String Conn) := do
  let get (k : String) : IO (Option String) := do pure (LungSpec.QueueCli.nonEmpty (← IO.getEnv k))
  let text ← (try IO.FS.readFile profilePath catch _ => pure "")
  let psql := LungSpec.QueueCli.clientOf (← get "LUNG_POOL_PSQL")
  let rest := ⟨← IO.getEnv "PGCONNECT_TIMEOUT", (← get "PGPASSWORD").isSome, ← IO.getEnv "PGPASSFILE", LungSpec.ServeRun.homeOf (← get "LUNG_HOME") (← IO.getEnv "HOME")⟩
  pure ((LungSpec.QueueConn.clientEnv (LungSpec.QueueConn.profileJson text) (← IO.getEnv "LUNG_POOL_HOST") (← IO.getEnv "LUNG_POOL_PORT") (← IO.getEnv "LUNG_POOL_DB") (← IO.getEnv "LUNG_POOL_USER") (← IO.getEnv "PGSSLMODE") rest).map fun env => { psql, env := env.toArray })

/-- Attach the compiled-in `LungSpec.StateVersion.schemaVersion` contract to a `Conn` for state-table queries. -/
def withStateVersion (c : Conn) (schemaVersion : String := LungSpec.StateVersion.schemaVersion) : Conn :=
  { c with schemaVersion := some schemaVersion }

/-- The connection of a command that is not handed a profile: the profile is `$LUNG_HOST_PROFILE` (default `$LUNG_HOME/host.json`). -/
def connFromHost : IO (Except String Conn) := do
  let home := LungSpec.ServeRun.homeOf (LungSpec.QueueCli.nonEmpty (← IO.getEnv "LUNG_HOME")) (← IO.getEnv "HOME")
  connFromProfile (LungSpec.QueueConn.profilePathOf (← IO.getEnv "LUNG_HOST_PROFILE") home)

/-- Exit codes (`LungSpec.QueueCli`): 0 answered, 10 a typed no (sent before, nothing to claim, a refused renewal or finish), 3 the database is unreachable, 2 a usage error or a query the database refused. -/
def report {α : Type} (r : Except Err α) (ok : α → IO UInt32) : IO UInt32 :=
  match r with
  | .ok a => ok a
  | .error e => do IO.eprintln e.message; pure e.exit.toUInt32

def yesNo (r : Except Err Bool) : IO UInt32 := report r fun b => pure (LungSpec.QueueCli.exitOfBool b).toUInt32

private def readAssignment (c : Conn) (engagement item : String) : IO (Except Err (Option String)) := do
  let (sql, vars) := LungSpec.EngagementResult.query engagement item
  pure (reading (← run c sql vars) (LungSpec.EngagementResult.read engagement item))

private def assignmentPort (cap : LungSpec.QueueFindingPort.Capability) (c : Conn)
    (engagement item : String) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let invokeBound := fun (op : LungSpec.QueueFindingPort.Capability) => do
    try
      match op with
      | .finding => pure (← readAssignment c engagement item).toOption.join
      | .delegate =>
        let (sql, vars) := LungSpec.QueueFindingPort.submitQuery engagement item
        let msg := reading (← run c sql vars) LungSpec.QueueCli.readMsg
        pure (msg.toOption.join.map LungSpec.QueueFindingPort.submitted)
    catch _ => pure none
  let mut phase := LungSpec.QueueFindingPort.Phase.fresh
  repeat
    let line ← input.getLine
    if line.isEmpty then return 0
    let some (next, action) := LungSpec.QueueFindingPort.step cap phase line | return 2
    phase := next
    if let some reply ← LungSpec.QueueFindingPort.execute cap invokeBound action then
      output.putStrLn reply
      output.flush
  return 0

/-- What each command does against the store: the line was read by `LungSpec.QueueCli.parse`, and `Cmd.dispatch` hands each handler its command's fields. -/
def handlers (c : Conn) : LungSpec.QueueCli.Handlers (IO UInt32) where
  send q id body delay := do report (← send c q id body delay) fun o => do
    if let some m := o then IO.println m
    pure (LungSpec.QueueCli.exitOfOpt o).toUInt32
  claim q id lease := do report (← claim c q id lease) fun o => do
    if let some cl := o then IO.println cl.line
    pure (LungSpec.QueueCli.exitOfOpt o).toUInt32
  renew q m g l := do yesNo (← renew c q m g l)
  finish q m g o := do yesNo (← finish c q m g o)
  snapshot q := do report (← snapshot c q) fun ls => do ls.forM IO.println; pure 0
  outcomes q := do report (← outcomes c q) fun ls => do ls.forM IO.println; pure 0
  cancel q id := do yesNo (← cancel c q id)
  release q m := do yesNo (← release c q m)
  open_ q := do report (← openQueue c q) fun _ => pure 0
  close q := do yesNo (← closeQueue c q)
  fleetView t := fleetView c t
  fleetPublish t := fleetPublish c t
  todaySummary j := todaySummary c j
  itemsPage l o s q p := itemsPage c l o s q p
  health := LungSpec.HealthRun.exit { fleetPorts c with outcomes := outcomes c "pool" }
  register asJson := (LungSpec.RegisterRun.runRegister (registerPorts c) asJson).map Nat.toUInt32
  registerImport p := (LungSpec.RegisterRun.runImport (registerPorts c) p).map Nat.toUInt32
  providers proj := (LungSpec.ProviderConfig.runProviders (providerPorts c) proj).map Nat.toUInt32
  providersImport p := (LungSpec.ProviderConfig.runImport (providerPorts c) p).map Nat.toUInt32
  stewardReport proj := runStewardReport c proj
  decisions asJson proj := (LungSpec.DecisionsRun.runDecisions (decisionsPorts c) asJson proj).map Nat.toUInt32
  decisionsImport p := (LungSpec.DecisionsRun.runImport (decisionsPorts c) p).map Nat.toUInt32
  hosts asJson hid := (LungSpec.HostProfileDb.runHosts (hostsPorts c) asJson hid).map Nat.toUInt32
  hostsImport p := (LungSpec.HostProfileDb.runImport (hostsPorts c) p).map Nat.toUInt32
  projectInit p := (LungSpec.ProjectInit.runProjectInit (projectInitPorts c) p).map Nat.toUInt32
  doctor asJson := (LungSpec.Doctor.runDoctor (doctorPorts c) asJson).map Nat.toUInt32
  ping := do report (← ping c) fun s => do IO.println s; pure 0
  submitAssignment id := do
    let (sql, vars) := LungSpec.QueueCli.assignmentQuery id
    report (reading (← run c sql vars) LungSpec.QueueCli.readMsg) fun msg => do
      if let some n := msg then IO.println n
      pure (LungSpec.QueueCli.exitOfOpt msg).toUInt32
  assignmentResult engagement item := do
    report (← readAssignment c engagement item) fun result => do
      if let some line := result then IO.println line
      pure (LungSpec.QueueCli.exitOfOpt result).toUInt32
  findingPort engagement item := assignmentPort .finding c engagement item
  delegatePort engagement item := assignmentPort .delegate c engagement item
  requestFinding session request profile version := do
    let source ← (← IO.getStdin).readToEnd
    let (sql, vars) := LungSpec.FindingRequest.query session request profile version source
    match reading (← run c sql vars) LungSpec.FindingRequest.read with
    | .error e => return e.exit.toUInt32 -- driver errors may include evidence
    | .ok result =>
      if let some line := result then IO.println line
      return (LungSpec.QueueCli.exitOfOpt result).toUInt32
  investigations session := do
    let (sql, vars) := LungSpec.Investigation.listQuery session
    report (reading (← run c sql vars) LungSpec.Investigation.read) fun result => do
      if let some line := result then IO.println line
      return (LungSpec.QueueCli.exitOfOpt result).toUInt32
  cancelInvestigation session request := do
    let (sql, vars) := LungSpec.Investigation.cancelQuery session request
    yesNo (← yes c sql vars)
  specialists session := do
    let (sql, vars) := LungSpec.CaptainRoster.query session
    report (reading (← run c sql vars) LungSpec.CaptainRoster.read) fun result => do
      if let some line := result then IO.println line
      pure (LungSpec.QueueCli.exitOfOpt result).toUInt32

def cli (c : Conn) (args : List String) : IO UInt32 :=
  match LungSpec.QueueCli.parse args with
  | .ok cmd => cmd.dispatch (handlers c)
  | .error r => do IO.eprintln r.message; pure r.exit.toUInt32

def main (args : List String) : IO UInt32 := do
  match ← connFromHost with
  | .error why => IO.eprintln s!"lung-queue: {why}"; pure 2
  | .ok c => cli c args

/-- Whether `hostId` is marked `draining` or disabled (`not enabled`) in `lung.capacity_pools`.
    Enrolled workers require explicit permission to start. -/
def isHostDraining (c : Conn) (hostId : String) : IO Bool := do
  let sql := match c.authority with
    | .enrolledWorker => "select lung_worker.draining()"
    | .operatorProfile => "select case when exists (select 1 from lung.capacity_pools where pool_id = :'host_id' and (draining or not enabled)) then 't' else 'f' end"
  pure (c.authority.stopAdmission (← run c sql [("host_id", hostId)]).toOption)

end Lung.PoolQueue
