import LeanJson.Compat
import LungSpec.TelemetryShip
/-! # LungSpec.TelemetryBackup: pure ClickHouse `BACKUP` statement planning and status decoding (Telemetry P0)

Wired into `Lung.TelemetryBackup` (`lung-telemetry backup`).

The pure specification of planning a ClickHouse `BACKUP DATABASE` statement and decoding `system.backups` / `BACKUP` response rows (`FORMAT JSONEachRow`):
* **Profile (`Cfg.ofProfile`)**: reads `telemetry.backup` (`endpoint`, `database`, `user`, `password_env`, `timeout_ms`, `disk`, `path_prefix`) from the host profile. Absent or `false` is OFF (`ok none`). No defaults of ours for any field (`docs/limits.md`: `timeout_ms` prevents a hung connection holding the backup client). `disk` is validated with `TelemetryShip.isSafeIdent`; `path_prefix` is non-empty and must not contain `'`, `\`, or NUL (`isSafeBackupPath`) so the `Disk(...)` destination path is safe in SQL literals.
* **Backup destination & statement (`Target`, `backupPath`, `backupSql`, `statusSql`, `queryUrl`)**:
  - `backupPath prefix stamp`: deterministic relative path `<prefix>/<stamp>` (stripping trailing `/` on `prefix` and leading `/` on `stamp`, or just `stamp` if `prefix` is empty after trimming).
  - `backupSql c target base?`: generates `BACKUP DATABASE {database:Identifier} TO Disk('{disk}', '{path}')` (plus ` SETTINGS base_backup = Disk('{disk}', '{base}')` when `base? = some base` for incremental backups, or `ASYNC` when `async = true`).
  - `statusSql`: `SELECT id, name, status, error, start_time, end_time, total_size, compressed_size FROM system.backups WHERE name = {name:String} ORDER BY start_time DESC LIMIT 1 FORMAT JSONEachRow` (parameterized query; `LIMIT 1` bounds the status lookup to the latest entry for that backup name).
* **Status decoding (`BackupStatus`, `StatusRow`, `decodeStatus`, `readLatestStatus`)**:
  - Closed sum `BackupStatus`: `creatingBackup`, `backupCreated`, `backupFailed`, `restoring`, `restored`, `restoreFailed` (mapped from ClickHouse `system.backups` `status` strings `CREATING_BACKUP`, `BACKUP_CREATED`, `BACKUP_FAILED`, `RESTORING`, `RESTORED`, `RESTORE_FAILED`). Unknown status strings fail closed with `.error`.
  - `BackupStatus.isTerminal` and `BackupStatus.isSuccess`: proved total predicates over the closed sum.
  - `decodeStatus`: decodes a `JSONEachRow` object from `system.backups` or `BACKUP ... ASYNC FORMAT JSONEachRow` into `StatusRow`.

Proved (each with a witness): `ofProfile_absent`, `ofProfile_false`, `ofProfile_backup_false`, `isSafeBackupPath_rejects_quote`, `isSafeBackupPath_rejects_backslash`, `isSafeBackupPath_empty`, `backupSql_full_ok`, `backupSql_incremental_ok`, `statusRoundtrip`, `isTerminal_iff`, `isSuccess_implies_terminal`.

incubating: none (specific to lung's telemetry). -/
namespace LungSpec.TelemetryBackup
open LeanJson.Compat

/-- Operator settings under `telemetry.backup` in the host profile: all data, no default of ours. -/
structure Cfg where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : Nat
  disk : String
  pathPrefix : String
  deriving DecidableEq, BEq, Repr

/-- Typed refusals of the backup profile reader, statement planner, and status decoder. -/
inductive Refusal where
  | missing (key : String)
  | badValue (key : String)
  | unsetEnv (varName : String)
  | badStatus (status : String)
  | badRow (line : String)
  deriving DecidableEq, BEq, Repr

def Refusal.message : Refusal → String
  | .missing k => s!"lung-telemetry: missing required profile key `{k}` (there is no default)"
  | .badValue k => s!"lung-telemetry: invalid value for profile key `{k}`"
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` (named by `telemetry.backup.password_env`) is unset or empty"
  | .badStatus s => s!"lung-telemetry: unknown ClickHouse backup status `{s}`"
  | .badRow l => s!"lung-telemetry: unreadable backup status row: {l}"

/-- Safe SQL single-quoted path segment for ClickHouse `Disk(disk, path)`: non-empty, no `'`, `\`, control chars (`< 0x20`), or `..` traversal. -/
def isSafeBackupPath (s : String) : Bool :=
  !s.isEmpty &&
  s.toList.all (fun c => c != '\'' && c != '\\' && c.toNat >= 32) &&
  !(s.splitOn "/").any (· == "..")

theorem isSafeBackupPath_rejects_quote : isSafeBackupPath "a'b" = false := by decide
theorem isSafeBackupPath_rejects_backslash : isSafeBackupPath "a\\b" = false := by decide
#guard isSafeBackupPath "tel/../etc" == false
theorem isSafeBackupPath_empty : isSafeBackupPath "" = false := by decide

private def reqStr (j : Json) (path k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then .error (.badValue path) else .ok s
  | .ok .null | .error _ => .error (.missing path)
  | .ok _ => .error (.badValue path)

private def reqPosNat (j : Json) (path k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .ok .null => .error (.missing path)
  | .ok v => match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error (.badValue path)
    | .error _ => .error (.badValue path)
  | .error _ => .error (.missing path)

/-- Read `telemetry.backup` from the host profile: absent or `false` is OFF (`ok none`). -/
def Cfg.ofProfile (prof : Json) : Except Refusal (Option Cfg) := do
  match prof.getObjVal? "telemetry" with
  | .error _ | .ok .null | .ok (.bool false) => .ok none
  | .ok (.obj _) =>
    let tel := prof.getObjValD "telemetry"
    match tel.getObjVal? "backup" with
    | .error _ | .ok .null | .ok (.bool false) => .ok none
    | .ok b => do
      let endpoint ← reqStr b "telemetry.backup.endpoint" "endpoint"
      let database ← reqStr b "telemetry.backup.database" "database"
      if !TelemetryShip.isSafeIdent database then throw (.badValue "telemetry.backup.database")
      let user ← reqStr b "telemetry.backup.user" "user"
      let passwordEnv ← reqStr b "telemetry.backup.password_env" "password_env"
      if !TelemetryShip.isEnvVarName passwordEnv then throw (.badValue "telemetry.backup.password_env")
      let timeoutMs ← reqPosNat b "telemetry.backup.timeout_ms" "timeout_ms"
      if timeoutMs > TelemetryShip.maxTimeoutMs then throw (.badValue "telemetry.backup.timeout_ms")
      let disk ← reqStr b "telemetry.backup.disk" "disk"
      if !TelemetryShip.isSafeIdent disk then throw (.badValue "telemetry.backup.disk")
      let pathPrefix ← reqStr b "telemetry.backup.path_prefix" "path_prefix"
      if !isSafeBackupPath pathPrefix then throw (.badValue "telemetry.backup.path_prefix")
      pure (some { endpoint, database, user, passwordEnv, timeoutMs, disk, pathPrefix })
  | .ok _ => .error (.badValue "telemetry")

theorem ofProfile_absent : Cfg.ofProfile (Json.mkObj []) = .ok none := rfl
theorem ofProfile_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.bool false)]) = .ok none := rfl
theorem ofProfile_backup_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("backup", Json.bool false)])]) = .ok none := rfl

def sampleProf : Json :=
  Json.mkObj [("telemetry", Json.mkObj [
    ("backup", Json.mkObj [
      ("endpoint", Json.str "http://127.0.0.1:8123"),
      ("database", Json.str "tel_db"),
      ("user", Json.str "tel_admin"),
      ("password_env", Json.str "TEL_ADMIN_PASSWORD"),
      ("timeout_ms", Json.num 30000),
      ("disk", Json.str "nas_backups"),
      ("path_prefix", Json.str "lung/telemetry")
    ])
  ])]

#guard (Cfg.ofProfile sampleProf).toOption == some (some ⟨"http://127.0.0.1:8123", "tel_db", "tel_admin", "TEL_ADMIN_PASSWORD", 30000, "nas_backups", "lung/telemetry"⟩)

/-! ## Backup statement planning -/

/-- A planned backup target: `stamp` (e.g. UTC timestamp or run tag), optional `baseBackup` path for incremental backups, and whether to run `ASYNC`. -/
structure Plan where
  stamp : String
  baseBackup : Option String := none
  async : Bool := false
  deriving DecidableEq, BEq, Repr

/-- Strip trailing `/` from `prefix` and leading `/` from `stamp`, then join with `/`. -/
def backupPath (pathPrefix stamp : String) : String :=
  let p := TelemetryShip.trimSlash pathPrefix
  let s := String.ofList (stamp.toList.dropWhile (· == '/'))
  if p.isEmpty then s else if s.isEmpty then p else p ++ "/" ++ s

#guard backupPath "lung/telemetry/" "/2026-11-24T00:00:00Z" == "lung/telemetry/2026-11-24T00:00:00Z"
#guard backupPath "" "2026-11-24" == "2026-11-24"

/-- Validate a `Plan` against `Cfg` and emit the ClickHouse `BACKUP DATABASE` SQL statement.
Fails closed if `stamp` or `baseBackup` is invalid for a SQL `Disk(...)` literal. -/
def backupSql (c : Cfg) (p : Plan) : Except Refusal String := do
  let dest := backupPath c.pathPrefix p.stamp
  if !isSafeBackupPath dest then throw (.badValue "backup.stamp")
  let baseClause ← match p.baseBackup with
    | none => pure ""
    | some b =>
      if !isSafeBackupPath b then throw (.badValue "backup.baseBackup")
      pure (" SETTINGS base_backup = Disk('" ++ c.disk ++ "', '" ++ b ++ "')")
  let asyncClause := if p.async then " ASYNC" else ""
  pure ("BACKUP DATABASE " ++ c.database ++ " TO Disk('" ++ c.disk ++ "', '" ++ dest ++ "')" ++ baseClause ++ asyncClause ++ " FORMAT JSONEachRow")

theorem backupSql_full_ok (c : Cfg) (p : Plan) (sql : String)
    (hNone : p.baseBackup = none) (hAsync : p.async = false)
    (hOk : backupSql c p = .ok sql) :
    sql = "BACKUP DATABASE " ++ c.database ++ " TO Disk('" ++ c.disk ++ "', '" ++ backupPath c.pathPrefix p.stamp ++ "') FORMAT JSONEachRow" := by
  simp [backupSql, hNone, hAsync] at hOk
  split at hOk
  · contradiction
  · cases hOk; simp [String.append_assoc]

theorem backupSql_incremental_ok (c : Cfg) (p : Plan) (b sql : String)
    (hBase : p.baseBackup = some b) (hAsync : p.async = true)
    (hOk : backupSql c p = .ok sql) :
    sql = "BACKUP DATABASE " ++ c.database ++ " TO Disk('" ++ c.disk ++ "', '" ++ backupPath c.pathPrefix p.stamp ++ "') SETTINGS base_backup = Disk('" ++ c.disk ++ "', '" ++ b ++ "') ASYNC FORMAT JSONEachRow" := by
  simp [backupSql, hBase, hAsync] at hOk
  split at hOk
  · contradiction
  · split at hOk
    · contradiction
    · cases hOk
      simp only [String.append_assoc]
      rfl

-- Non-vacuity witnesses for `backupSql_full_ok` and `backupSql_incremental_ok`.
#guard backupSql ⟨"http://127.0.0.1:8123", "tel_db", "tel_admin", "TEL_ADMIN_PASSWORD", 30000, "nas_backups", "lung/telemetry"⟩
    ⟨"2026-11-24T000000Z", none, false⟩ ==
    .ok "BACKUP DATABASE tel_db TO Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z') FORMAT JSONEachRow"

#guard backupSql ⟨"http://127.0.0.1:8123", "tel_db", "tel_admin", "TEL_ADMIN_PASSWORD", 30000, "nas_backups", "lung/telemetry"⟩
    ⟨"2026-11-24T010000Z", some "lung/telemetry/2026-11-24T000000Z", true⟩ ==
    .ok "BACKUP DATABASE tel_db TO Disk('nas_backups', 'lung/telemetry/2026-11-24T010000Z') SETTINGS base_backup = Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z') ASYNC FORMAT JSONEachRow"

/-- Parameterized `SELECT` over `system.backups` for the latest status of a backup `name` (1 row limit bounds status lookup). -/
def statusSql : String :=
  "SELECT id, name, status, error, " ++
  "toString(start_time) AS start_time, toString(end_time) AS end_time, " ++
  "total_size, compressed_size " ++
  "FROM system.backups " ++
  "WHERE name = {name:String} " ++
  "ORDER BY start_time DESC " ++
  "LIMIT 1 " ++
  "FORMAT JSONEachRow"

/-- Build the ClickHouse HTTP URL for a `BACKUP` statement (no query parameters needed beyond `database`). -/
def backupUrl (c : Cfg) : String :=
  TelemetryShip.trimSlash c.endpoint ++ "/?database=" ++ TelemetryShip.pctEncode c.database

/-- Build the ClickHouse HTTP URL for `statusSql` with URL-encoded `param_name`. -/
def statusUrl (c : Cfg) (name : String) : String :=
  TelemetryShip.trimSlash c.endpoint ++
    "/?database=" ++ TelemetryShip.pctEncode c.database ++
    "&param_name=" ++ TelemetryShip.pctEncode name

#guard statusUrl ⟨"http://127.0.0.1:8123/", "tel_db", "u", "PW", 1000, "d", "p"⟩ "Disk('d', 'p/1')" ==
  "http://127.0.0.1:8123/?database=tel_db&param_name=Disk%28%27d%27%2C%20%27p%2F1%27%29"

/-! ## Backup status decoding (`system.backups` / `BACKUP ... FORMAT JSONEachRow`) -/

/-- Closed sum of ClickHouse `system.backups` `status` enum values. -/
inductive BackupStatus where
  | creatingBackup
  | backupCreated
  | backupFailed
  | restoring
  | restored
  | restoreFailed
  deriving DecidableEq, BEq, Repr

def BackupStatus.toWire : BackupStatus → String
  | .creatingBackup => "CREATING_BACKUP"
  | .backupCreated => "BACKUP_CREATED"
  | .backupFailed => "BACKUP_FAILED"
  | .restoring => "RESTORING"
  | .restored => "RESTORED"
  | .restoreFailed => "RESTORE_FAILED"

def BackupStatus.ofWire (s : String) : Except Refusal BackupStatus :=
  match s with
  | "CREATING_BACKUP" => .ok .creatingBackup
  | "BACKUP_CREATED" => .ok .backupCreated
  | "BACKUP_FAILED" => .ok .backupFailed
  | "RESTORING" => .ok .restoring
  | "RESTORED" => .ok .restored
  | "RESTORE_FAILED" => .ok .restoreFailed
  | _ => .error (.badStatus s)

theorem statusRoundtrip (st : BackupStatus) : BackupStatus.ofWire st.toWire = .ok st := by
  cases st <;> rfl

/-- Whether a backup/restore status is terminal (no longer in progress). -/
def BackupStatus.isTerminal : BackupStatus → Bool
  | .creatingBackup | .restoring => false
  | .backupCreated | .backupFailed | .restored | .restoreFailed => true

/-- Whether a backup/restore status represents a completed success. -/
def BackupStatus.isSuccess : BackupStatus → Bool
  | .backupCreated | .restored => true
  | _ => false

theorem isTerminal_iff (st : BackupStatus) :
    st.isTerminal = true ↔ st ≠ .creatingBackup ∧ st ≠ .restoring := by
  cases st <;> simp [BackupStatus.isTerminal]

theorem isSuccess_implies_terminal (st : BackupStatus) (h : st.isSuccess = true) :
    st.isTerminal = true := by
  cases st <;> simp_all [BackupStatus.isSuccess, BackupStatus.isTerminal]

#guard BackupStatus.ofWire "UNKNOWN_STATUS" == .error (.badStatus "UNKNOWN_STATUS")

/-- One row from `system.backups` or `BACKUP ... FORMAT JSONEachRow`. -/
structure StatusRow where
  id : String
  name : String
  status : BackupStatus
  error : String
  startTime : String
  endTime : String
  totalSize : Nat
  compressedSize : Nat
  deriving DecidableEq, BEq, Repr

private def jsonStrField (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | _ => .error (.badRow k)

private def jsonOptStrField (j : Json) (k : String) (default : String := "") : Except Refusal String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | .ok .null | .error _ => .ok default
  | _ => .error (.badRow k)

private def jsonNatField (j : Json) (k : String) (default : Nat := 0) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .ok (.num n) => if n.exponent == 0 && 0 ≤ n.mantissa then .ok n.mantissa.natAbs else .error (.badRow k)
  | .ok (.str s) => match s.toNat? with | some n => .ok n | none => .error (.badRow k)
  | .ok .null | .error _ => .ok default
  | .ok _ => .error (.badRow k)

/-- Decode one `JSONEachRow` object from `system.backups` or `BACKUP ... FORMAT JSONEachRow` into `StatusRow`. -/
def decodeStatus (j : Json) : Except Refusal StatusRow := do
  let id ← jsonStrField j "id"
  let name ← jsonOptStrField j "name"
  let statusStr ← jsonStrField j "status"
  let status ← BackupStatus.ofWire statusStr
  let error ← jsonOptStrField j "error"
  let startTime ← jsonOptStrField j "start_time"
  let endTime ← jsonOptStrField j "end_time"
  let totalSize ← jsonNatField j "total_size"
  let compressedSize ← jsonNatField j "compressed_size"
  pure { id, name, status, error, startTime, endTime, totalSize, compressedSize }

/-- Decode the first non-empty `JSONEachRow` line from a `system.backups` or `BACKUP` response; `ok none` when empty. -/
def readLatestStatus (body : String) : Except Refusal (Option StatusRow) :=
  let lines := (body.splitOn "\n").filter (fun l => !(l.trimAscii.toString.isEmpty))
  match lines with
  | [] => .ok none
  | l :: _ =>
    match Json.parse l with
    | .error _ => .error (.badRow l)
    | .ok j => (decodeStatus j).map some

#guard readLatestStatus "" == .ok none

private def sampleStatusJson : String :=
  "{\"id\":\"b-123\",\"name\":\"Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z')\",\"status\":\"BACKUP_CREATED\",\"error\":\"\",\"start_time\":\"2026-11-24 00:00:00\",\"end_time\":\"2026-11-24 00:00:12\",\"total_size\":\"1048576\",\"compressed_size\":524288}\n"

-- Non-vacuity: a valid `system.backups` `JSONEachRow` line decodes into the expected `StatusRow`.
#guard readLatestStatus sampleStatusJson == .ok (some {
  id := "b-123"
  name := "Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z')"
  status := .backupCreated
  error := ""
  startTime := "2026-11-24 00:00:00"
  endTime := "2026-11-24 00:00:12"
  totalSize := 1048576
  compressedSize := 524288 })

/-! ## CLI parsing and JSON row rendering (`lung-telemetry backup`) -/

/-- Parsed `lung-telemetry backup` CLI arguments. -/
structure Cli where
  profile : Option String := none
  stamp : Option String := none
  baseBackup : Option String := none
  async : Bool := false
  statusName : Option String := none
  deriving DecidableEq, BEq, Repr

/-- Parse flags after `backup`: `--async`, `--stamp STAMP`, `--base BASE`, `--status NAME`,
and an optional positional profile path (at most one of each, no unknown flags). -/
def parseFlags (c : Cli) : List String → Option Cli
  | [] => some c
  | "--async" :: r => if c.async then none else parseFlags { c with async := true } r
  | "--stamp" :: s :: r => if c.stamp.isSome then none else parseFlags { c with stamp := some s } r
  | "--base" :: b :: r => if c.baseBackup.isSome then none else parseFlags { c with baseBackup := some b } r
  | "--status" :: n :: r => if c.statusName.isSome then none else parseFlags { c with statusName := some n } r
  | x :: r =>
    if x.startsWith "-" then none
    else if c.profile.isSome then none
    else parseFlags { c with profile := some x } r

/-- Parse `lung-telemetry backup` CLI arguments. -/
def parseCli : List String → Option Cli
  | "backup" :: r => parseFlags {} r
  | _ => none

/-- Usage line printed when `parseCli` rejects the arguments. -/
def usage : String :=
  "usage: lung-telemetry backup [PROFILE.json] [--stamp STAMP] [--base BASE] [--async] [--status NAME]"

/-- Render a `StatusRow` as a compact JSON line for `lung-telemetry backup` stdout. -/
def renderRow (r : StatusRow) : String :=
  (Json.mkObj [
    ("id", .str r.id),
    ("name", .str r.name),
    ("status", .str r.status.toWire),
    ("error", .str r.error),
    ("start_time", .str r.startTime),
    ("end_time", .str r.endTime),
    ("total_size", Json.num r.totalSize),
    ("compressed_size", Json.num r.compressedSize)
  ]).compress

theorem parseCli_empty : parseCli [] = none := rfl

theorem parseCli_other (cmd : String) (r : List String) (h : cmd ≠ "backup") :
    parseCli (cmd :: r) = none := by
  simp [parseCli, h]

theorem parseFlags_async_dup (c : Cli) (r : List String) (h : c.async = true) :
    parseFlags c ("--async" :: r) = none := by
  simp [parseFlags, h]

theorem parseFlags_stamp_dup (c : Cli) (s : String) (r : List String) (h : c.stamp.isSome = true) :
    parseFlags c ("--stamp" :: s :: r) = none := by
  simp [parseFlags, h]

theorem parseFlags_base_dup (c : Cli) (b : String) (r : List String) (h : c.baseBackup.isSome = true) :
    parseFlags c ("--base" :: b :: r) = none := by
  simp [parseFlags, h]

theorem parseFlags_status_dup (c : Cli) (n : String) (r : List String) (h : c.statusName.isSome = true) :
    parseFlags c ("--status" :: n :: r) = none := by
  simp [parseFlags, h]

theorem parseFlags_unknown_flag (c : Cli) (x : String) (r : List String)
    (_h1 : x ≠ "--async") (h2 : x ≠ "--stamp") (h3 : x ≠ "--base") (h4 : x ≠ "--status")
    (hDash : x.startsWith "-" = true) :
    parseFlags c (x :: r) = none := by
  cases r with
  | nil => simp [parseFlags, hDash]
  | cons y ys => simp [parseFlags, h2, h3, h4, hDash]

-- Non-vacuity examples for CLI parsing and `renderRow`.
#guard parseCli ["backup"] == some {}
#guard parseCli ["backup", "p.json", "--stamp", "s1", "--base", "b0", "--async"] ==
  some { profile := some "p.json", stamp := some "s1", baseBackup := some "b0", async := true }
#guard parseCli ["backup", "--status", "Disk('d', 'p/1')"] ==
  some { statusName := some "Disk('d', 'p/1')" }
#guard parseCli ["backup", "--async", "--async"] == none
#guard parseCli ["backup", "--bogus"] == none
#guard parseCli ["ship"] == none

private def sampleRow : StatusRow := {
  id := "b-123"
  name := "Disk('nas_backups', 'lung/telemetry/2026-11-24T000000Z')"
  status := .backupCreated
  error := ""
  startTime := "2026-11-24 00:00:00"
  endTime := "2026-11-24 00:00:12"
  totalSize := 1048576
  compressedSize := 524288
}

theorem renderRow_eq (r : StatusRow) :
    renderRow r = (Json.mkObj [
      ("id", .str r.id),
      ("name", .str r.name),
      ("status", .str r.status.toWire),
      ("error", .str r.error),
      ("start_time", .str r.startTime),
      ("end_time", .str r.endTime),
      ("total_size", Json.num r.totalSize),
      ("compressed_size", Json.num r.compressedSize)
    ]).compress := rfl

#guard readLatestStatus (renderRow sampleRow) == .ok (some sampleRow)

end LungSpec.TelemetryBackup
