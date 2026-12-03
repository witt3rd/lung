import LeanJson.Compat
import LungSpec.TelemetryShip
import LungSpec.QueueConn
import LungSpec.ServeRun
/-! # LungSpec.TelemetryMigrate: the pure plan of the telemetry store's migrations and the decisions of `lung-telemetry migrate` (decision 0070)

The telemetry store's schema (`docs/telemetry/migrations/0001-events.sql`, migration 0001, idempotent) changes over time as an ORDERED LIST of migrations, each a number and the hash of its content. The store records which are applied (number, hash). `plan files applied` is the whole decision of the migrate command, as a pure function of those two lists: it returns the migrations still to apply, in order, or REFUSES with a typed reason that names the number.

Specified here, nothing else: no I/O, no JSON, no hashing (a hash is carried text, compared for equality), wired by `Lung.TelemetryMigrate`, the boundary that reads the files and talks to the store (the command's own decisions are the last section). There is NO number of ours: the first migration's number is whatever the files say, and the only arithmetic is "the next number is the successor".

## The rule

1. The FILES must be a chain: each number is the successor of the one before (`checkChain`). The same number twice is `duplicate`; any other step is a `gap`.
2. The APPLIED list must be a PREFIX of the files, hash for hash (`matchApplied`): at the first place they differ, an applied migration whose number the files have in that place but whose hash differs is `mismatch`; an applied number the files no longer have is `missingFile`; an applied number the files have, but not there (a migration skipped before it), is `outOfOrder`.
3. What is left of the files after the prefix is the plan.

## What is proved

`plan_ok_iff`: `plan files applied = ok r` exactly when the files are a chain and `files = applied ++ r` (the plan IS the unapplied suffix). `plan_suffix`: the plan never reorders (it is a suffix of the files). `plan_idempotent`: after applying a plan, planning again gives the empty plan. `plan_ok_mono`: planning is stable one migration at a time. Each refusal has a witness (`example`s below) and a theorem says when it is given (`plan_mismatch`, `plan_missingFile`, `plan_duplicate`, `plan_gap`); `good_*` examples are accepted (non-vacuity of every conditional theorem).
-/

namespace LungSpec.TelemetryMigrate
open LeanJson.Compat

/-- A migration: its number and the hash of its content (carried text, compared for equality). The store records an applied one in the same shape. -/
structure Migration where
  number : Nat
  hash : String
  deriving DecidableEq, Repr

/-- Why a plan is refused; each names the number it is about. -/
inductive Refusal where
  /-- The files jump from `after` to `number` (not its successor). -/
  | gap (after number : Nat)
  /-- Two consecutive files carry the same number. -/
  | duplicate (number : Nat)
  /-- An applied migration whose recorded hash differs from the file's. -/
  | mismatch (number : Nat) (recorded file : String)
  /-- An applied number the files no longer have. -/
  | missingFile (number : Nat)
  /-- An applied number the files have, but not in its place: an earlier file was never applied. -/
  | outOfOrder (number : Nat)
  deriving DecidableEq, Repr

/-- The files form a chain: every number is the successor of the one before. `prev` is the number before. -/
def checkChain : Option Nat → List Migration → Except Refusal Unit
  | _, [] => .ok ()
  | none, m :: ms => checkChain (some m.number) ms
  | some p, m :: ms =>
    if m.number = p then .error (.duplicate m.number)
    else if m.number = p + 1 then checkChain (some m.number) ms
    else .error (.gap p m.number)

/-- The applied list must be a prefix of the files; what is left of the files is the answer. -/
def matchApplied : List Migration → List Migration → Except Refusal (List Migration)
  | fs, [] => .ok fs
  | [], a :: _ => .error (.missingFile a.number)
  | f :: fs, a :: as =>
    if f.number = a.number then
      if f.hash = a.hash then matchApplied fs as
      else .error (.mismatch a.number a.hash f.hash)
    else if fs.any (fun g => g.number == a.number) then .error (.outOfOrder a.number)
    else .error (.missingFile a.number)

/-- THE PLAN: the migrations to apply, in order, or the typed refusal. -/
def plan (files applied : List Migration) : Except Refusal (List Migration) :=
  match checkChain none files with
  | .error e => .error e
  | .ok _ => matchApplied files applied

theorem matchApplied_ok_iff (applied : List Migration) :
    ∀ (files r : List Migration), matchApplied files applied = .ok r ↔ files = applied ++ r := by
  induction applied with
  | nil => intro files r; simp [matchApplied]
  | cons a as ih =>
    intro files r
    cases files with
    | nil => simp [matchApplied]
    | cons f fs =>
      obtain ⟨n, h⟩ := f
      obtain ⟨m, k⟩ := a
      simp only [matchApplied]
      by_cases hn : n = m
      · by_cases hh : h = k
        · subst hn; subst hh; simp [ih]
        · subst hn; simp [hh]
      · simp only [hn, ite_false]
        split <;> simp [hn]

/-- The plan IS the unapplied suffix: it succeeds with `r` exactly when the files are a chain and are the applied list followed by `r`. -/
theorem plan_ok_iff (files applied r : List Migration) :
    plan files applied = .ok r ↔ checkChain none files = .ok () ∧ files = applied ++ r := by
  unfold plan
  cases h : checkChain none files with
  | error e => simp
  | ok u => cases u; simp [matchApplied_ok_iff]

/-- Never reorders: a plan is a suffix of the files, in the files' order. -/
theorem plan_suffix {files applied r : List Migration} (h : plan files applied = .ok r) :
    r <:+ files := by
  obtain ⟨_, e⟩ := (plan_ok_iff _ _ _).1 h
  exact ⟨applied, e.symm⟩

/-- Idempotence: once a plan is applied (the store records its migrations after the applied ones), planning again gives the empty plan. -/
theorem plan_idempotent {files applied r : List Migration} (h : plan files applied = .ok r) :
    plan files (applied ++ r) = .ok [] := by
  obtain ⟨c, e⟩ := (plan_ok_iff _ _ _).1 h
  exact (plan_ok_iff _ _ _).2 ⟨c, by simp [e]⟩

/-- One migration at a time: if `m :: r'` is the plan, applying `m` leaves `r'`. -/
theorem plan_ok_mono {files applied r' : List Migration} {m : Migration}
    (h : plan files applied = .ok (m :: r')) : plan files (applied ++ [m]) = .ok r' := by
  obtain ⟨c, e⟩ := (plan_ok_iff _ _ _).1 h
  exact (plan_ok_iff _ _ _).2 ⟨c, by simp [e]⟩

/-- The plan is empty exactly when the store has applied every file. -/
theorem plan_empty_iff {files applied : List Migration} :
    plan files applied = .ok [] ↔ checkChain none files = .ok () ∧ files = applied := by
  simp [plan_ok_iff]

/-- A recorded hash that differs from the file's is refused, naming the number. -/
theorem plan_mismatch (fs as : List Migration) (n : Nat) (h k : String) (hk : h ≠ k)
    (hc : checkChain none (⟨n, h⟩ :: fs) = .ok ()) :
    plan (⟨n, h⟩ :: fs) (⟨n, k⟩ :: as) = .error (.mismatch n k h) := by
  simp [plan, hc, matchApplied, hk]

/-- An applied number with no file left is refused, naming the number. -/
theorem plan_missingFile (as : List Migration) (a : Migration) :
    plan [] (a :: as) = .error (.missingFile a.number) := by
  simp [plan, checkChain, matchApplied]

/-- The same number twice in a row is refused as a duplicate. -/
theorem plan_duplicate (fs applied : List Migration) (n : Nat) (hs : String) (h2 : String) :
    plan (⟨n, hs⟩ :: ⟨n, h2⟩ :: fs) applied = .error (.duplicate n) := by
  simp [plan, checkChain]

/-- A jump (neither the same number nor its successor) is refused as a gap. -/
theorem plan_gap (fs applied : List Migration) (n m : Nat) (a b : String)
    (h1 : m ≠ n) (h2 : m ≠ n + 1) :
    plan (⟨n, a⟩ :: ⟨m, b⟩ :: fs) applied = .error (.gap n m) := by
  simp [plan, checkChain, h1, h2]

/-! ## Witnesses: every refusal, and the good cases (non-vacuity) -/

private def m1 : Migration := ⟨1, "h1"⟩
private def m2 : Migration := ⟨2, "h2"⟩
private def m3 : Migration := ⟨3, "h3"⟩

/-- Nothing applied: the whole list, in order. -/
example : plan [m1, m2, m3] [] = .ok [m1, m2, m3] := rfl
/-- Some applied: exactly the missing suffix. -/
example : plan [m1, m2, m3] [m1] = .ok [m2, m3] := rfl
/-- All applied: the empty plan. -/
example : plan [m1, m2, m3] [m1, m2, m3] = .ok [] := rfl
/-- No files, none applied: empty. -/
example : plan [] [] = .ok [] := rfl
/-- Idempotence on a concrete case. -/
example : plan [m1, m2, m3] ([m1] ++ [m2, m3]) = .ok [] := rfl
/-- The numbers need not start anywhere in particular. -/
example : plan [⟨7, "a"⟩, ⟨8, "b"⟩] [⟨7, "a"⟩] = .ok [⟨8, "b"⟩] := rfl
/-- gap -/
example : plan [m1, m3] [] = .error (.gap 1 3) := rfl
/-- duplicate -/
example : plan [m1, m1] [] = .error (.duplicate 1) := rfl
/-- mismatch: migration 2 was edited after it was applied. -/
example : plan [m1, m2] [m1, ⟨2, "other"⟩] = .error (.mismatch 2 "other" "h2") := rfl
/-- missingFile: migration 2 was applied and its file is gone. -/
example : plan [m1] [m1, m2] = .error (.missingFile 2) := rfl
/-- missingFile in the middle of the files. -/
example : plan [m2, m3] [m1] = .error (.missingFile 1) := rfl
/-- outOfOrder: migration 2 is applied but migration 1 never was. -/
example : plan [m1, m2] [m2] = .error (.outOfOrder 2) := rfl
/-- The files are judged before the store: a gap is named even when the store matches. -/
example : plan [m1, m3] [m1] = .error (.gap 1 3) := rfl
/-- The hypotheses of `plan_mismatch` can hold. -/
example : checkChain none [m1, m2] = .ok () ∧ ("h1" ≠ "other") := ⟨rfl, by decide⟩

/-! ## The command `lung-telemetry migrate [PROFILE.json] [--dry-run] [--adopt N]` (the boundary's decisions, all pure)

The binary reads the profile, the migration files, the credential variable and the store, and carries bytes; everything it decides is below: the arguments, the profile's `telemetry.migrate` object, the refusal to use the shipper's credential, the file order, the statements of a file, the actions (apply or adopt) and every line it prints.

* `--adopt N` records the plan's migrations numbered at most `N` as applied WITHOUT running them (a store that was migrated by hand); `N` must be a number the plan holds (`adoptUnknown`).
* A migration is its file's statements, each one request, then one record in `schema_migrations`, written only after the server accepted every statement. The first refusal stops the run and names the number.
* The admin credential is never the ingest one: the variable named by `telemetry.migrate.password_env` may be neither the shipper's (`telemetry.sink.password_env`) nor a key of the agent's `agent_env`, and the user may not be the shipper's. -/

/-- What the command refuses or fails with; each prints one line and has one exit code. -/
inductive Failure where
  | usage
  | noProfile
  | profile (r : TelemetryShip.Refusal)
  | unsetEnv (varName : String)
  | sameCredential
  | agentScope
  | badName (file : String)
  | plan (r : Refusal)
  | badStore
  | adoptUnknown (n : Nat)
  | server (what : String)
  | rejected (n : Nat) (what : String)
  deriving DecidableEq, Repr

def Failure.message : Failure → String
  | .usage => "usage: lung-telemetry migrate [PROFILE.json] [--dry-run] [--adopt N]"
  | .noProfile => "lung-telemetry: host profile is missing or not valid JSON"
  | .profile r => r.message
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` (named by `telemetry.migrate.password_env`) is unset or empty"
  | .sameCredential => "lung-telemetry: telemetry.migrate names the shipper's credential (variable or user): the admin credential is never the ingest one"
  | .agentScope => "lung-telemetry: telemetry.migrate.password_env is a key of agent_env: the admin credential is never in the agent's environment"
  | .badName f => s!"lung-telemetry: migration file `{f}` does not start with a number"
  | .plan (.gap a n) => s!"lung-telemetry: refused: migration numbers jump from {a} to {n}"
  | .plan (.duplicate n) => s!"lung-telemetry: refused: migration number {n} appears twice"
  | .plan (.mismatch n _ _) => s!"lung-telemetry: refused: applied migration {n} was edited (its content hash differs from the one recorded)"
  | .plan (.missingFile n) => s!"lung-telemetry: refused: migration {n} is applied but has no file"
  | .plan (.outOfOrder n) => s!"lung-telemetry: refused: migration {n} is applied but an earlier one never was"
  | .badStore => "lung-telemetry: schema_migrations holds a row that is not {number, hash}"
  | .adoptUnknown n => s!"lung-telemetry: --adopt {n}: no unapplied migration has that number"
  | .server w => s!"lung-telemetry: the store refused: {w}"
  | .rejected n w => s!"lung-telemetry: migration {n} stopped (nothing recorded for it): {w}"

/-- 3 when the store failed, 2 for every refusal made before or between its requests. -/
def Failure.code : Failure → UInt32
  | .server _ | .rejected _ _ => 3
  | _ => 2

/-- The arguments. -/
structure Cli where
  profile : Option String := none
  dryRun : Bool := false
  adopt : Option Nat := none
  deriving DecidableEq, BEq, Repr

def parseFlags (c : Cli) : List String → Option Cli
  | [] => some c
  | "--dry-run" :: r => parseFlags { c with dryRun := true } r
  | "--adopt" :: n :: r =>
    match n.toNat?, c.adopt with
    | some k, none => parseFlags { c with adopt := some k } r
    | _, _ => none
  | p :: r => if p.startsWith "-" || c.profile.isSome then none else parseFlags { c with profile := some p } r

def parseCli : List String → Option Cli
  | "migrate" :: r => parseFlags {} r
  | _ => none

#guard parseCli ["migrate", "--dry-run", "--adopt", "1"] == some { dryRun := true, adopt := some 1 }
#guard parseCli ["migrate", "p.json"] == some { profile := some "p.json" }
#guard parseCli ["migrate", "--adopt"] == none
#guard parseCli ["ship"] == none

/-- `telemetry.migrate` in the host profile: all data, no default of ours. -/
structure Cfg where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : Nat
  ttlDays : Nat
  dir : String
  deriving DecidableEq, Repr

private def u32Max : Nat := 4294967295

private def field (j : Json) (k : String) : Except Failure Json :=
  match j.getObjVal? k with
  | .ok .null | .error _ => .error (.profile (.missing s!"telemetry.migrate.{k}"))
  | .ok v => .ok v

private def strField (j : Json) (k : String) : Except Failure String := do
  match ← field j k with
  | .str s => if s.isEmpty then throw (.profile (.badValue s!"telemetry.migrate.{k}")) else pure s
  | _ => throw (.profile (.badValue s!"telemetry.migrate.{k}"))

private def u32Field (j : Json) (k : String) : Except Failure Nat := do
  match (← field j k).getNat? with
  | .ok n => if 0 < n ∧ n ≤ u32Max then pure n else throw (.profile (.badValue s!"telemetry.migrate.{k}"))
  | .error _ => throw (.profile (.badValue s!"telemetry.migrate.{k}"))

/-- Read and judge `telemetry.migrate`: a missing key is a refusal naming it, and the admin credential is never the shipper's (variable name or user) nor named in the agent's `agent_env`. -/
def Cfg.ofProfile (prof : Json) : Except Failure Cfg := do
  let m ← field (prof.getObjValD "telemetry") "migrate"
  let endpoint ← strField m "endpoint"
  let database ← strField m "database"
  unless TelemetryShip.isSafeIdent database do throw (.profile (.badValue "telemetry.migrate.database"))
  let user ← strField m "user"
  let passwordEnv ← strField m "password_env"
  unless TelemetryShip.isEnvVarName passwordEnv do throw (.profile (.badValue "telemetry.migrate.password_env"))
  let timeoutMs ← u32Field m "timeout_ms"
  let ttlDays ← u32Field m "ttl_days"
  let dir ← strField m "migrations_dir"
  let snk := (prof.getObjValD "telemetry").getObjValD "sink"
  if (snk.getObjValD "password_env").getStr?.toOption == some passwordEnv
      || (snk.getObjValD "user").getStr?.toOption == some user then throw .sameCredential
  match (prof.getObjValD "agent_env").getObjVal? passwordEnv with
  | .ok _ => throw .agentScope
  | .error _ => pure { endpoint, database, user, passwordEnv, timeoutMs, ttlDays, dir }

/-- The files of the directory, `(name, content)`: each `.sql` file is a migration whose number is its name's leading digits (a `.sql` file without them is refused), sorted by number (a repeated number is then the plan's `duplicate`). `hash` is the boundary's digest of the content. -/
def loadFiles (hash : String → String) (entries : List (String × String)) :
    Except Failure (List (Migration × String)) := do
  let mut out : List (Migration × String) := []
  for (name, content) in entries do
    if name.endsWith ".sql" then
      match (name.takeWhile Char.isDigit).toNat? with
      | some n => out := out ++ [(⟨n, hash content⟩, content)]
      | none => throw (.badName name)
  pure (out.mergeSort (fun a b => decide (a.1.number ≤ b.1.number)))

/-- A file's statements: comment lines dropped, split where a line ends in `;`. -/
def statements (sql : String) : List String :=
  let kept := ((sql.splitOn "\n").filter (fun l => !(l.trimAsciiStart.startsWith "--"))).map (· ++ "\n")
  ((String.join kept).splitOn ";\n").filterMap fun s =>
    let t := s.trimAscii.toString
    let t := if t.endsWith ";" then (t.dropEnd 1).toString else t
    if t.isEmpty then none else some t

#guard statements "-- c\nCREATE A;\nINSERT B\n  (1);\n" == ["CREATE A", "INSERT B\n  (1)"]

/-- One step of the plan: record only (`adopt`) or run `sql`'s statements, then record. -/
structure Action where
  mig : Migration
  statements : List String
  adopt : Bool

def Action.line (a : Action) : String :=
  s!"{if a.adopt then "adopt" else "apply"} {a.mig.number} {a.mig.hash}"

/-- The actions: the specified plan, its first migrations (numbered at most `adopt`) recorded without running. -/
def actions (files : List (Migration × String)) (applied : List Migration) (adopt : Option Nat) :
    Except Failure (List Action) :=
  match plan (files.map (·.1)) applied with
  | .error r => .error (.plan r)
  | .ok p =>
    match adopt with
    | some n =>
      if p.any (·.number == n) then
        .ok (p.map fun m => { mig := m, statements := [], adopt := decide (m.number ≤ n) })
      else .error (.adoptUnknown n)
    | none => .ok (p.map fun m =>
        { mig := m, statements := statements ((files.find? (·.1.number == m.number)).map (·.2) |>.getD ""), adopt := false })

/-- What `--dry-run` (and a no-op) prints. -/
def report (as : List Action) : List String :=
  if as.isEmpty then ["up to date"] else as.map Action.line

/-- The store's `schema_migrations`, from a `JSONEachRow` answer. -/
def appliedOfRows (out : String) : Except Failure (List Migration) :=
  ((out.splitOn "\n").filter (· ≠ "")).mapM fun l =>
    match Json.parse l with
    | .ok j => match j.getObjValAs? Nat "number", j.getObjValAs? String "hash" with
      | .ok number, .ok hash => .ok ⟨number, hash⟩
      | _, _ => .error .badStore
    | .error _ => .error .badStore

/-- `SELECT count() ...` answered `1`: the table exists. -/
def tableExists (out : String) : Bool := out.trimAscii.toString == "1"

def ensureSql : List String :=
  ["CREATE DATABASE IF NOT EXISTS {database:Identifier}",
   "CREATE TABLE IF NOT EXISTS {database:Identifier}.schema_migrations (number UInt32, hash String, applied_at DateTime64(3, 'UTC') DEFAULT now64(3)) ENGINE = MergeTree ORDER BY number"]
def existsSql : String := "SELECT count() FROM system.tables WHERE database = {database:String} AND name = 'schema_migrations'"
def readSql : String := "SELECT number, hash FROM {database:Identifier}.schema_migrations ORDER BY number FORMAT JSONEachRow"
def recordSql : String := "INSERT INTO {database:Identifier}.schema_migrations (number, hash) SELECT {number:UInt32}, {hash:String}"

/-- The request URL: the operator's parameters (`param_database`, `param_ttl_days`) and the statement's own. -/
def requestUrl (c : Cfg) (extra : List (String × String)) : String :=
  let ps := [("param_database", c.database), ("param_ttl_days", toString c.ttlDays)] ++ extra
  s!"{TelemetryShip.trimSlash c.endpoint}/?" ++ "&".intercalate (ps.map fun (k, v) => k ++ "=" ++ TelemetryShip.pctEncode v)

def recordParams (m : Migration) : List (String × String) :=
  [("param_number", toString m.number), ("param_hash", m.hash)]

/-- Resolve the host profile path from CLI override, `$LUNG_HOST_PROFILE`, `$LUNG_HOME`, and `$HOME`. -/
def profilePath (cli : Cli) (envProf lungHome home : Option String) : String :=
  cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf lungHome home))

/-- Parse an optional host profile file text as JSON. -/
def parseProfile (text? : Option String) : Option Json :=
  text?.bind (fun t => (Json.parse t).toOption)

/-- ClickHouse HTTP authentication headers (`X-ClickHouse-User`, `X-ClickHouse-Key`). -/
def authHeaders (user password : String) : String :=
  TelemetryShip.authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" user password

/-- Execute `ensureSql` statements sequentially, failing with `.server` on any transport error. -/
def ensureStore {m : Type → Type} [Monad m]
    (send : List (String × String) → String → m (Except String String)) :
    List String → m (Except Failure Unit)
  | [] => pure (.ok ())
  | s :: rest => do
    match ← send [] s with
    | .ok _ => ensureStore send rest
    | .error e => pure (.error (.server e))

/-- Execute a migration's SQL statements sequentially, failing with `.rejected n` on any transport error. -/
def runStatements {m : Type → Type} [Monad m]
    (send : List (String × String) → String → m (Except String String))
    (n : Nat) : List String → m (Except Failure Unit)
  | [] => pure (.ok ())
  | s :: rest => do
    match ← send [] s with
    | .ok _ => runStatements send n rest
    | .error e => pure (.error (.rejected n e))

/-- Apply or adopt each planned action, recording it in `schema_migrations` and printing its line. -/
def applyActions {m : Type → Type} [Monad m]
    (send : List (String × String) → String → m (Except String String))
    (println : String → m Unit) : List Action → m (Except Failure Unit)
  | [] => pure (.ok ())
  | a :: rest => do
    if !a.adopt then
      match ← runStatements send a.mig.number a.statements with
      | .ok () => pure ()
      | .error f => return .error f
    match ← send (recordParams a.mig) recordSql with
    | .ok _ =>
      println a.line
      applyActions send println rest
    | .error e => pure (.error (.server e))

/-- Print a list of lines sequentially. -/
def printLines {m : Type → Type} [Monad m] (println : String → m Unit) : List String → m Unit
  | [] => pure ()
  | l :: rest => do
    println l
    printLines println rest

/-- Pure monadic orchestration of `lung-telemetry migrate` over effect ports. -/
def runM {m : Type → Type} [Monad m]
    (args : List String)
    (getEnv : String → m (Option String))
    (readFile : String → m (Option String))
    (readDir : String → m (Option (List (String × String))))
    (hash : String → String)
    (post : String → String → String → UInt32 → m (Except String String))
    (println : String → m Unit)
    (eprintln : String → m Unit) : m UInt32 := do
  let fail (f : Failure) : m UInt32 := do eprintln f.message; pure f.code
  let some cli := parseCli args | fail .usage
  let envProf ← getEnv "LUNG_HOST_PROFILE"
  let lungHome ← getEnv "LUNG_HOME"
  let home ← getEnv "HOME"
  let path := profilePath cli envProf lungHome home
  let some prof := parseProfile (← readFile path) | fail .noProfile
  let c ← match Cfg.ofProfile prof with
    | .ok c => pure c
    | .error f => return ← fail f
  let pw ← match (TelemetryShip.credOf c.passwordEnv (← getEnv c.passwordEnv)).mapError fun _ => .unsetEnv c.passwordEnv with
    | .ok s => pure s
    | .error f => return ← fail f
  let hdrs := authHeaders c.user pw
  let send (extra : List (String × String)) (sql : String) : m (Except String String) :=
    post (requestUrl c extra) hdrs sql c.timeoutMs.toUInt32
  let some entries ← readDir c.dir | fail (.profile (.badValue "telemetry.migrate.migrations_dir"))
  let files ← match loadFiles hash entries with
    | .ok fs => pure fs
    | .error f => return ← fail f
  let existsOut ← match ← send [] existsSql with
    | .ok s => pure s
    | .error e => return ← fail (.server e)
  let exists_ := tableExists existsOut
  if !(exists_ || cli.dryRun) then
    match ← ensureStore send ensureSql with
    | .ok () => pure ()
    | .error f => return ← fail f
  let applied ←
    if exists_ || !cli.dryRun then
      let readOut ← match ← send [] readSql with
        | .ok s => pure s
        | .error e => return ← fail (.server e)
      match appliedOfRows readOut with
      | .ok a => pure a
      | .error f => return ← fail f
    else
      pure []
  let as ← match actions files applied cli.adopt with
    | .ok a => pure a
    | .error f => return ← fail f
  if cli.dryRun then
    printLines println (report as)
    pure 0
  else
    match ← applyActions send println as with
    | .error f => fail f
    | .ok () => do
      if as.isEmpty then println "up to date"
      pure 0

/-! ### Theorems and non-vacuity witnesses for `runM` -/

theorem failure_code_server (w : String) : (Failure.server w).code = 3 := rfl
theorem failure_code_rejected (n : Nat) (w : String) : (Failure.rejected n w).code = 3 := rfl
theorem failure_code_range (f : Failure) : f.code = 2 ∨ f.code = 3 := by
  cases f <;> simp [Failure.code]

theorem ensureStore_nil {m : Type → Type} [Monad m]
    (send : List (String × String) → String → m (Except String String)) :
    ensureStore send [] = pure (.ok ()) := rfl

theorem runStatements_nil {m : Type → Type} [Monad m]
    (send : List (String × String) → String → m (Except String String)) (n : Nat) :
    runStatements send n [] = pure (.ok ()) := rfl

theorem runStatements_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (send : List (String × String) → String → m (Except String String))
    (n : Nat) (s : String) (rest : List String) (e : String)
    (h : send [] s = pure (.error e)) :
    runStatements send n (s :: rest) = pure (.error (.rejected n e)) := by
  simp [runStatements, h]

theorem applyActions_nil {m : Type → Type} [Monad m]
    (send : List (String × String) → String → m (Except String String))
    (println : String → m Unit) :
    applyActions send println [] = pure (.ok ()) := rfl

theorem applyActions_adopt_record_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (send : List (String × String) → String → m (Except String String))
    (println : String → m Unit) (a : Action) (rest : List Action) (e : String)
    (hAdopt : a.adopt = true)
    (hErr : send (recordParams a.mig) recordSql = pure (.error e)) :
    applyActions send println (a :: rest) = pure (.error (.server e)) := by
  simp [applyActions, hAdopt, hErr]

theorem printLines_nil {m : Type → Type} [Monad m] (println : String → m Unit) :
    printLines println [] = pure () := rfl

theorem runM_badArgs {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (h : parseCli args = none)
    (getEnv : String → m (Option String)) (readFile : String → m (Option String))
    (readDir : String → m (Option (List (String × String)))) (hash : String → String)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    runM args getEnv readFile readDir hash post println eprintln =
      (do eprintln Failure.usage.message; pure 2) := by
  simp [runM, h, Failure.code]

theorem runM_noProfile {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (hCli : parseCli args = some cli)
    (getEnv : String → m (Option String))
    (readDir : String → m (Option (List (String × String)))) (hash : String → String)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    runM args getEnv (fun _ => pure none) readDir hash post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln Failure.noProfile.message
        pure 2) := by
  simp [runM, hCli, parseProfile, Failure.code]

theorem runM_cfgErr {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (text : String) (prof : Json) (f : Failure)
    (hCli : parseCli args = some cli)
    (hParse : parseProfile (some text) = some prof)
    (hErr : Cfg.ofProfile prof = .error f)
    (getEnv : String → m (Option String))
    (readDir : String → m (Option (List (String × String)))) (hash : String → String)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    runM args getEnv (fun _ => pure (some text)) readDir hash post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln f.message
        pure f.code) := by
  simp [runM, hCli, hParse, hErr]

-- Non-vacuity witnesses for `runM`.
example :
    (Id.run (StateT.run
      (runM ["migrate", "--bad"] (fun _ => pure none) (fun _ => pure none) (fun _ => pure none)
        (fun s => s) (fun _ _ _ _ => pure (.ok ""))
        (fun s => modify (· ++ [s!"out:{s}"])) (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
      (2, [s!"err:{Failure.usage.message}"])) = true := by decide +kernel

example :
    (Id.run (StateT.run
      (runM ["migrate", "p.json"] (fun _ => pure none) (fun _ => pure none) (fun _ => pure none)
        (fun s => s) (fun _ _ _ _ => pure (.ok ""))
        (fun s => modify (· ++ [s!"out:{s}"])) (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
      (2, [s!"err:{Failure.noProfile.message}"])) = true := by decide +kernel

private def sampleProfJson : String :=
  "{\"id\":\"h1\",\"agent_env\":{},\"telemetry\":{\"sink\":{\"password_env\":\"SINK_PW\",\"user\":\"ingest\"},\"migrate\":{\"endpoint\":\"http://127.0.0.1:8123\",\"database\":\"tel_db\",\"user\":\"admin\",\"password_env\":\"MIG_PW\",\"timeout_ms\":5000,\"ttl_days\":30,\"migrations_dir\":\"/tmp/m\"}}}"

#guard
  (Id.run (StateT.run
    (runM ["migrate", "p.json", "--dry-run"]
      (fun k => pure (if k == "MIG_PW" then some "secret" else none))
      (fun _ => pure (some sampleProfJson))
      (fun _ => pure (some []))
      (fun s => s)
      (fun _ _ _ _ => pure (.ok "0"))
      (fun s => modify (· ++ [s!"out:{s}"]))
      (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (0, ["out:up to date"]))

#guard
  (Id.run (StateT.run
    (runM ["migrate", "p.json"]
      (fun k => pure (if k == "MIG_PW" then some "secret" else none))
      (fun _ => pure (some sampleProfJson))
      (fun _ => pure (some [("0001-init.sql", "CREATE TABLE t (x UInt8);")]))
      (fun _ => "h1")
      (fun _ _ sql _ => pure (if sql == "CREATE TABLE t (x UInt8)" then .error "boom"
        else if sql == existsSql then .ok "1" else .ok ""))
      (fun s => modify (· ++ [s!"out:{s}"]))
      (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (3, [s!"err:{(Failure.rejected 1 "boom").message}"]))

end LungSpec.TelemetryMigrate
