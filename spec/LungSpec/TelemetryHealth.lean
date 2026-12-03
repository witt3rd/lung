import LeanJson.Compat
import LungSpec.HealthReport
import LungSpec.HealthRun
import LungSpec.QueueConn
import LungSpec.ServeRun
import LungSpec.TelemetryShip
/-! # LungSpec.TelemetryHealth: querying `telemetry_run_rollups` and decoding into `HealthReport.Row` (decision 0070 V5; 0054 principles 1, 2)

UNWIRED: nothing in `impl/` imports this module yet (`Lung.TelemetryHealth` wires `lung-telemetry health` in a subsequent step).

The pure specification of reading fleet health from the telemetry store's `telemetry_run_rollups` table (`docs/telemetry/migrations/0001-events.sql`, `AggregatingMergeTree` keyed by `(tenant, run)`):
* **Profile (`Cfg.ofProfile`)**: reads `telemetry.health` (`endpoint`, `database`, `user`, `password_env`, `timeout_ms`) and `telemetry.tenant` from the host profile. Absent or `false` is OFF (`ok none`). No defaults of ours for any field (`docs/limits.md`: `timeout_ms` prevents a hung connection holding the query).
* **Query (`querySql`, `queryUrl`)**: one `SELECT ... FINAL` over `{database:Identifier}.telemetry_run_rollups` (`FORMAT JSONEachRow`, using only `SELECT` so the `lung_reader` privilege suffices). Time-window filtering and `AggregateFunction` finalization (`minIfMerge`, `maxIfMerge`) happen in SQL, returning epoch seconds (`toUnixTimestamp(...)`), terminal counts, token/call/cost sums, and `block_kind`/`landed_sha`/`infra_reason`.
* **Host extraction (`hostOfInstance`)**: `TelemetryLifecycle.instanceName` formats `instance` as `<host>-<role>-<pid>`; `hostOfInstance` recovers the leading `<host>` segment (or the whole string if unsegmented).
* **Row decoding (`rowOf`, `readAll`)**: decodes each `JSONEachRow` line into `HealthReport.Row`:
  - Terminal fate (`fateOf`): `landed_count > 0` → `.landed (nonEmpty? sha)`; `blocked_count > 0` → `.blocked (nonEmpty? block_kind |>.getD "blocked")`; `infra_fail_count > 0` → `.blocked (nonEmpty? infra_reason |>.getD "infraFailure")`; otherwise `.cancelled`.
  - Wall time (`wallOf`): `ended_s - claimed_s` when both are positive and `claimed_s ≤ ended_s`, else `none` (never negative, never a made-up 0).
  - Optional metrics: `rounds` is `none` when `max_round = 0`; `spentPico` is `none` when `spent_pico = 0` and `unpriced_calls > 0` (unpriced calls are not zero-cost); `calls`, `promptTokens`, `cachedTokens` are `some` when present (`model_calls > 0` / `prompt_tokens > 0`).
  - Conservation (`readAll_count`): `readAll` returns `(rows, badCount)` with `rows.length + badCount = (lines.filter (· != "")).length` (no non-empty line silently dropped).

Proved (each with a witness): `ofProfile_absent`, `ofProfile_false`, `ofProfile_health_false`, `hostOfInstance_append`, `wallOf_none_when_reversed`, `wallOf_none_when_zero`, `wallOf_diff`, `fateOf_landed_iff`, `fateOf_blocked`, `fateOf_infra`, `readAll_count`, `queryUrl_eq`.

incubating: none (specific to lung's telemetry). -/
namespace LungSpec.TelemetryHealth
open LeanJson.Compat LungSpec.HealthReport LungSpec.FleetProject

/-- Operator settings under `telemetry.health` (with `telemetry.tenant`) in the host profile: all data, no default of ours. -/
structure Cfg where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : Nat
  tenant : String
  deriving DecidableEq, BEq, Repr

/-- Typed refusals of the health store reader and query decoder. -/
inductive Refusal where
  | missing (key : String)
  | badValue (key : String)
  | unsetEnv (varName : String)
  | badRow (line : String)
  deriving DecidableEq, BEq, Repr

def Refusal.message : Refusal → String
  | .missing k => s!"lung-telemetry: missing required profile key `{k}` (there is no default)"
  | .badValue k => s!"lung-telemetry: invalid value for profile key `{k}`"
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` (named by `telemetry.health.password_env`) is unset or empty"
  | .badRow l => s!"lung-telemetry: unreadable rollup row: {l}"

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

/-- Read `telemetry.health` (and `telemetry.tenant`) from the host profile: absent or `false` is OFF (`ok none`). -/
def Cfg.ofProfile (prof : Json) : Except Refusal (Option Cfg) := do
  match prof.getObjVal? "telemetry" with
  | .error _ | .ok .null | .ok (.bool false) => .ok none
  | .ok (.obj _) =>
    let tel := prof.getObjValD "telemetry"
    match tel.getObjVal? "health" with
    | .error _ | .ok .null | .ok (.bool false) => .ok none
    | .ok h => do
      let endpoint ← reqStr h "telemetry.health.endpoint" "endpoint"
      let database ← reqStr h "telemetry.health.database" "database"
      if !TelemetryShip.isSafeIdent database then throw (.badValue "telemetry.health.database")
      let user ← reqStr h "telemetry.health.user" "user"
      let passwordEnv ← reqStr h "telemetry.health.password_env" "password_env"
      if !TelemetryShip.isEnvVarName passwordEnv then throw (.badValue "telemetry.health.password_env")
      let timeoutMs ← reqPosNat h "telemetry.health.timeout_ms" "timeout_ms"
      if timeoutMs > TelemetryShip.maxTimeoutMs then throw (.badValue "telemetry.health.timeout_ms")
      let tenant ← reqStr tel "telemetry.tenant" "tenant"
      pure (some { endpoint, database, user, passwordEnv, timeoutMs, tenant })
  | .ok _ => .error (.badValue "telemetry")

theorem ofProfile_absent : Cfg.ofProfile (Json.mkObj []) = .ok none := rfl
theorem ofProfile_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.bool false)]) = .ok none := rfl
theorem ofProfile_health_false : Cfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("health", Json.bool false)])]) = .ok none := rfl

def sampleProf : Json :=
  Json.mkObj [("telemetry", Json.mkObj [
    ("tenant", Json.str "t0"),
    ("health", Json.mkObj [
      ("endpoint", Json.str "http://127.0.0.1:8123"),
      ("database", Json.str "tel_db"),
      ("user", Json.str "tel_reader"),
      ("password_env", Json.str "TEL_READER_PASSWORD"),
      ("timeout_ms", Json.num 10000)
    ])
  ])]

#guard (Cfg.ofProfile sampleProf).toOption == some (some ⟨"http://127.0.0.1:8123", "tel_db", "tel_reader", "TEL_READER_PASSWORD", 10000, "t0"⟩)

/-! ## SQL query and request URL for `telemetry_run_rollups` -/

/-- The `SELECT ... FINAL` query against `{database:Identifier}.telemetry_run_rollups` for a half-open `[startS, endS)` window.
Uses only `SELECT` privileges (`lung_reader`), merges `AggregatingMergeTree` states via `FINAL` + `minIfMerge`/`maxIfMerge`, and emits `JSONEachRow`. -/
def querySql : String :=
  "SELECT " ++
  "run, item, `instance`, " ++
  "toUnixTimestamp(last_at) AS tick_s, " ++
  "toUnixTimestamp(minIfMerge(claimed_at)) AS claimed_s, " ++
  "toUnixTimestamp(maxIfMerge(ended_at)) AS ended_s, " ++
  "max_round, model_calls, tool_calls, unpriced_calls, " ++
  "toString(spent_pico) AS spent_pico, " ++
  "prompt_tokens, cached_tokens, " ++
  "landed_count, blocked_count, infra_fail_count, " ++
  "landed_sha, block_kind, infra_reason " ++
  "FROM {database:Identifier}.telemetry_run_rollups FINAL " ++
  "WHERE tenant = {tenant:String} " ++
  "AND toUnixTimestamp(last_at) >= {start_s:UInt64} " ++
  "AND toUnixTimestamp(last_at) < {end_s:UInt64} " ++
  "ORDER BY tick_s ASC, run ASC " ++
  "FORMAT JSONEachRow"

/-- Build the ClickHouse HTTP query URL with URL-encoded `database` and `param_*` bindings. -/
def queryUrl (c : Cfg) (startS endS : Nat) : String :=
  TelemetryShip.trimSlash c.endpoint ++
    "/?database=" ++ TelemetryShip.pctEncode c.database ++
    "&param_database=" ++ TelemetryShip.pctEncode c.database ++
    "&param_tenant=" ++ TelemetryShip.pctEncode c.tenant ++
    "&param_start_s=" ++ TelemetryShip.pctEncode (toString startS) ++
    "&param_end_s=" ++ TelemetryShip.pctEncode (toString endS)

theorem queryUrl_eq (c : Cfg) (s e : Nat) :
    queryUrl c s e =
      TelemetryShip.trimSlash c.endpoint ++
        "/?database=" ++ TelemetryShip.pctEncode c.database ++
        "&param_database=" ++ TelemetryShip.pctEncode c.database ++
        "&param_tenant=" ++ TelemetryShip.pctEncode c.tenant ++
        "&param_start_s=" ++ TelemetryShip.pctEncode (toString s) ++
        "&param_end_s=" ++ TelemetryShip.pctEncode (toString e) := rfl

#guard (queryUrl ⟨"http://127.0.0.1:8123/", "tel_db", "u", "PW", 1000, "t0"⟩ 100 200) ==
  "http://127.0.0.1:8123/?database=tel_db&param_database=tel_db&param_tenant=t0&param_start_s=100&param_end_s=200"

/-! ## Typed rollup row and decoding into `HealthReport.Row` -/

/-- One finalized row from `telemetry_run_rollups` (`JSONEachRow` columns). -/
structure RollupRow where
  run : String
  item : String
  «instance» : String
  tickS : Nat
  claimedS : Nat
  endedS : Nat
  maxRound : Nat
  modelCalls : Nat
  toolCalls : Nat
  unpricedCalls : Nat
  spentPico : Nat
  promptTokens : Nat
  cachedTokens : Nat
  landedCount : Nat
  blockedCount : Nat
  infraFailCount : Nat
  landedSha : String
  blockKind : String
  infraReason : String
  deriving DecidableEq, Repr

/-- Extract `<host>` from `TelemetryLifecycle.instanceName` (`<host>-<role>-<pid>`), or the whole string if unsegmented. -/
def hostOfInstance (inst : String) : String :=
  String.ofList (inst.toList.takeWhile (· != '-'))

theorem hostOfInstance_prefix (h rest : String) (hh : ∀ c ∈ h.toList, c ≠ '-') :
    hostOfInstance (h ++ "-" ++ rest) = h := by
  unfold hostOfInstance
  have htake : ∀ (xs ys : List Char), (∀ c ∈ xs, c ≠ '-') →
      (xs ++ '-' :: ys).takeWhile (· != '-') = xs := by
    intro xs
    induction xs with
    | nil => intro ys _; simp
    | cons x t ih =>
      intro ys hx
      have hx0 : x ≠ '-' := hx x (by simp)
      have hxt : ∀ c ∈ t, c ≠ '-' := fun c hc => hx c (by simp [hc])
      simp [hx0, ih ys hxt]
  have hchars : (h ++ "-" ++ rest).toList = h.toList ++ '-' :: rest.toList := by
    simp [String.toList_append]
  rw [hchars, htake h.toList rest.toList hh]
  simp

#guard hostOfInstance "h0-worker-7" == "h0"
#guard hostOfInstance "single" == "single"
#guard hostOfInstance "" == ""

/-- Non-empty string as `some s`, empty string as `none`. -/
def nonEmpty? (s : String) : Option String :=
  if s.isEmpty then none else some s

/-- Terminal fate from rollup counts and outcome strings (`landed` > `blocked` > `infraFailure` > `cancelled`). -/
def fateOf (r : RollupRow) : Fate :=
  if 0 < r.landedCount then .landed (nonEmpty? r.landedSha)
  else if 0 < r.blockedCount then .blocked ((nonEmpty? r.blockKind).getD "blocked")
  else if 0 < r.infraFailCount then .blocked ((nonEmpty? r.infraReason).getD "infraFailure")
  else .cancelled

theorem fateOf_landed_iff (r : RollupRow) :
    (∃ sha, fateOf r = .landed sha) ↔ 0 < r.landedCount := by
  unfold fateOf
  split
  · constructor
    · intro _; assumption
    · intro _; exact ⟨_, rfl⟩
  · split
    · simp_all
    · split <;> simp_all

theorem fateOf_blocked (r : RollupRow) (h0 : r.landedCount = 0) (h1 : 0 < r.blockedCount) :
    fateOf r = .blocked ((nonEmpty? r.blockKind).getD "blocked") := by
  simp [fateOf, h0, h1]

theorem fateOf_infra (r : RollupRow) (h0 : r.landedCount = 0) (h1 : r.blockedCount = 0) (h2 : 0 < r.infraFailCount) :
    fateOf r = .blocked ((nonEmpty? r.infraReason).getD "infraFailure") := by
  simp [fateOf, h0, h1, h2]

/-- Wall seconds from `claimed_s` and `ended_s`: `none` when either timestamp is absent (`0`) or `ended_s < claimed_s`. -/
def wallOf (claimedS endedS : Nat) : Option Nat :=
  if 0 < claimedS && 0 < endedS && claimedS ≤ endedS then some (endedS - claimedS) else none

theorem wallOf_none_when_zero (c : Nat) : wallOf c 0 = none ∧ wallOf 0 c = none := by
  simp [wallOf]

theorem wallOf_none_when_reversed (c e : Nat) (h : e < c) : wallOf c e = none := by
  have : ¬ (c ≤ e) := by omega
  simp [wallOf, this]

theorem wallOf_diff (c e : Nat) (hc : 0 < c) (he : 0 < e) (hce : c ≤ e) :
    wallOf c e = some (e - c) := by
  simp [wallOf, hc, he, hce]

example : wallOf 100 145 = some 45 := by decide
example : wallOf 150 100 = none := by decide
example : wallOf 0 100 = none := by decide

/-- Project a finalized `RollupRow` into a `HealthReport.Row`.
`project` is carried from `item` (or empty if unknown); `spentPico` is `none` when all calls were unpriced (`spentPico = 0 ∧ unpricedCalls > 0`);
`rounds`, `calls`, `promptTokens`, `cachedTokens` are `none` when zero/absent. -/
def toHealthRow (project : String) (r : RollupRow) : Row :=
  { tick := r.tickS
    host := hostOfInstance r.«instance»
    project := project
    fate := fateOf r
    spentPico := if r.spentPico == 0 && 0 < r.unpricedCalls then none else some r.spentPico
    wallS := wallOf r.claimedS r.endedS
    rounds := if 0 < r.maxRound then some r.maxRound else none
    calls := if 0 < r.modelCalls then some r.modelCalls else none
    promptTokens := if 0 < r.promptTokens then some r.promptTokens else none
    cachedTokens := if 0 < r.promptTokens then some r.cachedTokens else none }

private def natField (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .ok (.num n) => if n.exponent == 0 && 0 ≤ n.mantissa then .ok n.mantissa.natAbs else .error s!"{k}: expected non-negative integer"
  | .ok (.str s) => match s.toNat? with | some n => .ok n | none => .error s!"{k}: expected integer string"
  | .ok _ => .error s!"{k}: expected integer"
  | .error e => .error s!"{k}: {e}"

private def strField (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{k}: expected string"
  | .error e => .error s!"{k}: {e}"

/-- Decode one `JSONEachRow` object from `telemetry_run_rollups` into a `RollupRow`. -/
def decodeRollup (j : Json) : Except String RollupRow := do
  return {
    run := ← strField j "run"
    item := ← strField j "item"
    «instance» := ← strField j "instance"
    tickS := ← natField j "tick_s"
    claimedS := ← natField j "claimed_s"
    endedS := ← natField j "ended_s"
    maxRound := ← natField j "max_round"
    modelCalls := ← natField j "model_calls"
    toolCalls := ← natField j "tool_calls"
    unpricedCalls := ← natField j "unpriced_calls"
    spentPico := ← natField j "spent_pico"
    promptTokens := ← natField j "prompt_tokens"
    cachedTokens := ← natField j "cached_tokens"
    landedCount := ← natField j "landed_count"
    blockedCount := ← natField j "blocked_count"
    infraFailCount := ← natField j "infra_fail_count"
    landedSha := ← strField j "landed_sha"
    blockKind := ← strField j "block_kind"
    infraReason := ← strField j "infra_reason"
  }

/-- Decode one `JSONEachRow` object directly into a `HealthReport.Row`. -/
def rowOf (j : Json) : Except String Row := do
  let r ← decodeRollup j
  pure (toHealthRow "" r)

/-- Decode all `JSONEachRow` lines into `(rows, badCount)`. No non-empty line is silently dropped (`readAll_count`). -/
def readAll (lines : List String) : List Row × Nat :=
  let nonEmpty := lines.filter (· != "")
  let rows := nonEmpty.filterMap fun l => match Json.parse l with | .error _ => none | .ok j => (rowOf j).toOption
  (rows, nonEmpty.length - rows.length)

/-- **Conservation**: every non-empty line is either decoded into a `HealthReport.Row` or counted in `badCount`. -/
theorem readAll_count (lines : List String) :
    (readAll lines).1.length + (readAll lines).2 = (lines.filter (· != "")).length := by
  have := List.length_filterMap_le (fun l => match Json.parse l with | .error _ => none | .ok j => (rowOf j).toOption) (lines.filter (· != ""))
  simp only [readAll]
  omega

example : readAll [] = ([], 0) := rfl
#guard readAll ["", "not-json"] == ([], 1)

private def sampleRollupJson : Json :=
  Json.mkObj [
    ("run", Json.str "run-1"),
    ("item", Json.str "item-1"),
    ("instance", Json.str "h1-worker-42"),
    ("tick_s", Json.num 1700000145),
    ("claimed_s", Json.num 1700000100),
    ("ended_s", Json.num 1700000145),
    ("max_round", Json.num 1),
    ("model_calls", Json.num 3),
    ("tool_calls", Json.num 5),
    ("unpriced_calls", Json.num 0),
    ("spent_pico", Json.str "18000000000000000"),
    ("prompt_tokens", Json.num 1500),
    ("cached_tokens", Json.num 600),
    ("landed_count", Json.num 1),
    ("blocked_count", Json.num 0),
    ("infra_fail_count", Json.num 0),
    ("landed_sha", Json.str "cafebabe"),
    ("block_kind", Json.str ""),
    ("infra_reason", Json.str "")
  ]

-- Non-vacuity: a valid `telemetry_run_rollups` `JSONEachRow` object decodes into the expected `HealthReport.Row`.
#guard rowOf sampleRollupJson == .ok {
    tick := 1700000145
    host := "h1"
    project := ""
    fate := .landed (some "cafebabe")
    spentPico := some 18000000000000000
    wallS := some 45
    rounds := some 1
    calls := some 3
    promptTokens := some 1500
    cachedTokens := some 600 }

/-! ## CLI parsing, query window, and response line splitting (`lung-telemetry health`) -/

/-- Parsed `lung-telemetry health [PROFILE.json] [--human] [DAYS]` arguments. -/
structure Cli where
  profile : Option String := none
  days : Option Nat := none
  human : Bool := false
  deriving DecidableEq, BEq, Repr

/-- Parse flags after `health`: `--human`, an optional `DAYS` natural number, and an optional profile path (at most one of each, no unknown flags). -/
def parseFlags (c : Cli) : List String → Option Cli
  | [] => some c
  | "--human" :: r => if c.human then none else parseFlags { c with human := true } r
  | x :: r =>
    if x.startsWith "-" then none
    else match x.toNat? with
    | some d => if c.days.isSome then none else parseFlags { c with days := some d } r
    | none => if c.profile.isSome then none else parseFlags { c with profile := some x } r

/-- Parse `lung-telemetry health` CLI arguments. -/
def parseCli : List String → Option Cli
  | "health" :: r => parseFlags {} r
  | _ => none

/-- Usage line printed when `parseCli` rejects the arguments. -/
def usage : String := "usage: lung-telemetry health [PROFILE.json] [--human] [DAYS]"

/-- Half-open `[startS, endS)` query window sent to `telemetry_run_rollups`:
with `some d`, `HealthRun.windowOf (some d) now []`; with `none`, `[0, now + 1)`. -/
def timeWindow (days : Option Nat) (now : Nat) : Nat × Nat :=
  match days with
  | some d =>
    let w := HealthRun.windowOf (some d) now []
    (w.start, w.start + w.len)
  | none => (0, now + 1)

/-- Split an HTTP response body into lines for `readAll`. -/
def splitLines (body : String) : List String :=
  body.splitOn "\n"

/-- Render the `HealthReport.Report` as JSON (`HealthRun.render`) or human text (`HealthRun.human`). -/
def renderReport (human : Bool) (r : Report) (bad : Nat) : String :=
  if human then HealthRun.human r bad else HealthRun.render r bad

theorem parseCli_empty : parseCli [] = none := rfl

theorem parseCli_other (cmd : String) (r : List String) (h : cmd ≠ "health") :
    parseCli (cmd :: r) = none := by
  simp [parseCli, h]

theorem parseFlags_human_dup (c : Cli) (r : List String) (h : c.human = true) :
    parseFlags c ("--human" :: r) = none := by
  simp [parseFlags, h]

theorem splitLines_eq (body : String) : splitLines body = body.splitOn "\n" := rfl

theorem renderReport_eq (h : Bool) (r : Report) (bad : Nat) :
    renderReport h r bad = if h then HealthRun.human r bad else HealthRun.render r bad := rfl

theorem timeWindow_none (now : Nat) : timeWindow none now = (0, now + 1) := rfl

theorem timeWindow_some_end (d now : Nat) :
    (timeWindow (some d) now).2 = now + 1 := by
  simp only [timeWindow]
  exact HealthRun.windowOf_end (some d) now []

theorem timeWindow_some_le (d now : Nat) :
    (timeWindow (some d) now).1 ≤ (timeWindow (some d) now).2 := by
  simp only [timeWindow]
  exact Nat.le_add_right _ _

theorem timeWindow_some_len (d now : Nat) :
    (timeWindow (some d) now).2 - (timeWindow (some d) now).1 ≤ d * daySeconds := by
  simp only [timeWindow]
  have h := HealthRun.windowOf_days_len d now []
  omega

#guard parseCli ["health"] == some {}
#guard parseCli ["health", "p.json", "--human", "7"] == some { profile := some "p.json", days := some 7, human := true }
#guard parseCli ["health", "--human", "--human"] == none
#guard parseCli ["health", "--bogus"] == none
#guard parseCli ["ship"] == none
example : timeWindow none 100 = (0, 101) := rfl
example : timeWindow (some 1) 100000 = (100001 - 86400, 100001) := by decide
#guard splitLines "a\nb\n" == ["a", "b", ""]

/-! ## Top-level `lung-telemetry` command dispatch -/

/-- Subcommand selected by the first CLI argument of `lung-telemetry`. -/
inductive Command where
  | migrate
  | health
  | backup
  | trace
  | ship
  deriving DecidableEq, BEq, Repr

/-- Handlers for each `lung-telemetry` subcommand, so `impl/` dispatches without branching. -/
structure CommandHandlers (α : Type) where
  migrate : α
  health : α
  backup : α
  trace : α
  ship : α

/-- Dispatch a `Command` to its handler. -/
def Command.dispatch {α : Type} (h : CommandHandlers α) : Command → α
  | .migrate => h.migrate
  | .health => h.health
  | .backup => h.backup
  | .trace => h.trace
  | .ship => h.ship

/-- The handlers that rebuild the `Command` constructor. -/
def CommandHandlers.id : CommandHandlers Command :=
  ⟨.migrate, .health, .backup, .trace, .ship⟩

theorem Command.dispatch_id (c : Command) : c.dispatch CommandHandlers.id = c := by
  cases c <;> rfl

/-- Dispatch `lung-telemetry` CLI arguments to a `Command`: `migrate`, `health`, `backup`, `trace`, else `ship`. -/
def parseCommand : List String → Command
  | "migrate" :: _ => .migrate
  | "health" :: _ => .health
  | "backup" :: _ => .backup
  | "trace" :: _ => .trace
  | _ => .ship

/-- Parse `lung-telemetry` CLI arguments and dispatch directly to the matching handler. -/
def dispatchCommand {α : Type} (h : CommandHandlers α) (args : List String) : α :=
  (parseCommand args).dispatch h

theorem dispatchCommand_migrate {α : Type} (h : CommandHandlers α) (r : List String) :
    dispatchCommand h ("migrate" :: r) = h.migrate := rfl

theorem dispatchCommand_health {α : Type} (h : CommandHandlers α) (r : List String) :
    dispatchCommand h ("health" :: r) = h.health := rfl

theorem dispatchCommand_backup {α : Type} (h : CommandHandlers α) (r : List String) :
    dispatchCommand h ("backup" :: r) = h.backup := rfl

theorem dispatchCommand_trace {α : Type} (h : CommandHandlers α) (r : List String) :
    dispatchCommand h ("trace" :: r) = h.trace := rfl

theorem dispatchCommand_ship {α : Type} (h : CommandHandlers α) (args : List String)
    (hparse : parseCommand args = .ship) :
    dispatchCommand h args = h.ship := by
  simp [dispatchCommand, hparse, Command.dispatch]

theorem parseCommand_nil : parseCommand [] = .ship := rfl
theorem parseCommand_migrate (r : List String) : parseCommand ("migrate" :: r) = .migrate := rfl
theorem parseCommand_health (r : List String) : parseCommand ("health" :: r) = .health := rfl
theorem parseCommand_backup (r : List String) : parseCommand ("backup" :: r) = .backup := rfl
theorem parseCommand_trace (r : List String) : parseCommand ("trace" :: r) = .trace := rfl

theorem parseCommand_other (cmd : String) (r : List String)
    (hm : cmd ≠ "migrate") (hh : cmd ≠ "health") (hb : cmd ≠ "backup") (ht : cmd ≠ "trace") :
    parseCommand (cmd :: r) = .ship := by
  simp [parseCommand, hm, hh, hb, ht]

#guard parseCommand [] == .ship
#guard parseCommand ["migrate", "--dry-run"] == .migrate
#guard parseCommand ["health", "--human"] == .health
#guard parseCommand ["backup"] == .backup
#guard parseCommand ["trace", "run-1"] == .trace
#guard parseCommand ["ship"] == .ship
#guard parseCommand ["--unknown"] == .ship
example : parseCommand ["other"] = .ship := by decide

/-! ## Pure monadic orchestration (`mainM`) -/

/-- Resolve the host profile path from CLI override, `$LUNG_HOST_PROFILE`, `$LUNG_HOME`, and `$HOME`. -/
def profilePath (cli : Cli) (envProf lungHome home : Option String) : String :=
  cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf lungHome home))

/-- Parse an optional host profile file text as JSON. -/
def parseProfile (text? : Option String) : Option Json :=
  text?.bind (fun t => (Json.parse t).toOption)

/-- ClickHouse HTTP authentication headers (`X-ClickHouse-User`, `X-ClickHouse-Key`). -/
def authHeaders (user password : String) : String :=
  TelemetryShip.authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" user password

/-- Refusal message when the host profile is missing or invalid JSON. -/
def noProfileMessage : String :=
  "lung-telemetry: host profile is missing or not valid JSON"

/-- Pure monadic orchestration of `lung-telemetry health` over effect ports. -/
def mainM {m : Type → Type} [Monad m]
    (args : List String)
    (getEnv : String → m (Option String))
    (readFile : String → m (Option String))
    (nowS : m Nat)
    (post : String → String → String → UInt32 → m (Except String String))
    (println : String → m Unit)
    (eprintln : String → m Unit) : m UInt32 := do
  let some cli := parseCli args | do
    eprintln usage
    pure 2
  let envProf ← getEnv "LUNG_HOST_PROFILE"
  let lungHome ← getEnv "LUNG_HOME"
  let home ← getEnv "HOME"
  let path := profilePath cli envProf lungHome home
  let some prof := parseProfile (← readFile path) | do
    eprintln noProfileMessage
    pure 2
  let cfg ← match Cfg.ofProfile prof with
    | .error r => do eprintln r.message; return 2
    | .ok none => return 0
    | .ok (some c) => pure c
  let pw ← match TelemetryShip.credOf cfg.passwordEnv (← getEnv cfg.passwordEnv) with
    | .error _ => do eprintln (Refusal.unsetEnv cfg.passwordEnv).message; return 2
    | .ok s => pure s
  let now ← nowS
  let (startS, endS) := timeWindow cli.days now
  let url := queryUrl cfg startS endS
  let hdrs := authHeaders cfg.user pw
  match ← post url hdrs querySql cfg.timeoutMs.toUInt32 with
  | .error e => do
    eprintln s!"lung-telemetry: the store refused: {e}"
    pure 3
  | .ok body => do
    let (rows, bad) := readAll (splitLines body)
    let w := HealthRun.windowOf cli.days now rows
    let r := report w rows
    println (renderReport cli.human r bad)
    pure 0

/-! ### Theorems and non-vacuity witnesses for `mainM` -/

theorem mainM_badArgs {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (h : parseCli args = none)
    (getEnv : String → m (Option String)) (readFile : String → m (Option String))
    (nowS : m Nat) (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    mainM args getEnv readFile nowS post println eprintln =
      (do eprintln usage; pure 2) := by
  simp [mainM, h]

theorem mainM_noProfile {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (hCli : parseCli args = some cli)
    (getEnv : String → m (Option String)) (nowS : m Nat)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    mainM args getEnv (fun _ => pure none) nowS post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln noProfileMessage
        pure 2) := by
  simp [mainM, hCli, parseProfile]

theorem mainM_cfgErr {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (text : String) (prof : Json) (r : Refusal)
    (hCli : parseCli args = some cli)
    (hParse : parseProfile (some text) = some prof)
    (hErr : Cfg.ofProfile prof = .error r)
    (getEnv : String → m (Option String)) (nowS : m Nat)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    mainM args getEnv (fun _ => pure (some text)) nowS post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln r.message
        pure 2) := by
  simp [mainM, hCli, hParse, hErr]

theorem mainM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (text : String) (prof : Json)
    (hCli : parseCli args = some cli)
    (hParse : parseProfile (some text) = some prof)
    (hOff : Cfg.ofProfile prof = .ok none)
    (getEnv : String → m (Option String)) (nowS : m Nat)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    mainM args getEnv (fun _ => pure (some text)) nowS post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        pure 0) := by
  simp [mainM, hCli, hParse, hOff]

theorem mainM_unsetCred {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (text : String) (prof : Json) (cfg : Cfg) (v : Option String) (e : TelemetryShip.Refusal)
    (hCli : parseCli args = some cli)
    (hParse : parseProfile (some text) = some prof)
    (hCfg : Cfg.ofProfile prof = .ok (some cfg))
    (getEnv : String → m (Option String)) (nowS : m Nat)
    (hEnv : getEnv cfg.passwordEnv = pure v)
    (hCred : TelemetryShip.credOf cfg.passwordEnv v = .error e)
    (post : String → String → String → UInt32 → m (Except String String))
    (println eprintln : String → m Unit) :
    mainM args getEnv (fun _ => pure (some text)) nowS post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln (Refusal.unsetEnv cfg.passwordEnv).message
        pure 2) := by
  simp [mainM, hCli, hParse, hCfg, hEnv, hCred]

theorem mainM_storeErr {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (text : String) (prof : Json) (cfg : Cfg) (v : Option String) (pw err : String) (now : Nat)
    (hCli : parseCli args = some cli)
    (hParse : parseProfile (some text) = some prof)
    (hCfg : Cfg.ofProfile prof = .ok (some cfg))
    (getEnv : String → m (Option String))
    (hEnv : getEnv cfg.passwordEnv = pure v)
    (hCred : TelemetryShip.credOf cfg.passwordEnv v = .ok pw)
    (post : String → String → String → UInt32 → m (Except String String))
    (hPost : post (queryUrl cfg (timeWindow cli.days now).1 (timeWindow cli.days now).2)
      (authHeaders cfg.user pw) querySql cfg.timeoutMs.toUInt32 = pure (.error err))
    (println eprintln : String → m Unit) :
    mainM args getEnv (fun _ => pure (some text)) (pure now) post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln s!"lung-telemetry: the store refused: {err}"
        pure 3) := by
  simp [mainM, hCli, hParse, hCfg, hEnv, hCred, hPost]

theorem mainM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (cli : Cli) (text : String) (prof : Json) (cfg : Cfg) (v : Option String) (pw body : String) (now : Nat)
    (hCli : parseCli args = some cli)
    (hParse : parseProfile (some text) = some prof)
    (hCfg : Cfg.ofProfile prof = .ok (some cfg))
    (getEnv : String → m (Option String))
    (hEnv : getEnv cfg.passwordEnv = pure v)
    (hCred : TelemetryShip.credOf cfg.passwordEnv v = .ok pw)
    (post : String → String → String → UInt32 → m (Except String String))
    (hPost : post (queryUrl cfg (timeWindow cli.days now).1 (timeWindow cli.days now).2)
      (authHeaders cfg.user pw) querySql cfg.timeoutMs.toUInt32 = pure (.ok body))
    (println eprintln : String → m Unit) :
    mainM args getEnv (fun _ => pure (some text)) (pure now) post println eprintln =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        let (rows, bad) := readAll (splitLines body)
        println (renderReport cli.human (report (HealthRun.windowOf cli.days now rows) rows) bad)
        pure 0) := by
  simp [mainM, hCli, hParse, hCfg, hEnv, hCred, hPost]

-- Non-vacuity witnesses for `mainM`.
#guard
  (Id.run (StateT.run
    (mainM ["health", "--bogus"] (fun _ => pure none) (fun _ => pure none) (pure 100)
      (fun _ _ _ _ => pure (.ok ""))
      (fun s => modify (· ++ [s!"out:{s}"])) (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (2, [s!"err:{usage}"]))

#guard
  (Id.run (StateT.run
    (mainM ["health", "p.json"] (fun _ => pure none) (fun _ => pure none) (pure 100)
      (fun _ _ _ _ => pure (.ok ""))
      (fun s => modify (· ++ [s!"out:{s}"])) (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (2, [s!"err:{noProfileMessage}"]))

#guard
  (Id.run (StateT.run
    (mainM ["health", "p.json"]
      (fun _ => pure none)
      (fun _ => pure (some "{}"))
      (pure 100)
      (fun _ _ _ _ => pure (.ok ""))
      (fun s => modify (· ++ [s!"out:{s}"]))
      (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (0, []))

private def sampleHealthProfJson : String :=
  "{\"telemetry\":{\"tenant\":\"t0\",\"health\":{\"endpoint\":\"http://127.0.0.1:8123\",\"database\":\"tel_db\",\"user\":\"tel_reader\",\"password_env\":\"TEL_PW\",\"timeout_ms\":10000}}}"

#guard
  (Id.run (StateT.run
    (mainM ["health", "p.json"]
      (fun _ => pure none)
      (fun _ => pure (some sampleHealthProfJson))
      (pure 100)
      (fun _ _ _ _ => pure (.ok ""))
      (fun s => modify (· ++ [s!"out:{s}"]))
      (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (2, [s!"err:{(Refusal.unsetEnv "TEL_PW").message}"]))

#guard
  (Id.run (StateT.run
    (mainM ["health", "p.json"]
      (fun k => pure (if k == "TEL_PW" then some "secret" else none))
      (fun _ => pure (some sampleHealthProfJson))
      (pure 100)
      (fun _ _ _ _ => pure (.error "connection refused"))
      (fun s => modify (· ++ [s!"out:{s}"]))
      (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (3, ["err:lung-telemetry: the store refused: connection refused"]))

#guard
  (Id.run (StateT.run
    (mainM ["health", "p.json"]
      (fun k => pure (if k == "TEL_PW" then some "secret" else none))
      (fun _ => pure (some sampleHealthProfJson))
      (pure 100)
      (fun _ _ _ _ => pure (.ok ""))
      (fun s => modify (· ++ [s!"out:{s}"]))
      (fun s => modify (· ++ [s!"err:{s}"]))) []) ==
    (0, [s!"out:{renderReport false (report (HealthRun.windowOf none 100 []) []) 0}"]))

end LungSpec.TelemetryHealth
