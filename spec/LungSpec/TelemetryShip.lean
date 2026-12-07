import Std.Time
import LeanJson.Compat
import LungSpec.TelemetryEvent
import LungSpec.TelemetryLifecycle
import LungSpec.SinkLaws
import LungSpec.WireError
import LungSpec.Agent
import LungSpec.BlockDigest
import LungSpec.QueueConn
import LungSpec.ServeRun
import LungSpec.WorkSteps
/-! # LungSpec.TelemetryShip: the telemetry sink's profile, batch deduplication, per-file spool cursor, retry backoff and counted-loss shipping (decision 0070 V1, V2, V8, amendment B; 0054 principle 4)

The pure specification of the telemetry sink port's HTTP adapter and the spool shipper (`lung-telemetry ship`), naming no vendor, machine or address in the specification:
* **Profile (`SinkCfg.ofProfile`)**: reads `telemetry.sink` from the host profile (`endpoint`, `database`, `user`, `password_env`, `timeout_ms`, `batch_rows`, `poll_ms`). Absent or `false` is OFF (`ok none`): no default address, database, user, batch size, poll interval or deadline of ours. `password_env` is an environment-variable NAME (`isEnvVarName`: upper-case ASCII letters, digits, underscores, starting with a letter), never a credential value; `credOf` reads the variable from the environment and never places a secret value in any refusal (`credOf_no_secret`). Every numeric bound names its harm (`docs/limits.md`): `timeout_ms` prevents a hung connection holding the shipper, `batch_rows` bounds part/memory size per HTTP request, `poll_ms` spaces shipper ticks.
* **Insert deduplication token (`dedupeToken`, `batchToken`)**: derived deterministically from `(run, loSeq, hiSeq)` (`batchToken_congr`: replaying the same batch yields the exact same token, so a retried or replayed HTTP insert is idempotent).
* **Spool reader (`wholeLines`, `decodeSlice`)**: reads only `\n`-terminated lines (`wholeLines`), leaving any torn trailing fragment of a concurrent append for the next pass (never blocking the agent and never dropping a line mid-write). Each line in the slice `[offset, offset + batchRows)` is decoded by `TelemetryEvent.decode`: undecodable lines are counted (`bad`), never silently dropped (`decodeSlice_conserves`: `good.length + bad = slice.length`).
* **Per-file cursor & retry/loss state machine (`Cursor`, `ErrKind`, `settleBatch`, `settleLoss`, `pendingLossEvent`)**:
  - Transient errors (`ErrKind.transient`: network/transport, timeout, `429`, `5xx`, classified via `WireError.classify`) and `auth` errors (`401`/`403`) NEVER advance the cursor and NEVER drop an event (`settleBatch_transient_keeps`, `settleBatch_auth_keeps`): the next `poll_ms` pass retries the exact same slice with the same `(run, seq range)` token (at-least-once).
  - Permanent server rejection of the payload (`ErrKind.rejected`: HTTP `400`/`422` on the first answer) cannot be delivered as data: `settleBatch` advances past the poison slice and adds `good.length + bad` to `Cursor.lost` (`settleBatch_rejected_counts`), and `pendingLossEvent` builds ONE counted `TelemetryEvent.Kind.loss` event (`lossKind = "sink:rejected"` or `"spool:corrupt"`) at a dedicated monotone sequence number `Cursor.lossSeq` so every dropped event is counted (`settleBatch_conserves`).

incubating: none (specific to lung's telemetry). -/
namespace LungSpec.TelemetryShip
open LeanJson.Compat

abbrev TelEvent := TelemetryEvent.Event

/-- Upper bound on a transport silence deadline: fits the C substrate's 32-bit milliseconds word (`docs/limits.md`). -/
def maxTimeoutMs : Nat := 4294967295

/-- Starting sequence namespace for shipper-originated `loss` events so they never collide with a run's 1-based spool `seq`. -/
def initialLossSeq : Nat := 1000000000

/-- Upper-case environment variable identifier (`[A-Z][A-Z0-9_]*`), never a raw secret value. -/
def isEnvVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isUpper && cs.all fun x => x.isUpper || x.isDigit || x == '_'

/-- Safe SQL/URL identifier (`[A-Za-z_][A-Za-z0-9_]*`) for database names. -/
def isSafeIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun x => x.isAlpha || x.isDigit || x == '_'

/-- Operator settings under `telemetry.sink` in the host profile (all data, no defaults of ours). -/
structure SinkCfg where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : Nat
  batchRows : Nat
  pollMs : Nat
  deriving DecidableEq, BEq, Repr

/-- Typed refusals of the profile reader and CLI parser. -/
inductive Refusal where
  | missing (key : String)
  | badValue (key : String)
  | unsetEnv (varName : String)
  | usage
  deriving DecidableEq, BEq, Repr

def Refusal.message : Refusal → String
  | .missing k => s!"lung-telemetry: missing required profile key `{k}` (there is no default)"
  | .badValue k => s!"lung-telemetry: invalid value for profile key `{k}`"
  | .unsetEnv v => s!"lung-telemetry: credential environment variable `{v}` (named by `telemetry.sink.password_env`) is unset or empty"
  | .usage => "usage: lung-telemetry ship [PROFILE.json] [--once]"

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

/-- Read `telemetry.sink` from the host profile: absent or `false` is OFF (`ok none`); present checks every field fail-closed. -/
def SinkCfg.ofProfile (prof : Json) : Except Refusal (Option SinkCfg) :=
  match prof.getObjVal? "telemetry" with
  | .error _ | .ok .null | .ok (.bool false) => .ok none
  | .ok tel =>
    match tel with
    | .obj _ =>
      match tel.getObjVal? "sink" with
      | .error _ | .ok .null | .ok (.bool false) => .ok none
      | .ok snk => do
        let endpoint ← reqStr snk "telemetry.sink.endpoint" "endpoint"
        let database ← reqStr snk "telemetry.sink.database" "database"
        if !isSafeIdent database then throw (.badValue "telemetry.sink.database")
        let user ← reqStr snk "telemetry.sink.user" "user"
        let passwordEnv ← reqStr snk "telemetry.sink.password_env" "password_env"
        if !isEnvVarName passwordEnv then throw (.badValue "telemetry.sink.password_env")
        let timeoutMs ← reqPosNat snk "telemetry.sink.timeout_ms" "timeout_ms"
        if timeoutMs > maxTimeoutMs then throw (.badValue "telemetry.sink.timeout_ms")
        let batchRows ← reqPosNat snk "telemetry.sink.batch_rows" "batch_rows"
        let pollMs ← reqPosNat snk "telemetry.sink.poll_ms" "poll_ms"
        pure (some { endpoint, database, user, passwordEnv, timeoutMs, batchRows, pollMs })
    | _ => .error (.badValue "telemetry")

theorem ofProfile_absent : SinkCfg.ofProfile (Json.mkObj []) = .ok none := rfl
theorem ofProfile_tel_false : SinkCfg.ofProfile (Json.mkObj [("telemetry", Json.bool false)]) = .ok none := rfl
theorem ofProfile_sink_false : SinkCfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("sink", Json.bool false)])]) = .ok none := rfl

def sampleProf : Json :=
  Json.mkObj [("telemetry", Json.mkObj [
    ("spool_dir", Json.str "/var/spool/tel"),
    ("tenant", Json.str "t0"),
    ("sink", Json.mkObj [
      ("endpoint", Json.str "http://127.0.0.1:8123"),
      ("database", Json.str "tel_db"),
      ("user", Json.str "tel_inserter"),
      ("password_env", Json.str "TEL_SINK_PASSWORD"),
      ("timeout_ms", Json.num 10000),
      ("batch_rows", Json.num 500),
      ("poll_ms", Json.num 1000)
    ])
  ])]

#guard (SinkCfg.ofProfile sampleProf).toOption == some (some ⟨"http://127.0.0.1:8123", "tel_db", "tel_inserter", "TEL_SINK_PASSWORD", 10000, 500, 1000⟩)
#guard (match SinkCfg.ofProfile (Json.mkObj [("telemetry", Json.mkObj [("sink", Json.mkObj [("endpoint", Json.str "http://x"), ("database", Json.str "d"), ("user", Json.str "u"), ("password_env", Json.str "s3cr3t-value!"), ("timeout_ms", Json.num 1000), ("batch_rows", Json.num 10), ("poll_ms", Json.num 100)])])]) with | .error r => some r | .ok _ => none) == some (.badValue "telemetry.sink.password_env")

/-- Read the credential from the environment variable named by `passwordEnv`: never embeds the secret value in a refusal. -/
def credOf (varName : String) (val : Option String) : Except Refusal String :=
  match val with
  | some s => if s.isEmpty then .error (.unsetEnv varName) else .ok s
  | none => .error (.unsetEnv varName)

theorem credOf_no_secret (varName : String) (val : Option String) (r : Refusal) (h : credOf varName val = .error r) :
    r = .unsetEnv varName := by
  unfold credOf at h
  cases val with
  | none => injection h with h'; exact h'.symm
  | some s =>
    by_cases hs : s.isEmpty = true
    · simp [hs] at h; exact h.symm
    · simp [hs] at h

example : credOf "TEL_PW" none = .error (.unsetEnv "TEL_PW") := rfl
example : credOf "TEL_PW" (some "secret") = .ok "secret" := rfl

/-! ## CLI parsing (`lung-telemetry ship [PROFILE.json] [--once]`) -/

structure CliArgs where
  profile : Option String
  once : Bool
  deriving DecidableEq, BEq, Repr

def parseCli : List String → Except Refusal CliArgs
  | ["ship"] => .ok ⟨none, false⟩
  | ["ship", "--once"] => .ok ⟨none, true⟩
  | ["ship", p] => if p.startsWith "-" then .error .usage else .ok ⟨some p, false⟩
  | ["ship", p, "--once"] => if p.startsWith "-" then .error .usage else .ok ⟨some p, true⟩
  | ["ship", "--once", p] => if p.startsWith "-" then .error .usage else .ok ⟨some p, true⟩
  | _ => .error .usage

theorem parseCli_ship : parseCli ["ship"] = .ok ⟨none, false⟩ := rfl
theorem parseCli_once : parseCli ["ship", "--once"] = .ok ⟨none, true⟩ := rfl
theorem parseCli_bad : parseCli ["other"] = .error .usage := rfl
#guard (parseCli ["ship", "host.json", "--once"]).toOption == some ⟨some "host.json", true⟩

/-! ## Deduplication token from `(run, seq range)` and wire formatting -/

/-- Minimum and maximum `seq` of a non-empty batch. -/
def seqRange : List TelEvent → Option (String × Nat × Nat)
  | [] => none
  | e :: rest =>
    let lo := rest.foldl (fun m x => min m x.env.seq) e.env.seq
    let hi := rest.foldl (fun m x => max m x.env.seq) e.env.seq
    some (e.env.run, lo, hi)

/-- Deterministic insert deduplication token derived from `(run, seq range)`. -/
def dedupeToken (run : String) (lo hi : Nat) : String := s!"lung:{run}:{lo}:{hi}"

def batchToken (evs : List TelEvent) : Option String :=
  (seqRange evs).map fun (r, lo, hi) => dedupeToken r lo hi

theorem batchToken_nil : batchToken [] = none := rfl
theorem batchToken_congr {a b : List TelEvent} (h : a = b) : batchToken a = batchToken b := by subst h; rfl

example : batchToken [⟨TelemetryEvent.env0, .enqueued⟩, ⟨{ TelemetryEvent.env0 with seq := 4 }, .leaseBeat⟩] = some "lung:r0:1:4" := by decide +kernel

def trimSlash (s : String) : String :=
  match s.toList.reverse with
  | '/' :: rest => String.ofList rest.reverse
  | _ => s

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + (n - 10))

def pctEncode (s : String) : String :=
  String.join (s.toUTF8.toList.map fun b =>
    let n := b.toNat
    let ch := Char.ofNat n
    if ch.isAlpha || ch.isDigit || ch == '-' || ch == '_' || ch == '.' || ch == ':' then String.singleton ch
    else String.ofList ['%', hexDigit (n / 16), hexDigit (n % 16)])

/-- Header lines (`{userHdr}: {user}\n{keyHdr}: {password}`) carrying an insert-only user and credential to an HTTP sink adapter. -/
def authHeadersOf (userHdr keyHdr user password : String) : String :=
  s!"{userHdr}: {user}\n{keyHdr}: {password}"

/-- SQL `INSERT ... FORMAT JSONEachRow` statement for `database.telemetry_events`. -/
def insertQuery (database : String) : String :=
  s!"INSERT INTO {database}.telemetry_events FORMAT JSONEachRow"

/-- ClickHouse HTTP `JSONEachRow` insert URL with synchronous `insert_deduplication_token` and MV block deduplication. -/
def insertUrl (cfg : SinkCfg) (token : String) : String :=
  s!"{trimSlash cfg.endpoint}/?database={pctEncode cfg.database}&insert_deduplication_token={pctEncode token}&deduplicate_blocks_in_dependent_materialized_views=1&query={pctEncode (insertQuery cfg.database)}"

/-- Newline-delimited JSON payload: one `Event.line` per row. -/
def batchBody (evs : List TelEvent) : String :=
  String.join (evs.map fun e => e.line ++ "\n")

theorem batchBody_nil : batchBody [] = "" := rfl
theorem authHeadersOf_eq (uh kh u p : String) : authHeadersOf uh kh u p = uh ++ ": " ++ u ++ "\n" ++ kh ++ ": " ++ p := rfl
theorem insertQuery_eq (db : String) : insertQuery db = "INSERT INTO " ++ db ++ ".telemetry_events FORMAT JSONEachRow" := rfl
theorem insertUrl_eq (cfg : SinkCfg) (tok : String) :
    insertUrl cfg tok =
      trimSlash cfg.endpoint ++ "/?database=" ++ pctEncode cfg.database ++
        "&insert_deduplication_token=" ++ pctEncode tok ++
        "&deduplicate_blocks_in_dependent_materialized_views=1&query=" ++
        pctEncode (insertQuery cfg.database) := rfl

#guard insertUrl ⟨"http://127.0.0.1:8123/", "tel_db", "u", "PW", 1000, 10, 100⟩ "lung:r0:1:2" ==
  "http://127.0.0.1:8123/?database=tel_db&insert_deduplication_token=lung:r0:1:2&deduplicate_blocks_in_dependent_materialized_views=1&query=INSERT%20INTO%20tel_db.telemetry_events%20FORMAT%20JSONEachRow" 

/-! ## Retry classification and backoff (`WireError.classify` + `Agent.retryDelay`) -/

inductive ErrKind where
  | transient (waitMs : Nat)
  | auth
  | rejected (waitMs : Nat)
  deriving DecidableEq, BEq, Repr

/-- Classify a substrate HTTP error (`lung:<tag>:<retry_ms>:<msg>`) into retry behaviour and lease-style backoff (`Agent.retryDelay` over `Agent.jexp`). -/
def classifySinkError (attemptIdx : Nat) (rawErr : String) : ErrKind :=
  let (pf, _) := WireError.classify rawErr
  let wait := retryDelay attemptIdx pf
  match pf.cls with
  | .auth | .quota => .auth
  | .invalid | .config | .overflow | .refused => .rejected wait
  | _ => .transient wait

theorem classifySinkError_transient_bound (i : Nat) (raw : String) (w : Nat) (h : classifySinkError i raw = .transient w) :
    w ≤ 120000 := by
  unfold classifySinkError at h
  dsimp only at h
  cases hcls : (WireError.classify raw).1.cls <;> simp [hcls] at h <;> (subst h; exact retryDelay_le i _)

#guard classifySinkError 0 "lung:http503:-1:unavailable" == .transient 500
#guard classifySinkError 1 "lung:http503:-1:unavailable" == .transient 1000
#guard classifySinkError 0 "lung:http401:-1:denied" == .auth
#guard classifySinkError 0 "lung:http400:-1:bad json" == .rejected 500

/-! ## Spool file lines, cursor codec, and counted-loss accounting -/

/-- Run name from a spool filename `<run>.jsonl` (ignores `.` hidden files and non-`.jsonl` files). -/
def runOfFileName (name : String) : Option String :=
  let cs := name.toList
  match cs with
  | [] | '.' :: _ => none
  | _ =>
    if ".jsonl".toList.isSuffixOf cs then
      let r := cs.take (cs.length - 6)
      if r.isEmpty || r.contains '/' then none else some (String.ofList r)
    else none

theorem runOfFileName_ok : runOfFileName "item-1.jsonl" = some "item-1" := by decide +kernel
theorem runOfFileName_dot : runOfFileName ".tmp.jsonl" = none := by decide +kernel
theorem runOfFileName_ext : runOfFileName "item-1.cursor" = none := by decide +kernel

/-- Complete `\n`-terminated lines of a spool file, dropping any incomplete trailing fragment currently being written (never reads half a line, never blocks the agent). -/
def wholeLines (content : String) : List String :=
  let parts := content.splitOn "\n"
  (parts.dropLast).filter (· != "")

#guard wholeLines "" == []
#guard wholeLines "{\"a\":1}\n{\"b\":2}\n" == ["{\"a\":1}", "{\"b\":2}"]
#guard wholeLines "{\"a\":1}\n{\"b\":" == ["{\"a\":1}"]

/-- Decode one JSONL line to a typed event. -/
def decodeLine (l : String) : Option TelEvent :=
  match Json.parse l with
  | .ok j => (TelemetryEvent.decode j).toOption
  | .error _ => none

/-- Decode a slice of complete JSONL lines: returns `(validEvents, badLineCount)`. -/
def decodeSlice (lines : List String) : List TelEvent × Nat :=
  let good := lines.filterMap decodeLine
  (good, lines.length - good.length)

/-- **Conservation on decode**: every line in the slice is either a decoded event or counted in `bad`. -/
theorem decodeSlice_conserves (lines : List String) :
    (decodeSlice lines).1.length + (decodeSlice lines).2 = lines.length := by
  have := List.length_filterMap_le decodeLine lines
  simp only [decodeSlice]
  omega

#guard (decodeSlice [TelemetryEvent.Event.line ⟨TelemetryEvent.env0, .enqueued⟩, "not-json"]).2 == 1
#guard (decodeSlice [TelemetryEvent.Event.line ⟨TelemetryEvent.env0, .enqueued⟩, "not-json"]).1.length == 1

/-- Per-spool-file cursor (`<spool_dir>/.ship/<run>.cursor`). -/
structure Cursor where
  offset : Nat := 0
  lost : Nat := 0
  lossSeq : Nat := initialLossSeq
  lostKind : String := "sink:rejected"
  deriving DecidableEq, BEq, Repr

def Cursor.encode (c : Cursor) : String :=
  s!"{c.offset} {c.lost} {c.lossSeq} {c.lostKind}\n"

def Cursor.decode (s : String) : Cursor :=
  match BlockDigest.words s.toList with
  | [a, b, d] =>
    match BlockDigest.digitsOf a, BlockDigest.digitsOf b, BlockDigest.digitsOf d with
    | some o, some l, some q => ⟨o, l, if q == 0 then initialLossSeq else q, "sink:rejected"⟩
    | _, _, _ => {}
  | [a, b, d, k] =>
    match BlockDigest.digitsOf a, BlockDigest.digitsOf b, BlockDigest.digitsOf d with
    | some o, some l, some q => ⟨o, l, if q == 0 then initialLossSeq else q, String.ofList k⟩
    | _, _, _ => {}
  | _ => {}

example : Cursor.decode (Cursor.encode ⟨12, 3, 1000000001, "sink:rejected"⟩) = ⟨12, 3, 1000000001, "sink:rejected"⟩ := by decide +kernel
example : Cursor.decode "" = {} := by decide +kernel

/-- Outcome of trying to ship one batch. -/
inductive ShipResult where
  | delivered
  | transientFail
  | authFail
  | permanentReject
  deriving DecidableEq, BEq, Repr

/-- Build the shipper's counted `loss` event for `c.lost` dropped events when `c.lost > 0`. -/
def pendingLossEvent (tenant run inst image commit : String) (nowMs : Nat) (c : Cursor) : Option TelEvent :=
  if c.lost == 0 then none
  else some ⟨⟨TelemetryEvent.currentVersion, tenant, run, run, inst, image, commit, c.lossSeq, nowMs⟩, .loss c.lost c.lostKind⟩

theorem pendingLossEvent_none_iff (t r i im cm : String) (now : Nat) (c : Cursor) :
    pendingLossEvent t r i im cm now c = none ↔ c.lost = 0 := by
  unfold pendingLossEvent; split <;> simp_all

theorem pendingLossEvent_ok (t r i im cm : String) (now : Nat) (c : Cursor) (ht : t.isEmpty = false) (hq : c.lossSeq ≠ 0)
    (e : TelEvent) (he : pendingLossEvent t r i im cm now c = some e) : e.ok = true := by
  unfold pendingLossEvent at he
  split at he
  · simp at he
  · injection he with he'
    subst he'
    simp [TelemetryEvent.Event.ok, TelemetryEvent.currentVersion, ht, hq, TelemetryEvent.Kind.costOk]

example : pendingLossEvent "t0" "r0" "ship-1" "" "" 5000 ⟨10, 0, initialLossSeq, "sink:rejected"⟩ = none := rfl
example : (pendingLossEvent "t0" "r0" "ship-1" "" "" 5000 ⟨10, 4, initialLossSeq, "sink:rejected"⟩).map (·.kind) = some (.loss 4 "sink:rejected") := rfl

/-- Update the cursor after attempting to ship a slice of `sliceLen` lines (`good` valid events + `bad` corrupt lines):
* `delivered`: advances `offset` by `sliceLen`; adds `bad` to `lost` (tagged `"spool:corrupt"` when `bad > 0` and no prior loss).
* `transientFail` / `authFail`: keeps `offset` and `lost` unchanged so ZERO events in the slice are lost (at-least-once).
* `permanentReject`: advances `offset` by `sliceLen` so a poison batch cannot wedge the file, and adds `goodCount + bad` to `lost` (`"sink:rejected"`). -/
def settleBatch (c : Cursor) (sliceLen goodCount bad : Nat) (res : ShipResult) : Cursor :=
  match res with
  | .delivered =>
    let newLost := c.lost + bad
    let kind := if c.lost == 0 && bad > 0 then "spool:corrupt" else c.lostKind
    { c with offset := c.offset + sliceLen, lost := newLost, lostKind := kind }
  | .transientFail | .authFail => c
  | .permanentReject =>
    { c with offset := c.offset + sliceLen, lost := c.lost + goodCount + bad, lostKind := "sink:rejected" }

/-- **Transient failures never drop an event**: the cursor does not move. -/
theorem settleBatch_transient_keeps (c : Cursor) (s g b : Nat) :
    settleBatch c s g b .transientFail = c := rfl

theorem settleBatch_auth_keeps (c : Cursor) (s g b : Nat) :
    settleBatch c s g b .authFail = c := rfl

/-- **Permanent rejections count every event in the slice**: `lost` grows by `goodCount + bad`. -/
theorem settleBatch_rejected_counts (c : Cursor) (s g b : Nat) :
    (settleBatch c s g b .permanentReject).lost = c.lost + g + b ∧
    (settleBatch c s g b .permanentReject).offset = c.offset + s := ⟨rfl, rfl⟩

/-- **Conservation across delivery or rejection**: when `goodCount + bad = sliceLen` (from `decodeSlice_conserves`), advancing by `sliceLen` either delivers `goodCount` data events and counts `bad` in `lost`, or counts all `sliceLen` in `lost`. -/
theorem settleBatch_conserves (c : Cursor) (s g b : Nat) (h : g + b = s) (res : ShipResult)
    (hadv : res = .delivered ∨ res = .permanentReject) :
    (if res = .delivered then g else 0) + ((settleBatch c s g b res).lost - c.lost) = s := by
  rcases hadv with rfl | rfl <;> simp [settleBatch] <;> omega

/-- Settle the cursor after attempting to flush the pending `loss` event itself: clears `lost` and increments `lossSeq` on `.delivered`; keeps `lost` on any failure so a `loss` event is never lost either. -/
def settleLoss (c : Cursor) (res : ShipResult) : Cursor :=
  match res with
  | .delivered => { c with lost := 0, lossSeq := c.lossSeq + 1 }
  | _ => c

theorem settleLoss_delivered (c : Cursor) :
    (settleLoss c .delivered).lost = 0 ∧ (settleLoss c .delivered).lossSeq = c.lossSeq + 1 := ⟨rfl, rfl⟩

theorem settleLoss_failed (c : Cursor) (res : ShipResult) (h : res ≠ .delivered) :
    settleLoss c res = c := by cases res <;> simp_all [settleLoss]

/-- Witnesses for `settleBatch` and `settleLoss`. -/
example : settleBatch ⟨0, 0, initialLossSeq, "sink:rejected"⟩ 3 3 0 .transientFail = ⟨0, 0, initialLossSeq, "sink:rejected"⟩ := rfl
example : (settleBatch ⟨0, 0, initialLossSeq, "sink:rejected"⟩ 3 3 0 .permanentReject).lost = 3 := rfl
example : (settleBatch ⟨0, 0, initialLossSeq, "sink:rejected"⟩ 3 2 1 .delivered).lost = 1 := rfl
example : (if ShipResult.permanentReject = .delivered then 3 else 0) + ((settleBatch {} 3 3 0 .permanentReject).lost - ({} : Cursor).lost) = 3 :=
  settleBatch_conserves {} 3 3 0 rfl .permanentReject (Or.inr rfl)
example : settleLoss ⟨3, 3, initialLossSeq, "sink:rejected"⟩ .delivered = ⟨3, 0, initialLossSeq + 1, "sink:rejected"⟩ := rfl
example : settleLoss ⟨3, 3, initialLossSeq, "sink:rejected"⟩ .transientFail = ⟨3, 3, initialLossSeq, "sink:rejected"⟩ :=
  settleLoss_failed _ _ (by decide)

/-- Cursor path for a run inside `<spool_dir>/.ship/<run>.cursor`. -/
def cursorDir (spoolDir : String) : String := s!"{spoolDir}/.ship"
def cursorPath (spoolDir run : String) : String := s!"{spoolDir}/.ship/{run}.cursor"
def spoolPath (spoolDir name : String) : String := s!"{spoolDir}/{name}"

theorem cursorDir_eq (d : String) : cursorDir d = d ++ "/.ship" := rfl

/-- Ship one batch in a single pass (no intra-pass retry count): `400`/`422` (`rejected`) counts as `permanentReject` on the first answer; `auth` fails as `authFail`; transient errors return `transientFail` so the cursor stays unmoved for the next `poll_ms` pass. -/
def shipPost {m : Type → Type} [Monad m]
    (post : m (Except String Unit)) : m ShipResult := do
  match ← post with
  | .ok () => pure .delivered
  | .error raw =>
    match classifySinkError 0 raw with
    | .auth => pure .authFail
    | .transient _ => pure .transientFail
    | .rejected _ => pure .permanentReject

theorem shipPost_ok {m : Type → Type} [Monad m] [LawfulMonad m] :
    shipPost (m := m) (pure (.ok ())) = pure .delivered := by
  simp [shipPost]

theorem shipPost_rejected_first_answer {m : Type → Type} [Monad m] [LawfulMonad m] (raw : String) (w : Nat)
    (h : classifySinkError 0 raw = .rejected w) :
    shipPost (m := m) (pure (.error raw)) = pure .permanentReject := by
  simp [shipPost, h]

theorem shipPost_transient_first_answer {m : Type → Type} [Monad m] [LawfulMonad m] (raw : String) (w : Nat)
    (h : classifySinkError 0 raw = .transient w) :
    shipPost (m := m) (pure (.error raw)) = pure .transientFail := by
  simp [shipPost, h]

#guard Id.run (shipPost (pure (.ok ()))) == .delivered
#guard Id.run (shipPost (pure (.error "lung:http400:-1:bad"))) == .permanentReject
#guard Id.run (shipPost (pure (.error "lung:http422:-1:unprocessable"))) == .permanentReject
#guard Id.run (shipPost (pure (.error "lung:http503:-1:busy"))) == .transientFail
#guard Id.run (shipPost (pure (.error "lung:http401:-1:no"))) == .authFail

/-- One step of shipping a spool file's complete lines from `cur`: returns `none` when caught up and no pending loss; otherwise `some (batchToPost, isLossFlush, settleFn)`. -/
inductive FilePlan where
  /-- Caught up and `lost = 0`: nothing to send or write. -/
  | idle
  /-- Corrupt-only slice (`good = []`, `sliceLen > 0`): advance cursor and count `bad` without making an empty HTTP request. -/
  | skipCorrupt (next : Cursor)
  /-- Send `batch` of data events; settle the cursor with the `ShipResult`. -/
  | sendData (batch : List TelEvent) (sliceLen goodCount bad : Nat)
  /-- Caught up on lines, `lost > 0`: flush ONE counted `loss` event `ev`. -/
  | sendLoss (ev : TelEvent)
  deriving DecidableEq, Repr

def planFileStep (batchRows : Nat) (tenant run inst image commit : String) (nowMs : Nat)
    (allLines : List String) (cur : Cursor) : FilePlan :=
  let slice := (allLines.drop cur.offset).take batchRows
  match slice with
  | [] =>
    match pendingLossEvent tenant run inst image commit nowMs cur with
    | none => .idle
    | some ev => .sendLoss ev
  | _ =>
    let (good, bad) := decodeSlice slice
    match good with
    | [] => .skipCorrupt (settleBatch cur slice.length 0 bad .delivered)
    | _ => .sendData good slice.length good.length bad

theorem planFileStep_caught_up_idle (b : Nat) (t r i im cm : String) (now : Nat) (ls : List String) (cur : Cursor)
    (hlen : ls.length ≤ cur.offset) (hlost : cur.lost = 0) :
    planFileStep b t r i im cm now ls cur = .idle := by
  unfold planFileStep
  rw [List.drop_eq_nil_of_le hlen]
  simp [(pendingLossEvent_none_iff t r i im cm now cur).2 hlost]

theorem planFileStep_caught_up_loss (b : Nat) (t r i im cm : String) (now : Nat) (ls : List String) (cur : Cursor)
    (hlen : ls.length ≤ cur.offset) (hlost : cur.lost ≠ 0) :
    ∃ ev, planFileStep b t r i im cm now ls cur = .sendLoss ev ∧ ev.kind = .loss cur.lost cur.lostKind := by
  unfold planFileStep
  rw [List.drop_eq_nil_of_le hlen]
  simp [pendingLossEvent, hlost]

example : planFileStep 10 "t0" "r0" "w0" "" "" 1000 [] {} = .idle :=
  planFileStep_caught_up_idle 10 "t0" "r0" "w0" "" "" 1000 [] {} (by decide) rfl
example : ∃ ev, planFileStep 10 "t0" "r0" "w0" "" "" 1000 [] { lost := 5 } = .sendLoss ev ∧ ev.kind = .loss 5 "sink:rejected" :=
  planFileStep_caught_up_loss 10 "t0" "r0" "w0" "" "" 1000 [] { lost := 5 } (by decide) (by decide)

/-- Cursor tmp path (`<dst>.tmp`) for atomic replacement. -/
def cursorTmpPath (spoolDir run : String) : String := cursorPath spoolDir run ++ ".tmp"

/-- Worst exit code across spool files: `0` when all delivered/rejected-and-counted, `3` on transient sink failure, `2` on auth failure (`2` dominates `3`). -/
def mergeExit (acc : UInt32) : ShipResult → UInt32
  | .delivered | .permanentReject => acc
  | .transientFail => if acc == 2 then 2 else 3
  | .authFail => 2

theorem mergeExit_delivered (a : UInt32) : mergeExit a .delivered = a := rfl
theorem mergeExit_auth (a : UInt32) : mergeExit a .authFail = 2 := rfl

/-- Sort file names and pairs `(name, run)` of `<run>.jsonl` entries in deterministic lexical order (`List.mergeSort`). -/
def spoolFilesOf (names : List String) : List (String × String) :=
  let sorted := names.mergeSort (fun a b => decide (a ≤ b))
  sorted.filterMap fun n => (runOfFileName n).map (n, ·)

theorem spoolFilesOf_nil : spoolFilesOf [] = [] := by simp [spoolFilesOf]

/-- Drain loop for one `<run>.jsonl` file over an abstract monad `m`, bounded by `fuel` slices (each non-idle step strictly advances `offset` or clears `lost`, so `lines.length + 2` steps always suffice). -/
def drainFileM {m : Type → Type} [Monad m]
    (readRaw : m String) (readCur : m Cursor) (writeCur : Cursor → m Unit)
    (nowMs : m Nat) (post : List TelEvent → m (Except String Unit))
    (batchRows : Nat) (tenant inst image commit run : String) : m ShipResult := do
  let raw ← readRaw
  let lines := wholeLines raw
  let rec loop : Nat → m ShipResult
    | 0 => pure .delivered
    | fuel + 1 => do
      let cur ← readCur
      match planFileStep batchRows tenant run inst image commit (← nowMs) lines cur with
      | .idle => pure .delivered
      | .skipCorrupt next =>
        writeCur next
        loop fuel
      | .sendData batch sliceLen goodCount bad =>
        let res ← shipPost (post batch)
        let next := settleBatch cur sliceLen goodCount bad res
        writeCur next
        match res with
        | .delivered | .permanentReject => loop fuel
        | .transientFail | .authFail => pure res
      | .sendLoss ev =>
        let res ← shipPost (post [ev])
        writeCur (settleLoss cur res)
        pure res
  loop (lines.length + 2)

/-- Top-level boot plan from CLI args + optional profile text + environment lookup: returns `Left (stderr, exitCode)` when done immediately, or `Right (prof, spoolDir, tenant, cfg, pw, once)` when shipping should run. -/
structure ShipReady where
  spoolDir : String
  tenant : String
  cfg : SinkCfg
  password : String
  once : Bool

def bootPlan (args : List String) (explicitProf : Option String → Option String) (envProf envHome envHomeSys : Option String)
    (getEnv : String → Option String) : Except (Option String × UInt32) (Json × ShipReady) :=
  match parseCli args with
  | .error r => .error (some r.message, 2)
  | .ok cli =>
    let home := ServeRun.homeOf envHome envHomeSys
    let path := match cli.profile with
      | some p => p
      | none => QueueConn.profilePathOf envProf home
    match (explicitProf (some path)).bind (fun txt => (Json.parse txt).toOption) with
    | none => .error (some "lung-telemetry: host profile is missing or not valid JSON", 2)
    | some prof =>
      match TelemetryLifecycle.Cfg.ofProfile prof with
      | none => .error (none, 0)
      | some sc =>
        match SinkCfg.ofProfile prof with
        | .error r => .error (some r.message, 2)
        | .ok none => .error (none, 0)
        | .ok (some cfg) =>
          match credOf cfg.passwordEnv (getEnv cfg.passwordEnv) with
          | .error r => .error (some r.message, 2)
          | .ok pw => .ok (prof, { spoolDir := sc.dir, tenant := sc.tenant, cfg, password := pw, once := cli.once })

theorem bootPlan_bad_cli :
    bootPlan [] (fun _ => none) none none none (fun _ => none) =
      .error (some (Refusal.message .usage), 2) := rfl

/-- Shipper instance label (`<host>/shipper/<pid>`) and `(image, commit)` provenance. -/
def shipperMeta (prof : Json) (pid : Nat) (envImg envCom : Option String) : String × String × String :=
  (TelemetryLifecycle.instanceName (WorkSteps.meOf prof) "shipper" pid,
   TelemetryLifecycle.pick [envImg],
   TelemetryLifecycle.pick [envCom])

theorem shipperMeta_zero :
    shipperMeta (Json.mkObj []) 0 none none = ("?-shipper-0", "", "") := by decide +kernel

/-- Run `drainFile` across all `(name, run)` pairs from `entryNames` and fold the worst exit code with `mergeExit`. -/
def shipPassM {m : Type → Type} [Monad m]
    (entryNames : List String) (drainOne : String → String → m ShipResult) : m UInt32 :=
  (spoolFilesOf entryNames).foldlM (fun acc (name, run) => do
    pure (mergeExit acc (← drainOne name run))) 0

theorem shipPassM_nil {m : Type → Type} [Monad m] (f : String → String → m ShipResult) :
    shipPassM [] f = pure 0 := by
  simp [shipPassM, spoolFilesOf]

/-- Monadic boot plan: reads the profile file and the named credential env var only when needed, returning either `(stderr?, exitCode)` or `(prof, ShipReady)`. -/
def bootM {m : Type → Type} [Monad m]
    (args : List String)
    (getEnv : String → m (Option String))
    (readFileOpt : String → m (Option String)) : m (Except (Option String × UInt32) (Json × ShipReady)) := do
  match parseCli args with
  | .error r => pure (.error (some r.message, 2))
  | .ok cli =>
    let envProf ← getEnv "LUNG_HOST_PROFILE"
    let envHome ← getEnv "LUNG_HOME"
    let envHomeSys ← getEnv "HOME"
    let path := cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf envHome envHomeSys))
    match (← readFileOpt path).bind (fun txt => (Json.parse txt).toOption) with
    | none => pure (.error (some "lung-telemetry: host profile is missing or not valid JSON", 2))
    | some prof =>
      match TelemetryLifecycle.Cfg.ofProfile prof with
      | none => pure (.error (none, 0))
      | some sc =>
        match SinkCfg.ofProfile prof with
        | .error r => pure (.error (some r.message, 2))
        | .ok none => pure (.error (none, 0))
        | .ok (some cfg) =>
          match credOf cfg.passwordEnv (← getEnv cfg.passwordEnv) with
          | .error r => pure (.error (some r.message, 2))
          | .ok pw => pure (.ok (prof, { spoolDir := sc.dir, tenant := sc.tenant, cfg, password := pw, once := cli.once }))

theorem bootM_bad_cli {m : Type → Type} [Monad m] (g : String → m (Option String)) (r : String → m (Option String)) :
    bootM [] g r = pure (.error (some (Refusal.message .usage), 2)) := rfl

/-- Dispatch after `bootM`: either emit optional stderr and exit `code`, or call `onOnce` (for `--once`) / `onLoop` (for daemon loop). -/
def runBootM {m : Type → Type} [Monad m]
    (b : Except (Option String × UInt32) (Json × ShipReady))
    (eprintln : String → m Unit)
    (onOnce : Json → ShipReady → m UInt32)
    (onLoop : Json → ShipReady → m UInt32) : m UInt32 :=
  match b with
  | .error (msg?, code) => do
    if let some msg := msg? then eprintln msg
    pure code
  | .ok (prof, ready) =>
    if ready.once then onOnce prof ready else onLoop prof ready

theorem runBootM_err_none {m : Type → Type} [Monad m]
    (ep : String → m Unit) (o1 o2 : Json → ShipReady → m UInt32) (c : UInt32) :
    runBootM (.error (none, c)) ep o1 o2 = pure c := rfl


/-- Decode an optional cursor file string, defaulting to the empty cursor when absent. -/
def cursorOfOpt (opt : Option String) : Cursor :=
  match opt with
  | some s => Cursor.decode s
  | none => {}

theorem cursorOfOpt_none : cursorOfOpt none = {} := rfl
theorem cursorOfOpt_some (s : String) : cursorOfOpt (some s) = Cursor.decode s := rfl

/-- Monadic cursor read over an optional file-reader port. -/
def readCursorM {m : Type → Type} [Monad m]
    (readOpt : String → m (Option String)) (spoolDir run : String) : m Cursor := do
  pure (cursorOfOpt (← readOpt (cursorPath spoolDir run)))

/-- Monadic atomic cursor write over directory/file/permission/rename ports. -/
def writeCursorM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (createDirAll : String → m Unit)
    (chmodDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (chmodFile : String → m Unit)
    (renameFile : String → String → m Unit)
    (spoolDir run : String) (c : Cursor) : m Unit := do
  let dir := cursorDir spoolDir
  let existed ← pathExists dir
  createDirAll dir
  if !existed then
    chmodDir dir
  let dst := cursorPath spoolDir run
  let tmp := cursorTmpPath spoolDir run
  writeFile tmp c.encode
  chmodFile tmp
  renameFile tmp dst

/-- Post a batch to ClickHouse and, on success, optionally to OTLP. -/
def postToSinksM {m : Type → Type} [Monad m]
    (insertClickHouse : List TelEvent → m (Except String Unit))
    (exportOtlp? : Option (List TelEvent → m (Except String Unit)))
    (evs : List TelEvent) : m (Except String Unit) := do
  match ← insertClickHouse evs with
  | .error e => pure (.error e)
  | .ok () =>
    match exportOtlp? with
    | none => pure (.ok ())
    | some exportOtlp => exportOtlp evs

theorem postToSinksM_none_ok {m : Type → Type} [Monad m] [LawfulMonad m] (evs : List TelEvent) :
    postToSinksM (m := m) (fun _ => pure (.ok ())) none evs = pure (.ok ()) := by
  simp [postToSinksM]

theorem postToSinksM_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (e : String) (otlp : Option (List TelEvent → m (Except String Unit))) (evs : List TelEvent) :
    postToSinksM (m := m) (fun _ => pure (.error e)) otlp evs = pure (.error e) := by
  simp [postToSinksM]

/-- Monadic `shipReady` over directory/env/pid/drain ports: skips when `spoolDir` does not exist. -/
def shipReadyM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (readDirNames : String → m (List String))
    (getPid : m Nat)
    (getEnv : String → m (Option String))
    (drainOne : String → String → String → String → String → m ShipResult)
    (prof : Json) (ready : ShipReady) : m UInt32 := do
  if !(← pathExists ready.spoolDir) then
    pure 0
  else
    let names ← readDirNames ready.spoolDir
    let pid ← getPid
    let img ← getEnv TelemetryLifecycle.imageVar
    let com ← getEnv TelemetryLifecycle.commitVar
    let (inst, image, commit) := shipperMeta prof pid img com
    shipPassM names (fun name run => drainOne inst image commit name run)

theorem shipReadyM_absent {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDirNames : String → m (List String))
    (getPid : m Nat)
    (getEnv : String → m (Option String))
    (drainOne : String → String → String → String → String → m ShipResult)
    (prof : Json) (ready : ShipReady) :
    shipReadyM (fun _ => pure false) readDirNames getPid getEnv drainOne prof ready = pure 0 := by
  simp [shipReadyM]

/-- Open OTLP and dispatch to `run` on success or print `errOtlp r` and return `2` on error. -/
def withOtlpM {m : Type → Type} [Monad m] {R O : Type}
    (openOtlp : m (Except R (Option O)))
    (errOtlp : R → String)
    (eprintln : String → m Unit)
    (run : Option O → m UInt32) : m UInt32 := do
  match ← openOtlp with
  | .error r =>
    eprintln (errOtlp r)
    pure 2
  | .ok otlp? => run otlp?

theorem withOtlpM_err {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (r : R) (errOtlp : R → String) (eprintln : String → m Unit) (run : Option O → m UInt32) :
    withOtlpM (pure (.error r)) errOtlp eprintln run = (do eprintln (errOtlp r); pure 2) := by
  simp [withOtlpM]

theorem withOtlpM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (otlp? : Option O) (errOtlp : R → String) (eprintln : String → m Unit) (run : Option O → m UInt32) :
    withOtlpM (pure (.ok otlp?)) errOtlp eprintln run = run otlp? := by
  simp [withOtlpM]

/-- Monadic `shipOnceWith`: builds a `ShipReady` from `TelemetryLifecycle.Cfg.ofProfile`, opens ClickHouse and OTLP sinks, and runs `shipOne` when enabled. -/
def shipOnceM {m : Type → Type} [Monad m] {R1 R2 H O : Type}
    (openCh : Json → m (Except R1 (Option H)))
    (errCh : R1 → String)
    (cfgOf : H → SinkCfg)
    (openOtlp : Json → m (Except R2 (Option O)))
    (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (shipOne : H → Json → ShipReady → Option O → m UInt32)
    (prof : Json) : m UInt32 := do
  match TelemetryLifecycle.Cfg.ofProfile prof with
  | none => pure 0
  | some sc =>
    match ← openCh prof with
    | .error r =>
      eprintln (errCh r)
      pure 2
    | .ok none => pure 0
    | .ok (some snk) =>
      withOtlpM (openOtlp prof) errOtlp eprintln fun otlp? =>
        shipOne snk prof { spoolDir := sc.dir, tenant := sc.tenant, cfg := cfgOf snk, password := "", once := true } otlp?

theorem shipOnceM_off {m : Type → Type} [Monad m] {R1 R2 H O : Type}
    (openCh : Json → m (Except R1 (Option H)))
    (errCh : R1 → String)
    (cfgOf : H → SinkCfg)
    (openOtlp : Json → m (Except R2 (Option O)))
    (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (shipOne : H → Json → ShipReady → Option O → m UInt32) :
    shipOnceM openCh errCh cfgOf openOtlp errOtlp eprintln shipOne (Json.mkObj []) = pure 0 := by
  have h : TelemetryLifecycle.Cfg.ofProfile (Json.mkObj []) = none := by decide +kernel
  simp [shipOnceM, h]

theorem shipOnceM_chErr {m : Type → Type} [Monad m] [LawfulMonad m] {R1 R2 H O : Type}
    (prof : Json) (sc : TelemetryLifecycle.Cfg) (r : R1)
    (hSc : TelemetryLifecycle.Cfg.ofProfile prof = some sc)
    (openCh : Json → m (Except R1 (Option H))) (hCh : openCh prof = pure (.error r))
    (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (openOtlp : Json → m (Except R2 (Option O))) (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (shipOne : H → Json → ShipReady → Option O → m UInt32) :
    shipOnceM openCh errCh cfgOf openOtlp errOtlp eprintln shipOne prof = (do eprintln (errCh r); pure 2) := by
  simp [shipOnceM, hSc, hCh]

theorem shipOnceM_chNone {m : Type → Type} [Monad m] [LawfulMonad m] {R1 R2 H O : Type}
    (prof : Json) (sc : TelemetryLifecycle.Cfg)
    (hSc : TelemetryLifecycle.Cfg.ofProfile prof = some sc)
    (openCh : Json → m (Except R1 (Option H))) (hCh : openCh prof = pure (.ok none))
    (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (openOtlp : Json → m (Except R2 (Option O))) (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (shipOne : H → Json → ShipReady → Option O → m UInt32) :
    shipOnceM openCh errCh cfgOf openOtlp errOtlp eprintln shipOne prof = pure 0 := by
  simp [shipOnceM, hSc, hCh]

theorem shipOnceM_otlpErr {m : Type → Type} [Monad m] [LawfulMonad m] {R1 R2 H O : Type}
    (prof : Json) (sc : TelemetryLifecycle.Cfg) (snk : H) (r : R2)
    (hSc : TelemetryLifecycle.Cfg.ofProfile prof = some sc)
    (openCh : Json → m (Except R1 (Option H))) (hCh : openCh prof = pure (.ok (some snk)))
    (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (openOtlp : Json → m (Except R2 (Option O))) (hOtlp : openOtlp prof = pure (.error r))
    (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (shipOne : H → Json → ShipReady → Option O → m UInt32) :
    shipOnceM openCh errCh cfgOf openOtlp errOtlp eprintln shipOne prof = (do eprintln (errOtlp r); pure 2) := by
  simp [shipOnceM, hSc, hCh, withOtlpM, hOtlp]

theorem shipOnceM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {R1 R2 H O : Type}
    (prof : Json) (sc : TelemetryLifecycle.Cfg) (snk : H) (otlp? : Option O)
    (hSc : TelemetryLifecycle.Cfg.ofProfile prof = some sc)
    (openCh : Json → m (Except R1 (Option H))) (hCh : openCh prof = pure (.ok (some snk)))
    (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (openOtlp : Json → m (Except R2 (Option O))) (hOtlp : openOtlp prof = pure (.ok otlp?))
    (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (shipOne : H → Json → ShipReady → Option O → m UInt32) :
    shipOnceM openCh errCh cfgOf openOtlp errOtlp eprintln shipOne prof =
      shipOne snk prof { spoolDir := sc.dir, tenant := sc.tenant, cfg := cfgOf snk, password := "", once := true } otlp? := by
  simp [shipOnceM, hSc, hCh, withOtlpM, hOtlp]

/-- One tick of the daemon loop: runs `shipOne` and sleeps `pollMs`. -/
def loopStepM {m : Type → Type} [Monad m]
    (shipOne : m UInt32) (sleep : Nat → m Unit) (pollMs : Nat) : m Unit := do
  let _ ← shipOne
  sleep pollMs

theorem loopStepM_eq {m : Type → Type} [Monad m]
    (shipOne : m UInt32) (sleep : Nat → m Unit) (pollMs : Nat) :
    loopStepM shipOne sleep pollMs = (do let _ ← shipOne; sleep pollMs) := rfl

/-- Forever daemon loop over `loopStepM`. -/
partial def loopShipM {m : Type → Type} [Monad m]
    (shipOne : m UInt32) (sleep : Nat → m Unit) (pollMs : Nat) : m UInt32 := do
  loopStepM shipOne sleep pollMs
  loopShipM shipOne sleep pollMs

/-- Full `lung-telemetry ship` orchestration over ports: boot, optional OTLP open, and `--once` vs daemon loop dispatch. -/
def mainM {m : Type → Type} [Monad m] {R O : Type}
    (args : List String)
    (getEnv : String → m (Option String))
    (readFileOpt : String → m (Option String))
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (sleep : Nat → m Unit)
    (runPass : Json → ShipReady → Option O → m UInt32) : m UInt32 := do
  let b ← bootM args getEnv readFileOpt
  runBootM b eprintln
    (fun prof ready =>
      withOtlpM (openOtlp prof) errOtlp eprintln (fun otlp? => runPass prof ready otlp?))
    (fun prof ready =>
      withOtlpM (openOtlp prof) errOtlp eprintln (fun otlp? =>
        loopShipM (runPass prof ready otlp?) sleep ready.cfg.pollMs))

theorem mainM_badCli {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (args : List String) (r : Refusal) (h : parseCli args = .error r)
    (getEnv : String → m (Option String))
    (readFileOpt : String → m (Option String))
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (sleep : Nat → m Unit)
    (runPass : Json → ShipReady → Option O → m UInt32) :
    mainM args getEnv readFileOpt eprintln openOtlp errOtlp sleep runPass =
      (do eprintln r.message; pure 2) := by
  simp [mainM, bootM, h, runBootM]

theorem mainM_missingProfile {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (args : List String) (cli : CliArgs) (hCli : parseCli args = .ok cli)
    (getEnv : String → m (Option String))
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (sleep : Nat → m Unit)
    (runPass : Json → ShipReady → Option O → m UInt32) :
    mainM args getEnv (fun _ => pure none) eprintln openOtlp errOtlp sleep runPass =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln "lung-telemetry: host profile is missing or not valid JSON"
        pure 2) := by
  simp [mainM, bootM, hCli, runBootM]

theorem mainM_off {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (args : List String) (cli : CliArgs) (text : String) (prof : Json)
    (hCli : parseCli args = .ok cli)
    (hParse : (Json.parse text).toOption = some prof)
    (hTel : TelemetryLifecycle.Cfg.ofProfile prof = none)
    (getEnv : String → m (Option String))
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (sleep : Nat → m Unit)
    (runPass : Json → ShipReady → Option O → m UInt32) :
    mainM args getEnv (fun _ => pure (some text)) eprintln openOtlp errOtlp sleep runPass =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        pure 0) := by
  simp [mainM, bootM, hCli, hParse, hTel, runBootM]

theorem mainM_once_otlpErr {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (args : List String) (cli : CliArgs) (text : String) (prof : Json)
    (sc : TelemetryLifecycle.Cfg) (cfg : SinkCfg) (v : Option String) (pw : String) (err : R)
    (hCli : parseCli args = .ok cli)
    (hOnce : cli.once = true)
    (hParse : (Json.parse text).toOption = some prof)
    (hSc : TelemetryLifecycle.Cfg.ofProfile prof = some sc)
    (hCfg : SinkCfg.ofProfile prof = .ok (some cfg))
    (getEnv : String → m (Option String))
    (hEnv : getEnv cfg.passwordEnv = pure v)
    (hCred : credOf cfg.passwordEnv v = .ok pw)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (hOtlp : openOtlp prof = pure (.error err))
    (sleep : Nat → m Unit)
    (runPass : Json → ShipReady → Option O → m UInt32) :
    mainM args getEnv (fun _ => pure (some text)) eprintln openOtlp errOtlp sleep runPass =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        eprintln (errOtlp err)
        pure 2) := by
  simp [mainM, bootM, hCli, hOnce, hParse, hSc, hCfg, hEnv, hCred, runBootM, withOtlpM, hOtlp]

theorem mainM_once_ok {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type}
    (args : List String) (cli : CliArgs) (text : String) (prof : Json)
    (sc : TelemetryLifecycle.Cfg) (cfg : SinkCfg) (v : Option String) (pw : String) (otlp? : Option O)
    (hCli : parseCli args = .ok cli)
    (hOnce : cli.once = true)
    (hParse : (Json.parse text).toOption = some prof)
    (hSc : TelemetryLifecycle.Cfg.ofProfile prof = some sc)
    (hCfg : SinkCfg.ofProfile prof = .ok (some cfg))
    (getEnv : String → m (Option String))
    (hEnv : getEnv cfg.passwordEnv = pure v)
    (hCred : credOf cfg.passwordEnv v = .ok pw)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (hOtlp : openOtlp prof = pure (.ok otlp?))
    (sleep : Nat → m Unit)
    (runPass : Json → ShipReady → Option O → m UInt32) :
    mainM args getEnv (fun _ => pure (some text)) eprintln openOtlp errOtlp sleep runPass =
      (do
        let _ ← getEnv "LUNG_HOST_PROFILE"
        let _ ← getEnv "LUNG_HOME"
        let _ ← getEnv "HOME"
        runPass prof { spoolDir := sc.dir, tenant := sc.tenant, cfg, password := pw, once := true } otlp?) := by
  simp [mainM, bootM, hCli, hOnce, hParse, hSc, hCfg, hEnv, hCred, runBootM, withOtlpM, hOtlp]

-- Non-vacuity witnesses for `shipOnceM`, `loopStepM`, and `mainM`.
#guard
  (Id.run (StateT.run
    (shipOnceM (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit)
      (fun _ => pure (.ok none)) id id (fun _ => pure (.ok none)) id
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ _ _ _ => pure 0) (Json.mkObj [])) []) ==
    (0, []))

#guard
  (Id.run (StateT.run
    (shipOnceM (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit)
      (fun _ => pure (.error "bad ch")) id id (fun _ => pure (.ok none)) id
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ _ _ _ => pure 0) sampleProf) []) ==
    (2, ["err:bad ch"]))

private def witnessCfg : SinkCfg :=
  ⟨"http://127.0.0.1:8123", "tel_db", "tel_inserter", "TEL_SINK_PASSWORD", 10000, 500, 1000⟩

#guard
  (Id.run (StateT.run
    (shipOnceM (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit)
      (fun _ => pure (.ok (some witnessCfg))) id id (fun _ => pure (.error "bad otlp")) id
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ _ _ _ => pure 0) sampleProf) []) ==
    (2, ["err:bad otlp"]))

#guard
  (Id.run (StateT.run
    (shipOnceM (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit)
      (fun _ => pure (.ok (some witnessCfg))) id id (fun _ => pure (.ok (some ()))) id
      (fun s => modify (· ++ [s!"err:{s}"]))
      (fun _ _ ready otlp? => do modify (· ++ [s!"once:{ready.tenant}:{otlp?.isSome}"]); pure 0)
      sampleProf) []) ==
    (0, ["once:t0:true"]))

#guard
  (Id.run (StateT.run
    (loopStepM (pure 0) (fun w => modify (· ++ [s!"sleep:{w}"])) 1000) []) ==
    ((), ["sleep:1000"]))

#guard
  (Id.run (StateT.run
    (mainM (R := String) (O := Unit) ["bogus"] (fun _ => pure none) (fun _ => pure none)
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok none)) id (fun _ => pure ())
      (fun _ _ _ => pure 0)) []) ==
    (2, [s!"err:{Refusal.usage.message}"]))

#guard
  (Id.run (StateT.run
    (mainM (R := String) (O := Unit) ["ship", "p.json", "--once"] (fun _ => pure none) (fun _ => pure none)
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok none)) id (fun _ => pure ())
      (fun _ _ _ => pure 0)) []) ==
    (2, ["err:lung-telemetry: host profile is missing or not valid JSON"]))

#guard
  (Id.run (StateT.run
    (mainM (R := String) (O := Unit) ["ship", "p.json", "--once"] (fun _ => pure none) (fun _ => pure (some "{}"))
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok none)) id (fun _ => pure ())
      (fun _ _ _ => pure 0)) []) ==
    (0, []))

#guard
  (Id.run (StateT.run
    (mainM (R := String) (O := Unit) ["ship", "p.json", "--once"]
      (fun k => pure (if k == "TEL_SINK_PASSWORD" then some "secret" else none))
      (fun _ => pure (some sampleProf.compress))
      (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok (some ()))) id (fun _ => pure ())
      (fun _ ready otlp? => do
        modify (· ++ [s!"ship:{ready.tenant}:{otlp?.isSome}"])
        pure 0)) []) ==
    (0, ["ship:t0:true"]))

/-! ## ClickHouse HTTP sink batch preparation and open orchestration -/

/-- ClickHouse HTTP authentication headers (`X-ClickHouse-User`, `X-ClickHouse-Key`). -/
def clickHouseAuthHeaders (user password : String) : String :=
  authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" user password

theorem clickHouseAuthHeaders_eq (u p : String) :
    clickHouseAuthHeaders u p = authHeadersOf "X-ClickHouse-User" "X-ClickHouse-Key" u p := rfl

/-- Request payload prepared for a ClickHouse `JSONEachRow` batch insert; `none` when `evs` is empty. -/
structure BatchRequest where
  url : String
  headers : String
  body : String
  timeoutMs : UInt32
  deriving DecidableEq, BEq, Repr

/-- Prepare a ClickHouse HTTP `POST` request for a batch of events, or `none` if the batch is empty. -/
def prepareBatch (cfg : SinkCfg) (password : String) (evs : List TelEvent) : Option BatchRequest :=
  (batchToken evs).map fun tok => {
    url := insertUrl cfg tok
    headers := clickHouseAuthHeaders cfg.user password
    body := batchBody evs
    timeoutMs := cfg.timeoutMs.toUInt32
  }

theorem prepareBatch_empty (cfg : SinkCfg) (password : String) :
    prepareBatch cfg password [] = none := rfl

theorem prepareBatch_nonempty (cfg : SinkCfg) (password : String) (e : TelEvent) (es : List TelEvent) :
    prepareBatch cfg password (e :: es) = some {
      url := insertUrl cfg (dedupeToken e.env.run
        (es.foldl (fun m x => min m x.env.seq) e.env.seq)
        (es.foldl (fun m x => max m x.env.seq) e.env.seq))
      headers := clickHouseAuthHeaders cfg.user password
      body := batchBody (e :: es)
      timeoutMs := cfg.timeoutMs.toUInt32
    } := rfl

/-- Insert a batch of `TelemetryEvent.Event` over an abstract HTTP POST effect `postReq`:
empty batches succeed without calling `postReq`; non-empty batches format `JSONEachRow` via `prepareBatch` and forward `postReq`'s result. -/
def insertBatchM {m : Type → Type} [Monad m]
    (postReq : BatchRequest → m (Except String Unit))
    (cfg : SinkCfg) (password : String) (evs : List TelEvent) : m (Except String Unit) :=
  match prepareBatch cfg password evs with
  | none => pure (.ok ())
  | some req => postReq req

theorem insertBatchM_empty {m : Type → Type} [Monad m]
    (postReq : BatchRequest → m (Except String Unit)) (cfg : SinkCfg) (password : String) :
    insertBatchM postReq cfg password [] = pure (.ok ()) := rfl

theorem insertBatchM_nonempty {m : Type → Type} [Monad m]
    (postReq : BatchRequest → m (Except String Unit))
    (cfg : SinkCfg) (password : String) (e : TelEvent) (es : List TelEvent) :
    insertBatchM postReq cfg password (e :: es) = postReq {
      url := insertUrl cfg (dedupeToken e.env.run
        (es.foldl (fun m x => min m x.env.seq) e.env.seq)
        (es.foldl (fun m x => max m x.env.seq) e.env.seq))
      headers := clickHouseAuthHeaders cfg.user password
      body := batchBody (e :: es)
      timeoutMs := cfg.timeoutMs.toUInt32
    } := rfl

theorem insertBatchM_post_err {m : Type → Type} [Monad m]
    (cfg : SinkCfg) (password : String) (e : TelEvent) (es : List TelEvent) (msg : String) :
    insertBatchM (m := m) (fun _ => pure (.error msg)) cfg password (e :: es) = pure (.error msg) := rfl

theorem insertBatchM_post_ok {m : Type → Type} [Monad m]
    (cfg : SinkCfg) (password : String) (e : TelEvent) (es : List TelEvent) :
    insertBatchM (m := m) (fun _ => pure (.ok ())) cfg password (e :: es) = pure (.ok ()) := rfl

-- Non-vacuity witnesses for `prepareBatch` and `insertBatchM`
private def sampleSinkCfg : SinkCfg :=
  ⟨"http://127.0.0.1:8123", "tel_db", "tel_inserter", "TEL_SINK_PASSWORD", 10000, 500, 1000⟩

example : insertBatchM (m := Id) (fun _ => .error "down") sampleSinkCfg "pw" [] = .ok () := rfl
example : insertBatchM (m := Id) (fun _ => .error "down") sampleSinkCfg "pw" [⟨TelemetryEvent.env0, .enqueued⟩] = .error "down" := rfl
example : insertBatchM (m := Id) (fun _ => .ok ()) sampleSinkCfg "pw" [⟨TelemetryEvent.env0, .enqueued⟩] = .ok () := rfl

/-- Open plan for `Lung.SinkClickHouse`: resolves `telemetry.sink` from the host profile and `password_env` via `getEnv` without deciding in `impl/`. -/
def openPlanM {m : Type → Type} [Monad m] (prof : Json) (getEnv : String → m (Option String)) :
    m (Except Refusal (Option (SinkCfg × String))) := do
  match SinkCfg.ofProfile prof with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some cfg) =>
    match credOf cfg.passwordEnv (← getEnv cfg.passwordEnv) with
    | .error r => pure (.error r)
    | .ok pw => pure (.ok (some (cfg, pw)))

theorem openPlanM_absent {m : Type → Type} [Monad m] (getEnv : String → m (Option String)) :
    openPlanM (Json.mkObj []) getEnv = pure (.ok none) := rfl

theorem openPlanM_ofProfile_err {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (prof : Json) (r : Refusal)
    (h : SinkCfg.ofProfile prof = .error r) :
    openPlanM prof getEnv = pure (.error r) := by
  simp [openPlanM, h]

theorem openPlanM_ofProfile_none {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (prof : Json)
    (h : SinkCfg.ofProfile prof = .ok none) :
    openPlanM prof getEnv = pure (.ok none) := by
  simp [openPlanM, h]

theorem openPlanM_some_unset {m : Type → Type} [Monad m] [LawfulMonad m]
    (prof : Json) (cfg : SinkCfg) (h : SinkCfg.ofProfile prof = .ok (some cfg)) :
    openPlanM (m := m) prof (fun _ => pure none) = pure (.error (.unsetEnv cfg.passwordEnv)) := by
  simp [openPlanM, h, credOf]

theorem openPlanM_some_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (prof : Json) (cfg : SinkCfg) (pw : String)
    (h : SinkCfg.ofProfile prof = .ok (some cfg)) (hpw : pw.isEmpty = false) :
    openPlanM (m := m) prof (fun _ => pure (some pw)) = pure (.ok (some (cfg, pw))) := by
  have hne : pw ≠ "" := by intro heq; subst heq; simp at hpw
  simp [openPlanM, h, credOf, hne]

/-- Open a ClickHouse sink handle over an abstract monad `m`: resolves `telemetry.sink` and `password_env` via `openPlanM` and constructs the handle with `mk`. -/
def openWithM {m : Type → Type} [Monad m] {H : Type}
    (getEnv : String → m (Option String))
    (mk : SinkCfg → String → H)
    (prof : Json) : m (Except Refusal (Option H)) := do
  match ← openPlanM prof getEnv with
  | .error r => pure (.error r)
  | .ok none => pure (.ok none)
  | .ok (some (cfg, pw)) => pure (.ok (some (mk cfg pw)))

theorem openWithM_absent {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : SinkCfg → String → H) :
    openWithM getEnv mk (Json.mkObj []) = pure (.ok none) := by
  simp [openWithM, openPlanM_absent]

theorem openWithM_ofProfile_err {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : SinkCfg → String → H)
    (prof : Json) (r : Refusal) (h : SinkCfg.ofProfile prof = .error r) :
    openWithM getEnv mk prof = pure (.error r) := by
  simp [openWithM, openPlanM_ofProfile_err getEnv prof r h]

theorem openWithM_ofProfile_none {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : SinkCfg → String → H)
    (prof : Json) (h : SinkCfg.ofProfile prof = .ok none) :
    openWithM getEnv mk prof = pure (.ok none) := by
  simp [openWithM, openPlanM_ofProfile_none getEnv prof h]

theorem openWithM_some_unset {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : SinkCfg → String → H) (prof : Json) (cfg : SinkCfg)
    (h : SinkCfg.ofProfile prof = .ok (some cfg)) :
    openWithM (m := m) (fun _ => pure none) mk prof = pure (.error (.unsetEnv cfg.passwordEnv)) := by
  simp [openWithM, openPlanM_some_unset prof cfg h]

theorem openWithM_some_ok {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : SinkCfg → String → H) (prof : Json) (cfg : SinkCfg) (pw : String)
    (h : SinkCfg.ofProfile prof = .ok (some cfg)) (hpw : pw.isEmpty = false) :
    openWithM (m := m) (fun _ => pure (some pw)) mk prof = pure (.ok (some (mk cfg pw))) := by
  simp [openWithM, openPlanM_some_ok prof cfg pw h hpw]

-- Non-vacuity witnesses for `openPlanM` and `openWithM`
example : openWithM (m := Id) (fun _ => none) Prod.mk (Json.mkObj []) = .ok none := rfl
example : openWithM (m := Id) (fun _ => none) Prod.mk sampleProf =
    .error (.unsetEnv "TEL_SINK_PASSWORD") := rfl
example : openWithM (m := Id) (fun _ => some "secret") Prod.mk sampleProf =
    .ok (some (sampleSinkCfg, "secret")) := rfl

/-- Abstract HTTP transport port (`method -> url -> headers -> ctype -> body -> timeoutMs -> m String`). -/
abbrev TransportM (m : Type → Type) := String → String → String → String → String → UInt32 → m String

/-- Post one prepared ClickHouse `BatchRequest` over a throwing transport `tr`, catching exceptions into `Except String Unit`. -/
def postReqM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (req : BatchRequest) : m (Except String Unit) :=
  tryCatch (do let _ ← tr "POST" req.url req.headers "application/x-ndjson" req.body req.timeoutMs; pure (.ok ()))
    (fun e => pure (.error (toString e)))

/-- Insert a batch of `TelemetryEvent.Event` over a throwing transport `tr` using `postReqM`. -/
def insertBatchWithM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (cfg : SinkCfg) (password : String) (evs : List TelEvent) :
    m (Except String Unit) :=
  insertBatchM (postReqM tr) cfg password evs

/-- Open a ClickHouse sink handle over an abstract monad `m` with `MonadExcept`, constructing the handle from `insertBatchWithM tr`. -/
def openWithTransportM {m : Type → Type} {ε : Type} {H : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String))
    (tr : TransportM m)
    (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H)
    (prof : Json) : m (Except Refusal (Option H)) :=
  openWithM getEnv (fun cfg pw => mk cfg (insertBatchWithM tr cfg pw)) prof

/-- Lift a `base` environment lookup into `m` and open a ClickHouse sink handle over `tr`, eliminating wrapper lambdas in `impl/`. -/
def openWithLiftM {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String))
    (tr : TransportM m)
    (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H)
    (prof : Json) : m (Except Refusal (Option H)) :=
  openWithTransportM (fun k => liftM (getEnv k)) tr mk prof

theorem postReqM_ok {ε : Type} [ToString ε] (tr : TransportM (Except ε)) (req : BatchRequest) (resp : String)
    (h : tr "POST" req.url req.headers "application/x-ndjson" req.body req.timeoutMs = .ok resp) :
    postReqM tr req = .ok (.ok ()) := by
  simp [postReqM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, h, pure, Except.pure, bind, Except.bind]

theorem postReqM_err {ε : Type} [ToString ε] (tr : TransportM (Except ε)) (req : BatchRequest) (e : ε)
    (h : tr "POST" req.url req.headers "application/x-ndjson" req.body req.timeoutMs = .error e) :
    postReqM tr req = .ok (.error (toString e)) := by
  simp [postReqM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, h, pure, Except.pure, bind, Except.bind]

theorem insertBatchWithM_empty {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (cfg : SinkCfg) (password : String) :
    insertBatchWithM tr cfg password [] = pure (.ok ()) := rfl

theorem insertBatchWithM_nonempty_ok {ε : Type} [ToString ε]
    (tr : TransportM (Except ε)) (cfg : SinkCfg) (password : String)
    (e : TelEvent) (es : List TelEvent) (resp : String)
    (h : tr "POST"
      (insertUrl cfg (dedupeToken e.env.run
        (es.foldl (fun m x => min m x.env.seq) e.env.seq)
        (es.foldl (fun m x => max m x.env.seq) e.env.seq)))
      (clickHouseAuthHeaders cfg.user password) "application/x-ndjson"
      (batchBody (e :: es)) cfg.timeoutMs.toUInt32 = .ok resp) :
    insertBatchWithM tr cfg password (e :: es) = .ok (.ok ()) := by
  unfold insertBatchWithM
  rw [insertBatchM_nonempty]
  exact postReqM_ok tr _ resp h

theorem insertBatchWithM_nonempty_err {ε : Type} [ToString ε]
    (tr : TransportM (Except ε)) (cfg : SinkCfg) (password : String)
    (e : TelEvent) (es : List TelEvent) (err : ε)
    (h : tr "POST"
      (insertUrl cfg (dedupeToken e.env.run
        (es.foldl (fun m x => min m x.env.seq) e.env.seq)
        (es.foldl (fun m x => max m x.env.seq) e.env.seq)))
      (clickHouseAuthHeaders cfg.user password) "application/x-ndjson"
      (batchBody (e :: es)) cfg.timeoutMs.toUInt32 = .error err) :
    insertBatchWithM tr cfg password (e :: es) = .ok (.error (toString err)) := by
  unfold insertBatchWithM
  rw [insertBatchM_nonempty]
  exact postReqM_err tr _ err h

theorem openWithTransportM_absent {m : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (getEnv : String → m (Option String)) (tr : TransportM m)
    (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H) :
    openWithTransportM getEnv tr mk (Json.mkObj []) = pure (.ok none) := by
  simp [openWithTransportM, openWithM_absent]

theorem openWithTransportM_some_ok {m : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (tr : TransportM m) (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H)
    (prof : Json) (cfg : SinkCfg) (pw : String)
    (h : SinkCfg.ofProfile prof = .ok (some cfg)) (hpw : pw.isEmpty = false) :
    openWithTransportM (m := m) (fun _ => pure (some pw)) tr mk prof =
      pure (.ok (some (mk cfg (insertBatchWithM tr cfg pw)))) := by
  simp [openWithTransportM, openWithM_some_ok (fun cfg pw => mk cfg (insertBatchWithM tr cfg pw)) prof cfg pw h hpw]

theorem openWithLiftM_eq {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String)) (tr : TransportM m)
    (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H) (prof : Json) :
    openWithLiftM getEnv tr mk prof = openWithTransportM (fun k => liftM (getEnv k)) tr mk prof := rfl

theorem openWithLiftM_absent {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String)) (tr : TransportM m)
    (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H) :
    openWithLiftM getEnv tr mk (Json.mkObj []) = pure (.ok none) :=
  openWithTransportM_absent (fun k => liftM (getEnv k)) tr mk

theorem openWithLiftM_ofProfile_err {m base : Type → Type} {ε : Type} {H : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [MonadLiftT base m] [ToString ε]
    (getEnv : String → base (Option String)) (tr : TransportM m)
    (mk : SinkCfg → (List TelEvent → m (Except String Unit)) → H)
    (prof : Json) (r : Refusal) (h : SinkCfg.ofProfile prof = .error r) :
    openWithLiftM getEnv tr mk prof = pure (.error r) :=
  openWithM_ofProfile_err (fun k => liftM (getEnv k)) _ prof r h

theorem openWithLiftM_some_unset {ε : Type} {H : Type} [ToString ε]
    (tr : TransportM (Except ε))
    (mk : SinkCfg → (List TelEvent → Except ε (Except String Unit)) → H)
    (prof : Json) (cfg : SinkCfg)
    (h : SinkCfg.ofProfile prof = .ok (some cfg)) :
    openWithLiftM (m := Except ε) (base := Id) (fun _ => none) tr mk prof =
      .ok (.error (.unsetEnv cfg.passwordEnv)) := by
  have hnone : (fun (_ : String) => liftM (m := Id) (n := Except ε) (none : Id (Option String))) =
      (fun _ => pure none) := by
    funext _; rfl
  rw [openWithLiftM, openWithTransportM, hnone]
  exact openWithM_some_unset _ prof cfg h

theorem openWithLiftM_some_ok {ε : Type} {H : Type} [ToString ε]
    (tr : TransportM (Except ε))
    (mk : SinkCfg → (List TelEvent → Except ε (Except String Unit)) → H)
    (prof : Json) (cfg : SinkCfg) (pw : String)
    (h : SinkCfg.ofProfile prof = .ok (some cfg)) (hpw : pw.isEmpty = false) :
    openWithLiftM (m := Except ε) (base := Id) (fun _ => some pw) tr mk prof =
      .ok (.ok (some (mk cfg (insertBatchWithM tr cfg pw)))) := by
  have hsome : (fun (_ : String) => liftM (m := Id) (n := Except ε) (some pw : Id (Option String))) =
      (fun _ => pure (some pw)) := by
    funext _; rfl
  rw [openWithLiftM, openWithTransportM, hsome]
  exact openWithM_some_ok _ prof cfg pw h hpw

-- Non-vacuity witnesses for `postReqM`, `insertBatchWithM`, and `openWithTransportM`
example : postReqM (m := Except String) (fun _ _ _ _ _ _ => .ok "")
    ⟨"http://127.0.0.1:8123/", "", "", 5000⟩ = .ok (.ok ()) :=
  postReqM_ok _ _ "" rfl

example : postReqM (m := Except String) (fun _ _ _ _ _ _ => .error "conn refused")
    ⟨"http://127.0.0.1:8123/", "", "", 5000⟩ = .ok (.error "conn refused") :=
  postReqM_err _ _ "conn refused" rfl

example : insertBatchWithM (m := Except String) (fun _ _ _ _ _ _ => .ok "")
    sampleSinkCfg "pw" [⟨TelemetryEvent.env0, .enqueued⟩] = .ok (.ok ()) :=
  insertBatchWithM_nonempty_ok _ _ "pw" ⟨TelemetryEvent.env0, .enqueued⟩ [] "" rfl

example : insertBatchWithM (m := Except String) (fun _ _ _ _ _ _ => .error "503")
    sampleSinkCfg "pw" [⟨TelemetryEvent.env0, .enqueued⟩] = .ok (.error "503") :=
  insertBatchWithM_nonempty_err _ _ "pw" ⟨TelemetryEvent.env0, .enqueued⟩ [] "503" rfl

example : openWithTransportM (m := Except String) (fun _ => pure none)
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) (Json.mkObj []) = .ok (.ok none) := rfl

example : openWithLiftM (m := Except String) (base := Id) (fun _ => none)
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) (Json.mkObj []) = .ok (.ok none) := rfl

example : openWithLiftM (m := Except String) (base := Id) (fun _ => none)
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) sampleProf =
    .ok (.error (.unsetEnv "TEL_SINK_PASSWORD")) :=
  openWithLiftM_some_unset _ _ sampleProf _ rfl

example : openWithLiftM (m := Except String) (base := Id) (fun _ => some "secret")
    (fun _ _ _ _ _ _ => .ok "") (fun cfg _ => cfg) sampleProf =
    .ok (.ok (some sampleSinkCfg)) :=
  openWithLiftM_some_ok _ _ sampleProf _ "secret" rfl rfl

/-! ## Bundled shipper ports (`ShipPorts`), cursor/drain/shipReady/loopShip orchestration & theorems -/

/-- Port record for the spool shipper (`Lung.TelemetryShip`): bundles the raw I/O primitives so the boundary in `impl/` supplies only port records and delegates every step to `LungSpec.TelemetryShip`. -/
structure ShipPorts (m : Type → Type) where
  readOpt : String → m (Option String)
  pathExists : String → m Bool
  createDirAll : String → m Unit
  chmodDir : String → m Unit
  writeFile : String → String → m Unit
  chmodFile : String → m Unit
  renameFile : String → String → m Unit
  nowMs : m Nat
  readDirNames : String → m (List String)
  getPid : m Nat
  getEnv : String → m (Option String)
  sleep : Nat → m Unit

/-- Read the per-run cursor via `ShipPorts.readOpt`. -/
def readCursorP {m : Type → Type} [Monad m] (p : ShipPorts m) (spoolDir run : String) : m Cursor :=
  readCursorM p.readOpt spoolDir run

theorem readCursorP_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (spoolDir run : String) (h : p.readOpt (cursorPath spoolDir run) = pure none) :
    readCursorP p spoolDir run = pure {} := by
  simp [readCursorP, readCursorM, h, cursorOfOpt]

theorem readCursorP_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (spoolDir run s : String) (h : p.readOpt (cursorPath spoolDir run) = pure (some s)) :
    readCursorP p spoolDir run = pure (Cursor.decode s) := by
  simp [readCursorP, readCursorM, h, cursorOfOpt]

/-- Atomically write the per-run cursor via `ShipPorts` (creates `.ship/` and `chmod`s if new, writes `.tmp`, `chmod`s, renames). -/
def writeCursorP {m : Type → Type} [Monad m] (p : ShipPorts m) (spoolDir run : String) (c : Cursor) : m Unit :=
  writeCursorM p.pathExists p.createDirAll p.chmodDir p.writeFile p.chmodFile p.renameFile spoolDir run c

theorem writeCursorP_existed {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (spoolDir run : String) (c : Cursor)
    (hex : p.pathExists (cursorDir spoolDir) = pure true) :
    writeCursorP p spoolDir run c = (do
      p.createDirAll (cursorDir spoolDir)
      p.writeFile (cursorTmpPath spoolDir run) c.encode
      p.chmodFile (cursorTmpPath spoolDir run)
      p.renameFile (cursorTmpPath spoolDir run) (cursorPath spoolDir run)) := by
  simp [writeCursorP, writeCursorM, hex]

theorem writeCursorP_new {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (spoolDir run : String) (c : Cursor)
    (hex : p.pathExists (cursorDir spoolDir) = pure false) :
    writeCursorP p spoolDir run c = (do
      p.createDirAll (cursorDir spoolDir)
      p.chmodDir (cursorDir spoolDir)
      p.writeFile (cursorTmpPath spoolDir run) c.encode
      p.chmodFile (cursorTmpPath spoolDir run)
      p.renameFile (cursorTmpPath spoolDir run) (cursorPath spoolDir run)) := by
  simp [writeCursorP, writeCursorM, hex]

/-- Drain one `<run>.jsonl` file over `ShipPorts` and a sink-post port. -/
def drainFileP {m : Type → Type} [Monad m] (p : ShipPorts m)
    (post : List TelEvent → m (Except String Unit))
    (batchRows : Nat) (spoolDir tenant inst image commit name run : String) : m ShipResult :=
  drainFileM
    (do pure ((← p.readOpt (spoolPath spoolDir name)).getD ""))
    (readCursorP p spoolDir run)
    (writeCursorP p spoolDir run)
    p.nowMs post batchRows tenant inst image commit run

theorem drainFileP_idle {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (post : List TelEvent → m (Except String Unit))
    (batchRows : Nat) (spoolDir tenant inst image commit name run : String)
    (rawOpt : Option String) (cur : Cursor) (now : Nat)
    (hRaw : p.readOpt (spoolPath spoolDir name) = pure rawOpt)
    (hCur : p.readOpt (cursorPath spoolDir run) = pure (some cur.encode))
    (hCurDec : Cursor.decode cur.encode = cur)
    (hDone : (wholeLines (rawOpt.getD "")).length ≤ cur.offset)
    (hLost : cur.lost = 0)
    (hNow : p.nowMs = pure now) :
    drainFileP p post batchRows spoolDir tenant inst image commit name run = pure .delivered := by
  have hdrop : (wholeLines (rawOpt.getD "")).drop cur.offset = [] := List.drop_eq_nil_of_le hDone
  simp [drainFileP, drainFileM, hRaw, drainFileM.loop, readCursorP, readCursorM, hCur, cursorOfOpt,
    hCurDec, hNow, planFileStep, hdrop, pendingLossEvent, hLost]

/-- One pass across every `<run>.jsonl` in `ready.spoolDir` over `ShipPorts`. -/
def shipReadyP {m : Type → Type} [Monad m] (p : ShipPorts m)
    (post : List TelEvent → m (Except String Unit))
    (prof : Json) (ready : ShipReady) : m UInt32 :=
  shipReadyM p.pathExists p.readDirNames p.getPid p.getEnv
    (fun inst image commit name run =>
      drainFileP p post ready.cfg.batchRows ready.spoolDir ready.tenant inst image commit name run)
    prof ready

theorem shipReadyP_absent {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (post : List TelEvent → m (Except String Unit))
    (prof : Json) (ready : ShipReady)
    (hAbs : p.pathExists ready.spoolDir = pure false) :
    shipReadyP p post prof ready = pure 0 := by
  simp [shipReadyP, shipReadyM, hAbs]

theorem shipReadyP_emptyDir {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : ShipPorts m) (post : List TelEvent → m (Except String Unit))
    (prof : Json) (ready : ShipReady) (pid : Nat) (img com : Option String)
    (hEx : p.pathExists ready.spoolDir = pure true)
    (hDir : p.readDirNames ready.spoolDir = pure [])
    (hPid : p.getPid = pure pid)
    (hImg : p.getEnv TelemetryLifecycle.imageVar = pure img)
    (hCom : p.getEnv TelemetryLifecycle.commitVar = pure com) :
    shipReadyP p post prof ready = pure 0 := by
  simp [shipReadyP, shipReadyM, hEx, hDir, hPid, hImg, hCom, shipPassM, spoolFilesOf]

/-- Forever daemon loop over `shipReadyP` and `ShipPorts.sleep`. -/
partial def loopShipP {m : Type → Type} [Monad m] (p : ShipPorts m)
    (post : List TelEvent → m (Except String Unit))
    (prof : Json) (ready : ShipReady) : m UInt32 :=
  loopShipM (shipReadyP p post prof ready) p.sleep ready.cfg.pollMs

/-- One pass from a parsed host profile JSON over `ShipPorts` and sink-open ports. -/
def shipOnceP {m : Type → Type} [Monad m] {R1 R2 H O : Type} (p : ShipPorts m)
    (openCh : Json → m (Except R1 (Option H)))
    (errCh : R1 → String)
    (cfgOf : H → SinkCfg)
    (postOf : H → Option O → List TelEvent → m (Except String Unit))
    (openOtlp : Json → m (Except R2 (Option O)))
    (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (prof : Json) : m UInt32 :=
  shipOnceM openCh errCh cfgOf openOtlp errOtlp eprintln
    (fun snk p' ready otlp? => shipReadyP p (postOf snk otlp?) p' ready) prof

theorem shipOnceP_off {m : Type → Type} [Monad m] {R1 R2 H O : Type} (p : ShipPorts m)
    (openCh : Json → m (Except R1 (Option H))) (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (postOf : H → Option O → List TelEvent → m (Except String Unit))
    (openOtlp : Json → m (Except R2 (Option O))) (errOtlp : R2 → String)
    (eprintln : String → m Unit) :
    shipOnceP p openCh errCh cfgOf postOf openOtlp errOtlp eprintln (Json.mkObj []) = pure 0 :=
  shipOnceM_off openCh errCh cfgOf openOtlp errOtlp eprintln _

/-- Full `lung-telemetry ship` orchestration over `ShipPorts` and sink-open/post ports. -/
def mainP {m : Type → Type} [Monad m] {R O : Type} (p : ShipPorts m)
    (args : List String)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (postOf : ShipReady → Option O → List TelEvent → m (Except String Unit)) : m UInt32 :=
  mainM args p.getEnv p.readOpt eprintln openOtlp errOtlp p.sleep
    (fun prof ready otlp? => shipReadyP p (postOf ready otlp?) prof ready)

theorem mainP_badCli {m : Type → Type} [Monad m] [LawfulMonad m] {R O : Type} (p : ShipPorts m)
    (args : List String) (r : Refusal) (h : parseCli args = .error r)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (postOf : ShipReady → Option O → List TelEvent → m (Except String Unit)) :
    mainP p args eprintln openOtlp errOtlp postOf = (do eprintln r.message; pure 2) :=
  mainM_badCli args r h p.getEnv p.readOpt eprintln openOtlp errOtlp p.sleep _

-- Non-vacuity witnesses for `readCursorP`, `writeCursorP`, `drainFileP`, `shipReadyP`, `shipOnceP`, and `mainP`.
private def witnessShipPorts : ShipPorts (StateT (List String) Id) where
  readOpt := fun path => do modify (· ++ [s!"read:{path}"]); pure none
  pathExists := fun _ => pure false
  createDirAll := fun d => modify (· ++ [s!"mkdir:{d}"])
  chmodDir := fun d => modify (· ++ [s!"chmodDir:{d}"])
  writeFile := fun path _ => modify (· ++ [s!"write:{path}"])
  chmodFile := fun path => modify (· ++ [s!"chmodFile:{path}"])
  renameFile := fun a b => modify (· ++ [s!"rename:{a}->{b}"])
  nowMs := pure 1000
  readDirNames := fun _ => pure []
  getPid := pure 42
  getEnv := fun _ => pure none
  sleep := fun _ => pure ()

#guard
  (Id.run (StateT.run (readCursorP witnessShipPorts "/sp" "r0") [])) ==
    ({}, ["read:/sp/.ship/r0.cursor"])

#guard
  (Id.run (StateT.run (writeCursorP witnessShipPorts "/sp" "r0" {}) [])) ==
    ((), ["mkdir:/sp/.ship", "chmodDir:/sp/.ship", "write:/sp/.ship/r0.cursor.tmp",
          "chmodFile:/sp/.ship/r0.cursor.tmp", "rename:/sp/.ship/r0.cursor.tmp->/sp/.ship/r0.cursor"])

#guard
  (Id.run (StateT.run (drainFileP witnessShipPorts (fun _ => pure (.ok ())) 10 "/sp" "t0" "i0" "" "" "r0.jsonl" "r0") [])) ==
    (.delivered, ["read:/sp/r0.jsonl", "read:/sp/.ship/r0.cursor"])

#guard
  (Id.run (StateT.run (shipReadyP witnessShipPorts (fun _ => pure (.ok ())) (Json.mkObj [])
    { spoolDir := "/sp", tenant := "t0", cfg := sampleSinkCfg, password := "pw", once := true }) [])) ==
    (0, [])

#guard
  (Id.run (StateT.run (shipOnceP (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit) witnessShipPorts
    (fun _ => pure (.ok none)) id id (fun _ _ _ => pure (.ok ())) (fun _ => pure (.ok none)) id
    (fun s => modify (· ++ [s!"err:{s}"])) (Json.mkObj [])) [])) ==
    (0, [])

#guard
  (Id.run (StateT.run (mainP (R := String) (O := Unit) witnessShipPorts ["bogus"]
    (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok none)) id (fun _ _ _ => pure (.ok ())) ) [])) ==
    (2, [s!"err:{Refusal.usage.message}"])

/-! ## Raw I/O hooks & sink-posting adapters (`ShipIOHooks`, `portsOfHooks`, `postToSinksWith`) -/

/-- Raw I/O effect callbacks used to construct a `ShipPorts m` without adapter glue in `impl/`. -/
structure ShipIOHooks (m : Type → Type) where
  readOpt : String → m (Option String)
  pathExists : String → m Bool
  createDirAll : String → m Unit
  setAccessRights : String → IO.FileRight → m Unit
  writeFile : String → String → m Unit
  renameFile : String → String → m Unit
  nowTimestamp : m Std.Time.Timestamp
  readDirNames : String → m (List String)
  getPid : m UInt32
  getEnv : String → m (Option String)
  sleep : UInt32 → m Unit

/-- Owner-only `rwx` rights for the `.ship/` cursor directory. -/
def shipDirRights : IO.FileRight := { user := { read := true, write := true, execution := true } }

/-- Owner-only `rw` rights for a `.cursor` file. -/
def shipFileRights : IO.FileRight := { user := { read := true, write := true } }

/-- Assemble a `ShipPorts m` from `ShipIOHooks`, converting `Timestamp`, `UInt32` PID/sleep, and `IO.FileRight`. -/
def portsOfHooks {m : Type → Type} [Functor m] (h : ShipIOHooks m) : ShipPorts m where
  readOpt := h.readOpt
  pathExists := h.pathExists
  createDirAll := h.createDirAll
  chmodDir := fun dir => h.setAccessRights dir shipDirRights
  writeFile := h.writeFile
  chmodFile := fun tmp => h.setAccessRights tmp shipFileRights
  renameFile := h.renameFile
  nowMs := (fun t => t.toMillisecondsSinceUnixEpoch.val.toNat) <$> h.nowTimestamp
  readDirNames := h.readDirNames
  getPid := UInt32.toNat <$> h.getPid
  getEnv := h.getEnv
  sleep := fun w => h.sleep w.toUInt32

theorem portsOfHooks_chmodDir {m : Type → Type} [Functor m] (h : ShipIOHooks m) (dir : String) :
    (portsOfHooks h).chmodDir dir = h.setAccessRights dir shipDirRights := rfl

theorem portsOfHooks_chmodFile {m : Type → Type} [Functor m] (h : ShipIOHooks m) (tmp : String) :
    (portsOfHooks h).chmodFile tmp = h.setAccessRights tmp shipFileRights := rfl

theorem portsOfHooks_sleep {m : Type → Type} [Functor m] (h : ShipIOHooks m) (w : Nat) :
    (portsOfHooks h).sleep w = h.sleep w.toUInt32 := rfl

theorem portsOfHooks_getPid {m : Type → Type} [Functor m] (h : ShipIOHooks m) :
    (portsOfHooks h).getPid = UInt32.toNat <$> h.getPid := rfl

theorem portsOfHooks_nowMs {m : Type → Type} [Functor m] (h : ShipIOHooks m) :
    (portsOfHooks h).nowMs = (fun t => t.toMillisecondsSinceUnixEpoch.val.toNat) <$> h.nowTimestamp := rfl

/-- Adapter over `postToSinksM` taking abstract sink handles and their batch-post functions. -/
def postToSinksWith {m : Type → Type} [Monad m] {H O : Type}
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (otlp? : Option O) (evs : List TelEvent) : m (Except String Unit) :=
  postToSinksM (insertH snk) (otlp?.map exportO) evs

theorem postToSinksWith_none_ok {m : Type → Type} [Monad m] [LawfulMonad m] {H O : Type}
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (evs : List TelEvent) :
    postToSinksWith (fun _ _ => pure (.ok ())) exportO snk (none : Option O) evs = pure (.ok ()) := by
  simp [postToSinksWith, postToSinksM]

theorem postToSinksWith_err {m : Type → Type} [Monad m] [LawfulMonad m] {H O : Type}
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (otlp? : Option O) (evs : List TelEvent) (e : String) :
    postToSinksWith (fun _ _ => pure (.error e)) exportO snk otlp? evs = pure (.error e) := by
  simp [postToSinksWith, postToSinksM]

theorem postToSinksWith_some_ok {m : Type → Type} [Monad m] [LawfulMonad m] {H O : Type}
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (o : O) (evs : List TelEvent) :
    postToSinksWith (fun _ _ => pure (.ok ())) exportO snk (some o) evs = exportO o evs := by
  simp [postToSinksWith, postToSinksM]

/-- One pass from a parsed host profile JSON using `ShipIOHooks` and sink-handle adapters. -/
def shipOnceHooks {m : Type → Type} [Monad m] {R1 R2 H O : Type}
    (h : ShipIOHooks m)
    (openCh : Json → m (Except R1 (Option H)))
    (errCh : R1 → String)
    (cfgOf : H → SinkCfg)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (openOtlp : Json → m (Except R2 (Option O)))
    (errOtlp : R2 → String)
    (eprintln : String → m Unit)
    (prof : Json) : m UInt32 :=
  shipOnceP (portsOfHooks h) openCh errCh cfgOf
    (postToSinksWith insertH exportO) openOtlp errOtlp eprintln prof

theorem shipOnceHooks_off {m : Type → Type} [Monad m] {R1 R2 H O : Type}
    (h : ShipIOHooks m)
    (openCh : Json → m (Except R1 (Option H))) (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (openOtlp : Json → m (Except R2 (Option O))) (errOtlp : R2 → String)
    (eprintln : String → m Unit) :
    shipOnceHooks h openCh errCh cfgOf insertH exportO openOtlp errOtlp eprintln (Json.mkObj []) = pure 0 :=
  shipOnceP_off (portsOfHooks h) openCh errCh cfgOf (postToSinksWith insertH exportO) openOtlp errOtlp eprintln

/-- Full `lung-telemetry ship` orchestration using `ShipIOHooks` and sink-handle adapters. -/
def mainHooks {m : Type → Type} [Monad m] {R H O : Type}
    (h : ShipIOHooks m)
    (args : List String)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (mkH : SinkCfg → String → H)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit)) : m UInt32 :=
  mainP (portsOfHooks h) args eprintln openOtlp errOtlp
    (fun ready otlp? => postToSinksWith insertH exportO (mkH ready.cfg ready.password) otlp?)

theorem mainHooks_badCli {m : Type → Type} [Monad m] [LawfulMonad m] {R H O : Type}
    (h : ShipIOHooks m) (args : List String) (r : Refusal) (hCli : parseCli args = .error r)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O)))
    (errOtlp : R → String)
    (mkH : SinkCfg → String → H)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit)) :
    mainHooks h args eprintln openOtlp errOtlp mkH insertH exportO = (do eprintln r.message; pure 2) :=
  mainP_badCli (portsOfHooks h) args r hCli eprintln openOtlp errOtlp _

-- Non-vacuity witnesses for `portsOfHooks`, `postToSinksWith`, `shipOnceHooks`, and `mainHooks`.
private def witnessShipIOHooks : ShipIOHooks (StateT (List String) Id) where
  readOpt := fun path => do modify (· ++ [s!"read:{path}"]); pure none
  pathExists := fun _ => pure false
  createDirAll := fun d => modify (· ++ [s!"mkdir:{d}"])
  setAccessRights := fun path _ => modify (· ++ [s!"chmod:{path}"])
  writeFile := fun path _ => modify (· ++ [s!"write:{path}"])
  renameFile := fun a b => modify (· ++ [s!"rename:{a}->{b}"])
  nowTimestamp := pure (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 1000)
  readDirNames := fun _ => pure []
  getPid := pure 42
  getEnv := fun _ => pure none
  sleep := fun w => modify (· ++ [s!"sleep:{w}"])

#guard
  (Id.run (StateT.run (writeCursorP (portsOfHooks witnessShipIOHooks) "/sp" "r0" {}) [])) ==
    ((), ["mkdir:/sp/.ship", "chmod:/sp/.ship", "write:/sp/.ship/r0.cursor.tmp",
          "chmod:/sp/.ship/r0.cursor.tmp", "rename:/sp/.ship/r0.cursor.tmp->/sp/.ship/r0.cursor"])

#guard
  (Id.run (StateT.run (postToSinksWith (H := Unit) (O := Unit)
    (fun _ _ => do modify (· ++ ["ch"]); pure (.ok ()))
    (fun _ _ => do modify (· ++ ["otlp"]); pure (.ok ()))
    () (some ()) []) [])) ==
    (.ok (), ["ch", "otlp"])

#guard
  (Id.run (StateT.run (shipOnceHooks (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit) witnessShipIOHooks
    (fun _ => pure (.ok none)) id id (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ()))
    (fun _ => pure (.ok none)) id (fun s => modify (· ++ [s!"err:{s}"])) (Json.mkObj [])) [])) ==
    (0, [])

#guard
  (Id.run (StateT.run (mainHooks (R := String) (H := SinkCfg) (O := Unit) witnessShipIOHooks ["bogus"]
    (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok none)) id
    (fun c _ => c) (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ()))) [])) ==
    (2, [s!"err:{Refusal.usage.message}"])

/-! ## Raw filesystem/process hook wrappers (`readOptM`, `readDirNamesM`, `mkShipIOHooks`) -/

/-- Read a file optionally, returning `none` if `readFile` throws. -/
def readOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String) (p : String) : m (Option String) :=
  try pure (some (← readFile p)) catch _ => pure none

theorem readOptM_ok {ε : Type} (readFile : System.FilePath → Except ε String)
    (p s : String) (h : readFile p = .ok s) :
    readOptM readFile p = .ok (some s) := by
  simp [readOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

theorem readOptM_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (p : String) (e : ε) (h : readFile p = .error e) :
    readOptM readFile p = .ok none := by
  simp [readOptM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- Read a directory's entry file names via `readDir`. -/
def readDirNamesM {m : Type → Type} [Functor m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry)) (d : String) : m (List String) :=
  (fun entries => entries.toList.map (·.fileName)) <$> readDir d

theorem readDirNamesM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry)) (d : String)
    (entries : Array IO.FS.DirEntry) (h : readDir d = pure entries) :
    readDirNamesM readDir d = pure (entries.toList.map (·.fileName)) := by
  simp [readDirNamesM, h]

/-- Build a `ShipIOHooks m` from raw `System.FilePath` / `base` primitives without wrapper lambdas in `impl/`. -/
def mkShipIOHooks {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (readFile : System.FilePath → m String)
    (pathExists : System.FilePath → base Bool)
    (createDirAll : System.FilePath → m Unit)
    (setAccessRights : System.FilePath → IO.FileRight → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (renameFile : System.FilePath → System.FilePath → m Unit)
    (nowTimestamp : m Std.Time.Timestamp)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (getPid : base UInt32)
    (getEnv : String → base (Option String))
    (sleep : UInt32 → base Unit) : ShipIOHooks m where
  readOpt := readOptM readFile
  pathExists := fun p => liftM (pathExists p)
  createDirAll := fun d => createDirAll d
  setAccessRights := fun p r => setAccessRights p r
  writeFile := fun p s => writeFile p s
  renameFile := fun a b => renameFile a b
  nowTimestamp := nowTimestamp
  readDirNames := readDirNamesM readDir
  getPid := liftM getPid
  getEnv := fun k => liftM (getEnv k)
  sleep := fun w => liftM (sleep w)

theorem mkShipIOHooks_readOpt {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (readFile : System.FilePath → m String) (pathExists : System.FilePath → base Bool)
    (createDirAll : System.FilePath → m Unit) (setAccessRights : System.FilePath → IO.FileRight → m Unit)
    (writeFile : System.FilePath → String → m Unit) (renameFile : System.FilePath → System.FilePath → m Unit)
    (nowTimestamp : m Std.Time.Timestamp) (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (getPid : base UInt32) (getEnv : String → base (Option String)) (sleep : UInt32 → base Unit) :
    (mkShipIOHooks readFile pathExists createDirAll setAccessRights writeFile renameFile nowTimestamp readDir getPid getEnv sleep).readOpt =
      readOptM readFile := rfl

theorem mkShipIOHooks_readDirNames {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (readFile : System.FilePath → m String) (pathExists : System.FilePath → base Bool)
    (createDirAll : System.FilePath → m Unit) (setAccessRights : System.FilePath → IO.FileRight → m Unit)
    (writeFile : System.FilePath → String → m Unit) (renameFile : System.FilePath → System.FilePath → m Unit)
    (nowTimestamp : m Std.Time.Timestamp) (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (getPid : base UInt32) (getEnv : String → base (Option String)) (sleep : UInt32 → base Unit) :
    (mkShipIOHooks readFile pathExists createDirAll setAccessRights writeFile renameFile nowTimestamp readDir getPid getEnv sleep).readDirNames =
      readDirNamesM readDir := rfl

-- Non-vacuity witnesses for `readOptM`, `readDirNamesM`, and `mkShipIOHooks`.
example : readOptM (fun _ => (Except.ok "42" : Except String String)) "/p" = .ok (some "42") :=
  readOptM_ok _ "/p" "42" rfl

example : readOptM (fun _ => (Except.error "enoent" : Except String String)) "/p" = .ok none :=
  readOptM_err _ "/p" "enoent" rfl

example : readDirNamesM (m := Id) (fun _ => (#[{ root := ".", fileName := "a.jsonl" }] : Array IO.FS.DirEntry)) "/sp" = ["a.jsonl"] := rfl

example :
    (mkShipIOHooks (m := Except String) (base := Id)
      (fun _ => .ok "ok") (fun _ => false) (fun _ => .ok ()) (fun _ _ => .ok ())
      (fun _ _ => .ok ()) (fun _ _ => .ok ())
      (.ok (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 1000))
      (fun _ => .ok #[]) 42 (fun _ => none) (fun _ => ())).readOpt "/p" = .ok (some "ok") := rfl

/-! ## Sink-dispatch wrappers (`drainFileS`, `shipReadyS`, `shipOnceS`, `loopShipS`, `mainS`) -/

/-- Drain all currently available complete slices of one `<run>.jsonl` file over `ShipIOHooks` and sink callbacks. -/
def drainFileS {m : Type → Type} [Monad m] {H O : Type}
    (h : ShipIOHooks m)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (cfgOf : H → SinkCfg)
    (snk : H) (spoolDir tenant inst image commit name run : String)
    (otlp? : Option O := none) : m ShipResult :=
  drainFileP (portsOfHooks h) (postToSinksWith insertH exportO snk otlp?)
    (cfgOf snk).batchRows spoolDir tenant inst image commit name run

/-- One pass across every `<run>.jsonl` in `ready.spoolDir` over `ShipIOHooks` and sink callbacks. -/
def shipReadyS {m : Type → Type} [Monad m] {H O : Type}
    (h : ShipIOHooks m)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (prof : Json) (ready : ShipReady)
    (otlp? : Option O := none) : m UInt32 :=
  shipReadyP (portsOfHooks h) (postToSinksWith insertH exportO snk otlp?) prof ready

/-- One pass from a parsed host profile JSON over `ShipIOHooks` and sink callbacks. -/
def shipOnceS {m : Type → Type} [Monad m] {R1 R2 H O : Type}
    (h : ShipIOHooks m)
    (openCh : Json → m (Except R1 (Option H))) (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (openOtlp : Json → m (Except R2 (Option O))) (errOtlp : R2 → String)
    (eprintln : String → m Unit) (prof : Json) : m UInt32 :=
  shipOnceHooks h openCh errCh cfgOf insertH exportO openOtlp errOtlp eprintln prof

/-- Forever daemon loop over `ShipIOHooks` and sink callbacks. -/
partial def loopShipS {m : Type → Type} [Monad m] {H O : Type}
    (h : ShipIOHooks m)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (prof : Json) (ready : ShipReady)
    (otlp? : Option O := none) : m UInt32 :=
  loopShipP (portsOfHooks h) (postToSinksWith insertH exportO snk otlp?) prof ready

/-- Full `lung-telemetry ship` orchestration over `ShipIOHooks` and sink callbacks, taking `args` last for point-free boundary wiring. -/
def mainS {m : Type → Type} [Monad m] {R H O : Type}
    (h : ShipIOHooks m)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O))) (errOtlp : R → String)
    (mkH : SinkCfg → String → H)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (args : List String) : m UInt32 :=
  mainHooks h args eprintln openOtlp errOtlp mkH insertH exportO

theorem drainFileS_idle {m : Type → Type} [Monad m] [LawfulMonad m] {H O : Type}
    (h : ShipIOHooks m)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (cfgOf : H → SinkCfg)
    (snk : H) (spoolDir tenant inst image commit name run : String) (otlp? : Option O)
    (rawOpt : Option String) (cur : Cursor) (nowTs : Std.Time.Timestamp)
    (hRaw : h.readOpt (spoolPath spoolDir name) = pure rawOpt)
    (hCur : h.readOpt (cursorPath spoolDir run) = pure (some cur.encode))
    (hCurDec : Cursor.decode cur.encode = cur)
    (hDone : (wholeLines (rawOpt.getD "")).length ≤ cur.offset)
    (hLost : cur.lost = 0)
    (hNow : h.nowTimestamp = pure nowTs) :
    drainFileS h insertH exportO cfgOf snk spoolDir tenant inst image commit name run otlp? = pure .delivered :=
  drainFileP_idle (portsOfHooks h) (postToSinksWith insertH exportO snk otlp?)
    (cfgOf snk).batchRows spoolDir tenant inst image commit name run rawOpt cur
    nowTs.toMillisecondsSinceUnixEpoch.val.toNat hRaw hCur hCurDec hDone hLost (by simp [portsOfHooks, hNow])

theorem shipReadyS_absent {m : Type → Type} [Monad m] [LawfulMonad m] {H O : Type}
    (h : ShipIOHooks m)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (snk : H) (prof : Json) (ready : ShipReady) (otlp? : Option O)
    (hAbs : h.pathExists ready.spoolDir = pure false) :
    shipReadyS h insertH exportO snk prof ready otlp? = pure 0 :=
  shipReadyP_absent (portsOfHooks h) (postToSinksWith insertH exportO snk otlp?) prof ready hAbs

theorem shipOnceS_off {m : Type → Type} [Monad m] {R1 R2 H O : Type}
    (h : ShipIOHooks m)
    (openCh : Json → m (Except R1 (Option H))) (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (openOtlp : Json → m (Except R2 (Option O))) (errOtlp : R2 → String)
    (eprintln : String → m Unit) :
    shipOnceS h openCh errCh cfgOf insertH exportO openOtlp errOtlp eprintln (Json.mkObj []) = pure 0 :=
  shipOnceHooks_off h openCh errCh cfgOf insertH exportO openOtlp errOtlp eprintln

theorem mainS_badCli {m : Type → Type} [Monad m] [LawfulMonad m] {R H O : Type}
    (h : ShipIOHooks m)
    (eprintln : String → m Unit)
    (openOtlp : Json → m (Except R (Option O))) (errOtlp : R → String)
    (mkH : SinkCfg → String → H)
    (insertH : H → List TelEvent → m (Except String Unit))
    (exportO : O → List TelEvent → m (Except String Unit))
    (args : List String) (r : Refusal) (hCli : parseCli args = .error r) :
    mainS h eprintln openOtlp errOtlp mkH insertH exportO args = (do eprintln r.message; pure 2) :=
  mainHooks_badCli h args r hCli eprintln openOtlp errOtlp mkH insertH exportO

/-! ## Concrete `IO` hook bundle (`ioShipHooks`) and `IO` sink-dispatch entrypoints -/

/-- Concrete `IO` binding of `ShipIOHooks` over `IO.FS`, `System.FilePath`, `Std.Time.Timestamp.now`, `IO.Process.getPID`, `IO.getEnv`, and `IO.sleep`. -/
def ioShipHooks : ShipIOHooks IO :=
  mkShipIOHooks IO.FS.readFile System.FilePath.pathExists IO.FS.createDirAll
    IO.setAccessRights IO.FS.writeFile IO.FS.rename Std.Time.Timestamp.now
    System.FilePath.readDir IO.Process.getPID IO.getEnv IO.sleep

theorem ioShipHooks_eq :
    ioShipHooks = mkShipIOHooks IO.FS.readFile System.FilePath.pathExists IO.FS.createDirAll
      IO.setAccessRights IO.FS.writeFile IO.FS.rename Std.Time.Timestamp.now
      System.FilePath.readDir IO.Process.getPID IO.getEnv IO.sleep := rfl

theorem ioShipHooks_readOpt :
    ioShipHooks.readOpt = readOptM IO.FS.readFile := rfl

theorem ioShipHooks_readDirNames :
    ioShipHooks.readDirNames = readDirNamesM System.FilePath.readDir := rfl

theorem ioShipHooks_chmodDir (dir : String) :
    (portsOfHooks ioShipHooks).chmodDir dir = IO.setAccessRights dir shipDirRights := rfl

theorem ioShipHooks_chmodFile (tmp : String) :
    (portsOfHooks ioShipHooks).chmodFile tmp = IO.setAccessRights tmp shipFileRights := rfl

theorem ioShipHooks_sleep (w : Nat) :
    (portsOfHooks ioShipHooks).sleep w = IO.sleep w.toUInt32 := rfl

/-- Drain all currently available complete slices of one `<run>.jsonl` file in `IO` using `ioShipHooks`. -/
def ioDrainFile {H O : Type}
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (cfgOf : H → SinkCfg)
    (snk : H) (spoolDir tenant inst image commit name run : String)
    (otlp? : Option O := none) : IO ShipResult :=
  drainFileS ioShipHooks insertH exportO cfgOf snk spoolDir tenant inst image commit name run otlp?

/-- One pass across every `<run>.jsonl` in `ready.spoolDir` in `IO` using `ioShipHooks`. -/
def ioShipReady {H O : Type}
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (snk : H) (prof : Json) (ready : ShipReady)
    (otlp? : Option O := none) : IO UInt32 :=
  shipReadyS ioShipHooks insertH exportO snk prof ready otlp?

/-- One pass from a parsed host profile JSON in `IO` using `ioShipHooks`. -/
def ioShipOnce {R1 R2 H O : Type}
    (openCh : Json → IO (Except R1 (Option H))) (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (openOtlp : Json → IO (Except R2 (Option O))) (errOtlp : R2 → String)
    (prof : Json) : IO UInt32 :=
  shipOnceS ioShipHooks openCh errCh cfgOf insertH exportO openOtlp errOtlp IO.eprintln prof

/-- Forever daemon loop in `IO` using `ioShipHooks`. -/
partial def ioLoopShip {H O : Type}
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (snk : H) (prof : Json) (ready : ShipReady)
    (otlp? : Option O := none) : IO UInt32 :=
  loopShipS ioShipHooks insertH exportO snk prof ready otlp?

/-- Full `lung-telemetry ship` orchestration in `IO` using `ioShipHooks`. -/
def ioMain {R H O : Type}
    (openOtlp : Json → IO (Except R (Option O))) (errOtlp : R → String)
    (mkH : SinkCfg → String → H)
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (args : List String) : IO UInt32 :=
  mainS ioShipHooks IO.eprintln openOtlp errOtlp mkH insertH exportO args

theorem ioDrainFile_eq {H O : Type}
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (cfgOf : H → SinkCfg)
    (snk : H) (spoolDir tenant inst image commit name run : String) (otlp? : Option O) :
    ioDrainFile insertH exportO cfgOf snk spoolDir tenant inst image commit name run otlp? =
      drainFileS ioShipHooks insertH exportO cfgOf snk spoolDir tenant inst image commit name run otlp? := rfl

theorem ioShipReady_eq {H O : Type}
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (snk : H) (prof : Json) (ready : ShipReady) (otlp? : Option O) :
    ioShipReady insertH exportO snk prof ready otlp? =
      shipReadyS ioShipHooks insertH exportO snk prof ready otlp? := rfl

theorem ioShipOnce_off {R1 R2 H O : Type}
    (openCh : Json → IO (Except R1 (Option H))) (errCh : R1 → String) (cfgOf : H → SinkCfg)
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (openOtlp : Json → IO (Except R2 (Option O))) (errOtlp : R2 → String) :
    ioShipOnce openCh errCh cfgOf insertH exportO openOtlp errOtlp (Json.mkObj []) = pure 0 :=
  shipOnceS_off ioShipHooks openCh errCh cfgOf insertH exportO openOtlp errOtlp IO.eprintln

theorem ioMain_badCli {R H O : Type}
    (openOtlp : Json → IO (Except R (Option O))) (errOtlp : R → String)
    (mkH : SinkCfg → String → H)
    (insertH : H → List TelEvent → IO (Except String Unit))
    (exportO : O → List TelEvent → IO (Except String Unit))
    (args : List String) (r : Refusal) (hCli : parseCli args = .error r) :
    ioMain openOtlp errOtlp mkH insertH exportO args = (do IO.eprintln r.message; pure 2) := by
  simp [ioMain, mainS, mainHooks, mainP, mainM, bootM, hCli, runBootM]
  rfl

-- Non-vacuity witnesses for `drainFileS`, `shipReadyS`, `shipOnceS`, `mainS`, `ioShipHooks`, and `io*`.
#guard
  (Id.run (StateT.run (drainFileS (O := Unit) witnessShipIOHooks
    (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ())) id
    sampleSinkCfg "/sp" "t0" "i0" "" "" "r0.jsonl" "r0") [])) ==
    (.delivered, ["read:/sp/r0.jsonl", "read:/sp/.ship/r0.cursor"])

#guard
  (Id.run (StateT.run (shipReadyS (H := SinkCfg) (O := Unit) witnessShipIOHooks
    (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ()))
    sampleSinkCfg (Json.mkObj [])
    { spoolDir := "/sp", tenant := "t0", cfg := sampleSinkCfg, password := "pw", once := true }) [])) ==
    (0, [])

#guard
  (Id.run (StateT.run (shipOnceS (R1 := String) (R2 := String) (H := SinkCfg) (O := Unit) witnessShipIOHooks
    (fun _ => pure (.ok none)) id id (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ()))
    (fun _ => pure (.ok none)) id (fun s => modify (· ++ [s!"err:{s}"])) (Json.mkObj [])) [])) ==
    (0, [])

#guard
  (Id.run (StateT.run (mainS (R := String) (H := SinkCfg) (O := Unit) witnessShipIOHooks
    (fun s => modify (· ++ [s!"err:{s}"])) (fun _ => pure (.ok none)) id
    (fun c _ => c) (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ())) ["bogus"]) [])) ==
    (2, [s!"err:{Refusal.usage.message}"])

example : ioShipHooks.readOpt = readOptM IO.FS.readFile ∧
    ioShipHooks.readDirNames = readDirNamesM System.FilePath.readDir :=
  ⟨rfl, rfl⟩

example : ioMain (R := String) (H := SinkCfg) (O := Unit)
    (fun _ => pure (.ok none)) id (fun c _ => c)
    (fun _ _ => pure (.ok ())) (fun _ _ => pure (.ok ())) [] =
    (do IO.eprintln Refusal.usage.message; pure 2) :=
  ioMain_badCli _ _ _ _ _ [] .usage rfl

end LungSpec.TelemetryShip
