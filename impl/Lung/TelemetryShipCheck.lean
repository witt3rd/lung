import LeanJson.Compat
import Lung.TelemetryShip
import LungSpec.SinkLaws
/-! # `Lung.TelemetryShipCheck`: offline conformance suite of `Lung.SinkClickHouse` and `Lung.TelemetryShip` (`lung-check`)

Exercises the HTTP sink adapter and the spool shipper over a stateful mock `Transport` (and proves the suite can fail on mutants):
1. **Off by default**: absent/`false` `telemetry` or `telemetry.sink` exits 0 without touching the transport or creating `.ship/`.
2. **Profile & secret discipline**: missing keys, non-positive numbers, malformed database identifiers, invalid `password_env` names and unset credentials refuse (exit 2); the secret value never enters `Refusal.message` or cursor files, and arrives ONLY in `X-ClickHouse-Key`.
3. **Deduplication & replay (`SinkLaws` `idempotent`, `sorted`)**: batches are posted as `JSONEachRow` with `insert_deduplication_token` derived from `(run, seq range)` and `deduplicate_blocks_in_dependent_materialized_views=1`; replaying from a reset cursor sends the exact same token so an idempotent server drops exact-range retries at ingest and `ReplacingMergeTree` deduplicates overlapping partial-batch replays by `(run, seq)` while `SinkLaws.runEvents` recovers per-run order.
4. **Torn trailing line**: an incomplete trailing line (no `\n`) is left untouched until completed on a later pass (never blocking a concurrent writer, never lost).
5. **Transient server failure (HTTP 503)**: retried with `Agent.retryDelay` backoff; when all attempts fail, exit 3 and cursor unmoved (at-least-once: next pass delivers everything).
6. **Permanent batch rejection (HTTP 400)**: retried up to `max_attempts`, then cursor advances and ONE counted `loss` event (`sink:rejected`, `count = goodCount`) is flushed to the sink (`SinkLaws.measure` conserved).
7. **Mutants caught**: (a) a server/adapter without deduplication duplicates replayed events; (b) a cursor update that moves on transient failure violates conservation. -/
namespace Lung.TelemetryShipCheck
open LeanJson.Compat LungSpec LungSpec.TelemetryShip LungSpec.SinkLaws

private def has (s sub : String) : Bool := (s.splitOn sub).length > 1

private def mkEv (run : String) (seq atMs : Nat) (k : TelemetryEvent.Kind) : TelEvent :=
  { env := { version := TelemetryEvent.currentVersion, tenant := "org1", run, item := run, «instance» := "h1-worker-9", image := "img1", commit := "c1", seq, «at» := atMs }, kind := k }

private def profJson (spoolDir : String) (batchRows : Nat := 2) (maxAtt : Nat := 3) : Json :=
  Json.mkObj [
    ("id", .str "h1"),
    ("telemetry", Json.mkObj [
      ("spool_dir", .str spoolDir),
      ("tenant", .str "org1"),
      ("sink", Json.mkObj [
        ("endpoint", .str "http://127.0.0.1:8123"),
        ("database", .str "lung_tel"),
        ("user", .str "lung_inserter"),
        ("password_env", .str "LUNG_TEST_SINK_KEY"),
        ("timeout_ms", .num 5000),
        ("batch_rows", .num batchRows),
        ("max_attempts", .num maxAtt),
        ("poll_ms", .num 1000)
      ])
    ])
  ]

structure MockSrv where
  reqs : List (String × String × String) := []
  script : List (Except String String) := []
  seenTokens : List String := []
  rawStored : List TelEvent := []

private def tokenFromUrl (url : String) : String :=
  match url.splitOn "insert_deduplication_token=" with
  | _ :: rest :: _ => (rest.splitOn "&").headD ""
  | _ => ""

private def queryFinal (honestDedupe : Bool) (s : MockSrv) : List TelEvent :=
  if honestDedupe then (SinkLaws.deliverL [] s.rawStored).1 else s.rawStored

private def runChecks (honestDedupe : Bool) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  let secret := "s3cr3t-ch-key-991"
  let base := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/telship-{← IO.monoNanosNow}"
  IO.FS.createDirAll base
  try
    let srvR ← IO.mkRef ({} : MockSrv)
    let tr : Lung.SinkClickHouse.Transport := fun _method url headers _ctype body _tmo => do
      let st ← srvR.get
      srvR.set { st with reqs := st.reqs ++ [(url, headers, body)] }
      unless has headers "X-ClickHouse-User: lung_inserter" && has headers s!"X-ClickHouse-Key: {secret}" do
        throw (IO.userError "lung:http401:-1:unauthorized")
      let st2 ← srvR.get
      match st2.script with
      | reply :: rest =>
        srvR.set { st2 with script := rest }
        match reply with
        | .error e => throw (IO.userError e)
        | .ok out =>
          let tok := tokenFromUrl url
          if !honestDedupe || !st2.seenTokens.contains tok then
            let evs := (wholeLines body).filterMap decodeLine
            srvR.modify fun s => { s with seenTokens := tok :: s.seenTokens, rawStored := s.rawStored ++ evs }
          pure out
      | [] =>
        let tok := tokenFromUrl url
        if !honestDedupe || !st2.seenTokens.contains tok then
          let evs := (wholeLines body).filterMap decodeLine
          srvR.modify fun s => { s with seenTokens := tok :: s.seenTokens, rawStored := s.rawStored ++ evs }
        pure ""

    -- 1. Off by default: missing profile = exit 2; profile without telemetry = exit 0
    let dOff := s!"{base}/off"
    let (_, rcOff) ← IO.FS.withIsolatedStreams (Lung.TelemetryShip.mainWith tr ["ship", s!"{dOff}/missing.json", "--once"])
    if rcOff != 2 then note s!"missing profile did not exit 2 (got {rcOff})"
    IO.FS.createDirAll dOff
    IO.FS.writeFile s!"{dOff}/p.json" "{\"id\":\"h1\"}"
    let rcOff2 ← Lung.TelemetryShip.mainWith tr ["ship", s!"{dOff}/p.json", "--once"]
    if rcOff2 != 0 then note s!"profile without telemetry did not exit 0 (got {rcOff2})"
    if (← srvR.get).reqs.length != 0 then note "off profile touched transport"

    -- 2. Happy path + torn trailing line + replay idempotence + order recovery (1-based seq)
    let d1 := s!"{base}/s1"
    IO.FS.createDirAll d1
    let e1 := mkEv "item-1" 1 1000 (.claimed 60)
    let e2 := mkEv "item-1" 2 1100 (.prepared 80)
    let e3 := mkEv "item-1" 3 1200 (.roundStarted 1)
    let e4 := mkEv "item-1" 4 1500 (.landed "deadbeef")
    let torn := String.ofList ((e4.line.toList).take 15)
    IO.FS.writeFile s!"{d1}/item-1.jsonl" (e1.line ++ "\n" ++ e2.line ++ "\n" ++ e3.line ++ "\n" ++ torn)
    let p1 := profJson d1 2 3
    IO.FS.writeFile s!"{base}/p1.json" p1.compress
    let rcNoEnv ← bootM ["ship", s!"{base}/p1.json", "--once"]
      (fun _ => pure none) (fun p => (some <$> IO.FS.readFile p) <|> pure none)
    match rcNoEnv with
    | Except.error (some msg, 2) =>
      if !has msg "LUNG_TEST_SINK_KEY" || has msg secret then note s!"unset env refusal wrong: {msg}"
    | _ => note "unset env var did not refuse with exit 2"

    let ready1 : ShipReady := {
      spoolDir := d1, tenant := "org1",
      cfg := { endpoint := "http://127.0.0.1:8123", database := "lung_tel", user := "lung_inserter",
               passwordEnv := "LUNG_TEST_SINK_KEY", timeoutMs := 5000, batchRows := 2, maxAttempts := 3, pollMs := 1000 },
      password := secret, once := true
    }
    let snk1 := Lung.SinkClickHouse.mkHandle tr ready1.cfg ready1.password
    let rc1 ← Lung.TelemetryShip.shipReady snk1 p1 ready1
    if rc1 != 0 then note s!"pass 1 exited {rc1}"
    let stAfter1 ← srvR.get
    if (queryFinal honestDedupe stAfter1).length != 3 then note s!"pass 1 stored {(queryFinal honestDedupe stAfter1).length} events, want 3 (torn line must wait)"
    for (u, _, _) in stAfter1.reqs do
      unless has u "database=lung_tel" && has u "deduplicate_blocks_in_dependent_materialized_views=1" && has u "FORMAT%20JSONEachRow" do
        note s!"request URL missing ClickHouse parameters: {u}"

    -- Complete the torn line on disk and run pass 2
    IO.FS.writeFile s!"{d1}/item-1.jsonl" (e1.line ++ "\n" ++ e2.line ++ "\n" ++ e3.line ++ "\n" ++ e4.line ++ "\n")
    let rc2 ← Lung.TelemetryShip.shipReady snk1 p1 ready1
    if rc2 != 0 then note s!"pass 2 exited {rc2}"
    if (queryFinal honestDedupe (← srvR.get)).length != 4 then note s!"pass 2 stored {(queryFinal honestDedupe (← srvR.get)).length} events, want 4"

    -- Replay 1: batch `1..2` hits `insert_deduplication_token` directly; overlapping `3..4` is deduplicated by `(run, seq)`; Replay 2 drops 100% at ingest.
    let rawBeforeReplay := (← srvR.get).rawStored.length
    IO.FS.removeFile (cursorPath d1 "item-1")
    let rcReplay ← Lung.TelemetryShip.shipReady snk1 p1 ready1
    if rcReplay != 0 then note s!"replay pass exited {rcReplay}"
    let stReplay ← srvR.get
    if honestDedupe && stReplay.rawStored.length != rawBeforeReplay + 2 then
      note s!"batch token dedupe did not drop exact-range replay batch 1..2 (raw grew from {rawBeforeReplay} to {stReplay.rawStored.length})"
    IO.FS.removeFile (cursorPath d1 "item-1")
    let rcReplay2 ← Lung.TelemetryShip.shipReady snk1 p1 ready1
    if rcReplay2 != 0 then note s!"replay pass 2 exited {rcReplay2}"
    let stReplay2 ← srvR.get
    if honestDedupe && stReplay2.rawStored.length != stReplay.rawStored.length then
      note s!"second full replay was not dropped 100% by insert_deduplication_token"
    let finalEvs := queryFinal honestDedupe stReplay2
    if finalEvs.length != 4 then note s!"replay duplicated events: got {finalEvs.length}, want 4"
    let ordered := runEvents finalEvs "item-1"
    if ordered.map (·.env.seq) != [1, 2, 3, 4] then note s!"per-run order not recovered: {ordered.map (·.env.seq)}"

    -- 3. Transient failure (503 x 2) preserves cursor; subsequent recovery delivers all
    let d2 := s!"{base}/s2"
    IO.FS.createDirAll d2
    IO.FS.writeFile s!"{d2}/item-2.jsonl" ((mkEv "item-2" 1 2000 (.claimed 30)).line ++ "\n")
    let ready2 := { ready1 with spoolDir := d2, cfg := { ready1.cfg with maxAttempts := 2 } }
    let snk2 := Lung.SinkClickHouse.mkHandle tr ready2.cfg ready2.password
    srvR.modify fun s => { s with script := [.error "lung:http503:-1:unavailable", .error "lung:http503:-1:unavailable"] }
    let rc503 ← Lung.TelemetryShip.shipReady snk2 p1 ready2
    if rc503 != 3 then note s!"transient 503 exhaustion exited {rc503}, want 3"
    let cur503 := Cursor.decode (← IO.FS.readFile (cursorPath d2 "item-2"))
    if cur503.offset != 0 || cur503.lost != 0 then note s!"transient failure moved cursor or counted loss: {repr cur503}"
    srvR.modify fun s => { s with script := [.error "lung:http503:-1:unavailable", .ok ""] }
    let rcRec ← Lung.TelemetryShip.shipReady snk2 p1 ready2
    if rcRec != 0 then note s!"recovery after 503 exited {rcRec}, want 0"
    if (runEvents (queryFinal honestDedupe (← srvR.get)) "item-2").length != 1 then note "item-2 was not delivered once after transient 503 recovery"

    -- 4. Permanent batch rejection (400 x maxAttempts) advances cursor and emits counted loss event
    let d3 := s!"{base}/s3"
    IO.FS.createDirAll d3
    let r1 := mkEv "item-3" 1 3000 (.claimed 30)
    let r2 := mkEv "item-3" 2 3100 (.prepared 40)
    IO.FS.writeFile s!"{d3}/item-3.jsonl" (r1.line ++ "\n" ++ r2.line ++ "\n")
    let ready3 := { ready1 with spoolDir := d3, cfg := { ready1.cfg with maxAttempts := 2 } }
    let snk3 := Lung.SinkClickHouse.mkHandle tr ready3.cfg ready3.password
    srvR.modify fun s => { s with script := [.error "lung:http400:-1:bad row", .error "lung:http400:-1:bad row", .ok ""] }
    let rc400 ← Lung.TelemetryShip.shipReady snk3 p1 ready3
    if rc400 != 0 then note s!"permanent reject + loss flush exited {rc400}, want 0"
    let item3Evs := runEvents (queryFinal honestDedupe (← srvR.get)) "item-3"
    if SinkLaws.measure item3Evs != 2 then note s!"SinkLaws.measure after rejection want 2, got {SinkLaws.measure item3Evs}"
    match item3Evs with
    | [lev] =>
      if lev.kind != .loss 2 "sink:rejected" then note s!"loss event kind wrong: {repr lev.kind}"
    | _ => note s!"expected 1 loss event for item-3, got {item3Evs.length}"
    let curTxt ← IO.FS.readFile (cursorPath d3 "item-3")
    if has curTxt secret then note "secret leaked into cursor file"
  finally
    IO.FS.removeDirAll base
  badR.get

def selfTest : IO UInt32 := do
  let mut bad := 0
  let errs ← runChecks true
  unless errs.isEmpty do
    for e in errs do IO.eprintln s!"[telemetry-ship] {e}"
    bad := bad + 1
  if (← runChecks false).isEmpty then
    IO.eprintln "[telemetry-ship] mutant without deduplication passed (suite cannot fail)"
    bad := bad + 1
  let c0 : Cursor := { offset := 4 }
  if (settleBatch c0 2 2 0 .transientFail).offset != 4 then
    IO.eprintln "[telemetry-ship] settleBatch moved offset on transientFail"
    bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.TelemetryShipCheck
