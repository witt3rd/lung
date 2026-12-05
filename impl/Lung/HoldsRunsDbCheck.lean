import LeanJson.Compat
import LungSpec.HoldsRunsDb
import Lung.HoldsRunsDb
import Lung.PoolQueue

/-! # Lung.HoldsRunsDbCheck: conformance suite for `LungSpec.HoldsRunsDb` and `Lung.HoldsRunsDb` (I-06)

Offline conformance suite (auto-registered in `lung-check` via `def selfTest : IO UInt32`) covering:
1. `LungSpec.HoldsRunsDb` typed DB rows (`RunRow`, `HoldRow`, `PublishCursorRow`): canonical `toJson`,
   fail-closed `ofJson` (`missing`, `empty`, `wrongType`, `nonPositiveNat`, `invalidRunStatus`,
   `invalidHoldScope`, `invalidCommitSha`, `missingEndedAt`), `wellFormed`, `isValidCommitSha`.
2. Hold evaluation (`HoldRow.isLiveAt`, `HoldRow.appliesTo`, `isHeldAt`, `activeHoldReason`):
   `fleet` / `away` / `host` / `project` / `item` scoping, inactive (released) holds, expiry boundary.
3. Publish cursor logic (`shouldPublish`) & SQL builders (`selectActiveRunsSql`, `selectActiveHoldsSql`,
   `selectPublishCursorSql`, `upsertPublishCursorSql`, `importOffMarkerSql`, `importPublishCursorSql`).
4. `Lung.HoldsRunsDb` I/O boundary (`readActiveRuns`, `readActiveHolds`, `readPublishCursor`,
   `upsertPublishCursor`, `importOffMarker`, `importPublishCursor`) over a fake `psql` script and
   temporary marker/cursor files in `TMPDIR` (cleaned up in `finally`).
-/

namespace Lung.HoldsRunsDbCheck

open LeanJson.Compat
open LungSpec.HoldsRunsDb
open Lung.PoolQueue
open Lung.HoldsRunsDb

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Fake `psql` dispatcher in a fresh `TMPDIR` directory.
Routes on stdin SQL (`from lung.runs`, `from lung.holds`, `from lung.publish_cursors`, or writes)
and records `calls` and `last_sql`. -/
private def withFakePsql {α : Type}
    (runsOut holdsOut cursorOut execOut err : String) (code : Nat)
    (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/holds-runs-db-check-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/runs.out" runsOut
  IO.FS.writeFile s!"{dir}/holds.out" holdsOut
  IO.FS.writeFile s!"{dir}/cursor.out" cursorOut
  IO.FS.writeFile s!"{dir}/exec.out" execOut
  IO.FS.writeFile s!"{dir}/err" err
  let script :=
    s!"#!/bin/sh\n" ++
    s!"sql=$(cat)\n" ++
    s!"printf '%s' \"$sql\" > {dir}/last_sql\n" ++
    s!"printf '%s\\n' \"call\" >> {dir}/calls\n" ++
    s!"case \"$sql\" in\n" ++
    s!"  *'from lung.runs'*) cat {dir}/runs.out ;;\n" ++
    s!"  *'from lung.holds'*) cat {dir}/holds.out ;;\n" ++
    s!"  *'from lung.publish_cursors'*) cat {dir}/cursor.out ;;\n" ++
    s!"  *) cat {dir}/exec.out ;;\n" ++
    s!"esac\n" ++
    s!"cat {dir}/err >&2\n" ++
    s!"exit {code}\n"
  IO.FS.writeFile s!"{dir}/psql" script
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

private def withTempFiles {α : Type} (files : List (String × String)) (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/holds-runs-files-check-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  for (name, body) in files do
    IO.FS.writeFile s!"{dir}/{name}" body
  try act dir finally IO.FS.removeDirAll dir

private def mkRunRow (rid : String) (status : RunStatus := .running)
    (endedAt : Option String := none) (commitSha : String := "abcdef1") : RunRow :=
  { runId := rid
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , projectId := "00000000-0000-7000-8000-000000000002"
  , itemId := "item-01"
  , queueName := "pool"
  , msgId := 10
  , gen := 1
  , hostId := "00000000-0000-7000-8000-000000000003"
  , identityId := none
  , profileName := "worker"
  , status := status
  , lastBeatAt := "2026-11-26T00:01:00Z"
  , scopeUnit := "lung-work-10.scope"
  , journalUri := "ch://lung.events/run-1"
  , patchUri := "s3://patches/run-1.patch"
  , logUri := "ch://lung.logs/run-1"
  , commitSha := commitSha
  , imageDigest := "sha256:deadbeef"
  , startedAt := "2026-11-26T00:00:00Z"
  , endedAt := endedAt }

private def mkHoldRow (hid : String) (scope : HoldScope) (target : String)
    (active : Bool := true) (exp : Option Nat := none) (reason : String := "maintenance") : HoldRow :=
  { holdId := hid
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , scopeType := scope
  , targetId := target
  , active := active
  , reason := reason
  , expiresAtEpochS := exp
  , createdBy := "00000000-0000-7000-8000-000000000009"
  , releasedBy := none
  , releasedAt := none
  , createdAt := "2026-11-26T00:00:00Z"
  , updatedAt := "2026-11-26T00:00:00Z" }

private def mkCursorRow (targetKey lastHash : String) : PublishCursorRow :=
  { tenantId := "00000000-0000-7000-8000-000000000001"
  , targetKey := targetKey
  , lastHash := lastHash
  , publishedAt := "2026-11-26T00:00:00Z"
  , updatedAt := "2026-11-26T00:00:00Z" }

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let expect (what : String) (ok : Bool) : IO Unit := do
    if !ok then
      IO.eprintln s!"[holds-runs-db-check] FAILED: {what}"
      badR.modify (· + 1)

  -- 1. RunStatus & isValidCommitSha
  expect "RunStatus round-trip"
    ([RunStatus.preparing, .running, .finishing, .ended, .reaped].all fun s =>
      RunStatus.ofString? s.asString == some s)
  expect "RunStatus.ofString? rejects unknown" (RunStatus.ofString? "paused" == none)
  expect "RunStatus isActive vs isTerminal partition"
    ([RunStatus.preparing, .running, .finishing, .ended, .reaped].all fun s =>
      s.isTerminal == !s.isActive)
  expect "isValidCommitSha accepts empty, 7-hex, 64-hex"
    (isValidCommitSha "" && isValidCommitSha "0123456" &&
      isValidCommitSha (String.ofList (List.replicate 64 'A')))
  expect "isValidCommitSha rejects <7, >64, non-hex"
    (!isValidCommitSha "abc123" &&
      !isValidCommitSha (String.ofList (List.replicate 65 'a')) &&
      !isValidCommitSha "abcdefg")

  -- 2. RunRow: round-trip, wellFormed, defaults, fail-closed refusals
  let rRunning := mkRunRow "r-1" .running none "0123456789abcdef"
  let rEnded := mkRunRow "r-2" .ended (some "2026-11-26T00:05:00Z") ""
  let rReaped := mkRunRow "r-3" .reaped (some "2026-11-26T00:06:00Z") ""
  expect "RunRow running round-trip"
    (RunRow.ofJson rRunning.toJson == .ok rRunning && rRunning.wellFormed)
  expect "RunRow ended round-trip"
    (RunRow.ofJson rEnded.toJson == .ok rEnded && rEnded.wellFormed)
  expect "RunRow reaped round-trip"
    (RunRow.ofJson rReaped.toJson == .ok rReaped && rReaped.wellFormed)

  let rMinimal := Json.mkObj [
    ("run_id", Json.str "r-min"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
    ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)),
    ("gen", (2 : Json)), ("host_id", Json.str "h1"), ("profile_name", Json.str "worker"),
    ("status", Json.str "preparing"), ("last_beat_at", Json.str "2026-11-26T00:00:00Z"),
    ("started_at", Json.str "2026-11-26T00:00:00Z")
  ]
  expect "RunRow optional fields default cleanly"
    (match RunRow.ofJson rMinimal with
      | .ok r => r.identityId == none && r.scopeUnit == "" && r.commitSha == "" && r.endedAt == none && r.wellFormed
      | .error _ => false)

  expect "RunRow missing run_id refused"
    (RunRow.ofJson (Json.mkObj [("tenant_id", Json.str "t1")]) == .error (.missing "run_id"))
  expect "RunRow empty tenant_id refused"
    (RunRow.ofJson (Json.mkObj [("run_id", Json.str "r1"), ("tenant_id", Json.str "")]) == .error (.empty "tenant_id"))
  expect "RunRow nonPositiveNat msg_id=0 refused"
    (RunRow.ofJson (Json.mkObj [
      ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
      ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (0 : Json))
    ]) == .error (.nonPositiveNat "msg_id"))
  expect "RunRow nonPositiveNat gen=0 refused"
    (RunRow.ofJson (Json.mkObj [
      ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
      ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)), ("gen", (0 : Json))
    ]) == .error (.nonPositiveNat "gen"))
  expect "RunRow wrongType msg_id refused"
    (RunRow.ofJson (Json.mkObj [
      ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
      ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", Json.str "1")
    ]) == .error (.wrongType "msg_id"))
  expect "RunRow invalidRunStatus refused"
    (RunRow.ofJson (Json.mkObj [
      ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
      ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)),
      ("gen", (1 : Json)), ("host_id", Json.str "h1"), ("profile_name", Json.str "worker"),
      ("status", Json.str "crashed")
    ]) == .error (.invalidRunStatus "crashed"))
  expect "RunRow invalidCommitSha refused"
    (RunRow.ofJson (Json.mkObj [
      ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
      ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)),
      ("gen", (1 : Json)), ("host_id", Json.str "h1"), ("profile_name", Json.str "worker"),
      ("status", Json.str "running"), ("last_beat_at", Json.str "2026-11-26T00:00:00Z"),
      ("commit_sha", Json.str "not-hex"), ("started_at", Json.str "2026-11-26T00:00:00Z")
    ]) == .error (.invalidCommitSha "not-hex"))
  expect "RunRow reaped without ended_at refused"
    (RunRow.ofJson (Json.mkObj [
      ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
      ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)),
      ("gen", (1 : Json)), ("host_id", Json.str "h1"), ("profile_name", Json.str "worker"),
      ("status", Json.str "reaped"), ("last_beat_at", Json.str "2026-11-26T00:00:00Z"),
      ("started_at", Json.str "2026-11-26T00:00:00Z")
    ]) == .error (.missingEndedAt "reaped"))

  -- 3. HoldScope, HoldRow, and hold evaluation
  expect "HoldScope round-trip"
    ([HoldScope.host, .fleet, .project, .item, .away].all fun s =>
      HoldScope.ofString? s.asString == some s)
  expect "HoldScope.ofString? rejects unknown" (HoldScope.ofString? "region" == none)

  let hHost := mkHoldRow "h-host" .host "host-1" true (some 2000) "host draining"
  let hFleet := mkHoldRow "h-fleet" .fleet "fleet" true none "fleet freeze"
  let hAway := mkHoldRow "h-away" .away "away" true none "operator away"
  let hProj := mkHoldRow "h-proj" .project "proj-1" true none "project hold"
  let hItem := mkHoldRow "h-item" .item "item-1" true none "item hold"
  let hRel := mkHoldRow "h-rel" .fleet "fleet" false none "released"

  expect "HoldRow round-trip"
    (HoldRow.ofJson hHost.toJson == .ok hHost && hHost.wellFormed)
  let hDefaultActive := Json.mkObj [
    ("hold_id", Json.str "h1"), ("tenant_id", Json.str "t1"),
    ("scope_type", Json.str "fleet"), ("target_id", Json.str "all"),
    ("reason", Json.str "r"), ("created_by", Json.str "u"),
    ("created_at", Json.str "2026-11-26T00:00:00Z"), ("updated_at", Json.str "2026-11-26T00:00:00Z")
  ]
  expect "HoldRow defaults active to true"
    (match HoldRow.ofJson hDefaultActive with | .ok h => h.active == true && h.expiresAtEpochS == none | .error _ => false)
  expect "HoldRow invalidHoldScope refused"
    (HoldRow.ofJson (Json.mkObj [
      ("hold_id", Json.str "h1"), ("tenant_id", Json.str "t1"),
      ("scope_type", Json.str "zone"), ("target_id", Json.str "z1"),
      ("reason", Json.str "r"), ("created_by", Json.str "u"),
      ("created_at", Json.str "2026-11-26T00:00:00Z"), ("updated_at", Json.str "2026-11-26T00:00:00Z")
    ]) == .error (.invalidHoldScope "zone"))
  expect "HoldRow wrongType active refused"
    (HoldRow.ofJson (Json.mkObj [
      ("hold_id", Json.str "h1"), ("tenant_id", Json.str "t1"),
      ("scope_type", Json.str "fleet"), ("target_id", Json.str "all"),
      ("active", Json.str "yes")
    ]) == .error (.wrongType "active"))

  expect "isHeldAt fleet and away halt all targets"
    (isHeldAt 1000 "any-host" "any-proj" "any-item" [hFleet] &&
      isHeldAt 1000 "any-host" "any-proj" "any-item" [hAway])
  expect "isHeldAt host/project/item match exact target"
    (isHeldAt 1000 "host-1" "p" "i" [hHost] && !isHeldAt 1000 "host-2" "p" "i" [hHost] &&
      isHeldAt 1000 "h" "proj-1" "i" [hProj] && !isHeldAt 1000 "h" "proj-2" "i" [hProj] &&
      isHeldAt 1000 "h" "p" "item-1" [hItem] && !isHeldAt 1000 "h" "p" "item-2" [hItem])
  expect "isHeldAt ignores released and expired holds"
    (!isHeldAt 1000 "host-1" "proj-1" "item-1" [hRel] &&
      isHeldAt 1999 "host-1" "p" "i" [hHost] &&
      !isHeldAt 2000 "host-1" "p" "i" [hHost])
  expect "activeHoldReason returns first matching live hold reason"
    (activeHoldReason 1000 "host-1" "proj-1" "item-1" [hRel, hHost, hFleet] == some "host draining" &&
      activeHoldReason 2000 "host-2" "proj-2" "item-2" [hRel, hHost] == none)

  -- 4. PublishCursorRow, shouldPublish & SQL builders
  let c1 := mkCursorRow "fleet.v1" "hash-aaa"
  expect "PublishCursorRow round-trip"
    (PublishCursorRow.ofJson c1.toJson == .ok c1 && c1.wellFormed)
  expect "PublishCursorRow missing last_hash refused"
    (PublishCursorRow.ofJson (Json.mkObj [
      ("tenant_id", Json.str "t1"), ("target_key", Json.str "fleet.v1")
    ]) == .error (.missing "last_hash"))
  expect "PublishCursorRow empty target_key refused"
    (PublishCursorRow.ofJson (Json.mkObj [
      ("tenant_id", Json.str "t1"), ("target_key", Json.str "")
    ]) == .error (.empty "target_key"))
  expect "shouldPublish semantics"
    (shouldPublish "hash-aaa" none == true &&
      shouldPublish "hash-aaa" (some c1) == false &&
      shouldPublish "hash-bbb" (some c1) == true)

  let runsSqlAll := selectActiveRunsSql "t-1" none
  let runsSqlHost := selectActiveRunsSql "t-1" (some "h-1")
  expect "selectActiveRunsSql filters by host only when provided"
    (!hasSub runsSqlAll "and host_id =" && hasSub runsSqlHost "and host_id = 'h-1'::uuid")
  expect "selectActiveHoldsSql queries active unexpired holds"
    (hasSub (selectActiveHoldsSql "t-1") "from lung.holds" && hasSub (selectActiveHoldsSql "t-1") "expires_at > now()")
  expect "selectPublishCursorSql queries target_key"
    (hasSub (selectPublishCursorSql "t-1" "fleet.v1") "target_key = 'fleet.v1'")
  let impOffSql := importOffMarkerSql "t-1" "host-1" "actor-1" "It's draining"
  expect "importOffMarkerSql transactional and escapes single quotes"
    (impOffSql.startsWith "begin;" && impOffSql.endsWith "commit;" &&
      hasSub impOffSql "insert into lung.holds" && hasSub impOffSql "'It''s draining'")
  let impCurSql := importPublishCursorSql "t-1" "fleet.v1" "abc123"
  expect "importPublishCursorSql transactional upsert"
    (impCurSql.startsWith "begin;" && impCurSql.endsWith "commit;" &&
      hasSub impCurSql "insert into lung.publish_cursors" && hasSub impCurSql "on conflict (tenant_id, target_key)")

  -- 5. Lung.HoldsRunsDb I/O boundary over fake psql
  let runsOut := rRunning.toJson.compress ++ "\n" ++ rEnded.toJson.compress ++ "\n"
  let holdsOut := hHost.toJson.compress ++ "\n" ++ hFleet.toJson.compress ++ "\n"
  let cursorOut := c1.toJson.compress ++ "\n"

  withFakePsql runsOut holdsOut cursorOut "" "" 0 fun c d => do
    match ← readActiveRuns c "t-1" (some "h-1") with
    | .ok rs =>
      let sql ← IO.FS.readFile s!"{d}/last_sql"
      expect "readActiveRuns decodes rows and passes host filter"
        (rs == [rRunning, rEnded] && hasSub sql "and host_id = 'h-1'::uuid")
    | .error e => expect s!"readActiveRuns failed: {e}" false

    match ← readActiveHolds c "t-1" with
    | .ok hs => expect "readActiveHolds decodes rows" (hs == [hHost, hFleet])
    | .error e => expect s!"readActiveHolds failed: {e}" false

    match ← readPublishCursor c "t-1" "fleet.v1" with
    | .ok (some cr) => expect "readPublishCursor decodes single row" (cr == c1)
    | .ok none => expect "readPublishCursor expected some row" false
    | .error e => expect s!"readPublishCursor failed: {e}" false

  withFakePsql "" "" "" "" "" 0 fun c d => do
    -- Empty inputs fail closed without calling psql (checked before any valid call creates `calls`)
    expect "readActiveRuns refuses empty tenant_id without calling psql"
      ((← readActiveRuns c "").isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    expect "readActiveRuns refuses empty host_id without calling psql"
      ((← readActiveRuns c "t-1" (some "")).isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    expect "readActiveHolds refuses empty tenant_id without calling psql"
      ((← readActiveHolds c "").isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    expect "readPublishCursor refuses empty target_key without calling psql"
      ((← readPublishCursor c "t-1" "").isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    expect "upsertPublishCursor refuses empty last_hash without calling psql"
      ((← upsertPublishCursor c "t-1" "fleet.v1" "").isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))

    expect "readActiveRuns empty result returns []" ((← readActiveRuns c "t-1") == .ok [])
    expect "readActiveHolds empty result returns []" ((← readActiveHolds c "t-1") == .ok [])
    expect "readPublishCursor empty result returns none" ((← readPublishCursor c "t-1" "fleet.v1") == .ok none)

    match ← upsertPublishCursor c "t-1" "fleet.v1" "hash-new" with
    | .ok () =>
      let sql ← IO.FS.readFile s!"{d}/last_sql"
      expect "upsertPublishCursor executes transactional upsert SQL"
        (hasSub sql "begin;" && hasSub sql "insert into lung.publish_cursors" && hasSub sql "commit;")
    | .error e => expect s!"upsertPublishCursor failed: {e}" false

  -- Multiple cursor rows refused
  withFakePsql "" "" (c1.toJson.compress ++ "\n" ++ c1.toJson.compress ++ "\n") "" "" 0 fun c _ => do
    expect "readPublishCursor refuses multiple rows"
      (match ← readPublishCursor c "t-1" "fleet.v1" with
        | .error msg => hasSub msg "multiple publish_cursors rows"
        | .ok _ => false)

  -- Unreachable DB & malformed JSON fail closed
  withFakePsql "" "" "" "" "" 2 fun c _ => do
    expect "readActiveRuns fails closed on unreachable DB"
      (match ← readActiveRuns c "t-1" with | .error msg => hasSub msg "unreachable" | .ok _ => false)
    expect "readActiveHolds fails closed on unreachable DB"
      (match ← readActiveHolds c "t-1" with | .error msg => hasSub msg "unreachable" | .ok _ => false)
    expect "readPublishCursor fails closed on unreachable DB"
      (match ← readPublishCursor c "t-1" "fleet.v1" with | .error msg => hasSub msg "unreachable" | .ok _ => false)
    expect "upsertPublishCursor fails closed on unreachable DB"
      (match ← upsertPublishCursor c "t-1" "fleet.v1" "h" with | .error msg => hasSub msg "unreachable" | .ok _ => false)

  withFakePsql "{bad" "{bad" "{bad" "" "" 0 fun c _ => do
    expect "readActiveRuns refuses malformed JSON" ((← readActiveRuns c "t-1").isOk == false)
    expect "readActiveHolds refuses malformed JSON" ((← readActiveHolds c "t-1").isOk == false)
    expect "readPublishCursor refuses malformed JSON" ((← readPublishCursor c "t-1" "fleet.v1").isOk == false)

  -- 6. importOffMarker & importPublishCursor
  withTempFiles
      [ ("pool.off", "  draining host's queue \n")
      , ("empty.off", "   \n  ")
      , ("cursor-obj.json", "{\"last_hash\": \"hash-obj\"}")
      , ("cursor-hash.json", "{\"hash\": \"hash-alt\"}")
      , ("cursor-str.json", "\"hash-str\"")
      , ("cursor-raw.txt", "  hash-raw  \n")
      , ("cursor-empty.txt", "  \n") ] fun tmpDir => do
    withFakePsql "" "" "" "" "" 0 fun c d => do
      expect "importOffMarker returns false when file missing without calling psql"
        ((← importOffMarker c "t-1" "h-1" "a-1" s!"{tmpDir}/missing.off") == .ok false &&
          !(← System.FilePath.pathExists s!"{d}/calls"))
      expect "importPublishCursor returns false when file missing without calling psql"
        ((← importPublishCursor c "t-1" "fleet.v1" s!"{tmpDir}/missing.json") == .ok false &&
          !(← System.FilePath.pathExists s!"{d}/calls"))
      expect "importOffMarker refuses empty actor_id without calling psql"
        ((← importOffMarker c "t-1" "h-1" "" s!"{tmpDir}/pool.off").isOk == false &&
          !(← System.FilePath.pathExists s!"{d}/calls"))
      expect "importPublishCursor refuses empty cursor file without calling psql"
        ((← importPublishCursor c "t-1" "fleet.v1" s!"{tmpDir}/cursor-empty.txt").isOk == false &&
          !(← System.FilePath.pathExists s!"{d}/calls"))

      match ← importOffMarker c "t-1" "h-1" "a-1" s!"{tmpDir}/pool.off" with
      | .ok true =>
        let sql ← IO.FS.readFile s!"{d}/last_sql"
        expect "importOffMarker imports trimmed escaped reason"
          (hasSub sql "'draining host''s queue'")
      | other => expect s!"importOffMarker pool.off unexpected: {repr other}" false

      match ← importOffMarker c "t-1" "h-1" "a-1" s!"{tmpDir}/empty.off" "fallback reason" with
      | .ok true =>
        let sql ← IO.FS.readFile s!"{d}/last_sql"
        expect "importOffMarker uses defaultReason when file empty"
          (hasSub sql "'fallback reason'")
      | other => expect s!"importOffMarker empty.off unexpected: {repr other}" false

      for (fname, expectedHash) in
          [ ("cursor-obj.json", "hash-obj")
          , ("cursor-hash.json", "hash-alt")
          , ("cursor-str.json", "hash-str")
          , ("cursor-raw.txt", "hash-raw") ] do
        match ← importPublishCursor c "t-1" "fleet.v1" s!"{tmpDir}/{fname}" with
        | .ok true =>
          let sql ← IO.FS.readFile s!"{d}/last_sql"
          expect s!"importPublishCursor {fname} imports {expectedHash}"
            (hasSub sql s!"'{expectedHash}'")
        | other => expect s!"importPublishCursor {fname} unexpected: {repr other}" false

    withFakePsql "" "" "" "" "" 3 fun c _ => do
      expect "importOffMarker fails closed on DB error"
        ((← importOffMarker c "t-1" "h-1" "a-1" s!"{tmpDir}/pool.off").isOk == false)
      expect "importPublishCursor fails closed on DB error"
        ((← importPublishCursor c "t-1" "fleet.v1" s!"{tmpDir}/cursor-obj.json").isOk == false)

  let bad ← badR.get
  if bad == 0 then
    IO.println "holds-runs-db-check: ok"
    return 0
  else
    IO.eprintln s!"[holds-runs-db-check] {bad} checks failed"
    return 1

end Lung.HoldsRunsDbCheck
