import LeanJson.Compat
import LungSpec.Charter
import LungSpec.CharterDb
import Lung.CharterDb
import Lung.PoolQueue

/-! # Lung.CharterDbCheck: conformance suite for `LungSpec.CharterDb` and `Lung.CharterDb` (I-06)

Offline conformance suite (auto-registered in `lung-check` via `def selfTest : IO UInt32`) covering:
1. `LungSpec.CharterDb` typed DB rows (`ProjectRow`, `GoalRow`, `CharterRow`): canonical `toJson`,
   fail-closed `ofJson` (missing, empty, wrongType, invalidStatus, invalidScopeType, invalidVersion,
   invalidAction, malformed budget/autonomy), `wellFormed`.
2. `toCharter` & `decodeDbCharters`: goal filtering, deterministic priority/slug sorting, duplicate
   goal/project refusal, missing project reference refusal, non-project scope filtering.
3. `decodeCharterFiles` & `importSql`: `.json` filtering, unreadable/invalid/duplicate file refusal,
   transactional `begin; ... commit;` SQL generation, `sqlQuote` escaping, `deterministicUuid`.
4. `renderGatewayView`, `renderText`, and pure `runCharters` / `runImport` port traces.
5. `Lung.CharterDb` I/O boundary (`readCharters`, `upsertCharters`, `importDir`) against a fake `psql`
   script and temporary charter directory (cleaned up in `finally`).
-/

namespace Lung.CharterDbCheck

open LeanJson.Compat
open LungSpec.Charter
open LungSpec.CharterDb
open Lung.PoolQueue
open Lung.CharterDb

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Fake `psql` dispatcher in a fresh `TMPDIR` directory.
Routes on stdin SQL (`from lung.projects`, `from lung.goals`, `from lung.charters`, or `begin;`)
and records `calls` and `last_sql`. -/
private def withFakePsql {α : Type}
    (projOut goalOut charterOut execOut err : String) (code : Nat)
    (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/charter-db-check-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/proj.out" projOut
  IO.FS.writeFile s!"{dir}/goal.out" goalOut
  IO.FS.writeFile s!"{dir}/charter.out" charterOut
  IO.FS.writeFile s!"{dir}/exec.out" execOut
  IO.FS.writeFile s!"{dir}/err" err
  let script :=
    s!"#!/bin/sh\n" ++
    s!"sql=$(cat)\n" ++
    s!"printf '%s' \"$sql\" > {dir}/last_sql\n" ++
    s!"printf '%s\\n' \"call\" >> {dir}/calls\n" ++
    s!"case \"$sql\" in\n" ++
    s!"  *'from lung.projects'*) cat {dir}/proj.out ;;\n" ++
    s!"  *'from lung.goals'*) cat {dir}/goal.out ;;\n" ++
    s!"  *'from lung.charters'*) cat {dir}/charter.out ;;\n" ++
    s!"  *) cat {dir}/exec.out ;;\n" ++
    s!"esac\n" ++
    s!"cat {dir}/err >&2\n" ++
    s!"exit {code}\n"
  IO.FS.writeFile s!"{dir}/psql" script
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

private def withTempDir {α : Type} (files : List (String × String)) (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/charter-dir-check-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  for (name, body) in files do
    IO.FS.writeFile s!"{dir}/{name}" body
  try act dir finally IO.FS.removeDirAll dir

private def mkProjRow (pid slug repo : String := "git@forge.example:org/alpha.git") (status : String := "active") : ProjectRow :=
  { projectId := pid
  , slug := slug
  , name := slug
  , repoUrl := repo
  , problemStatement := s!"Keep {slug} green."
  , status := status }

private def mkGoalRow (gid pid slug title : String) (prio : Nat) (active : Bool := true) : GoalRow :=
  { goalId := gid, projectId := pid, slug := slug, title := title, priority := prio, active := active }

private def mkCharterRow (cid sid slug : String) (ver : Nat := 1)
    (st : String := "project") (steward : Option String := none)
    (budget : Option Budget := none) (autonomy : Autonomy := ⟨[]⟩) : CharterRow :=
  { charterId := cid
  , scopeType := st
  , scopeId := sid
  , projectSlug := slug
  , repoUrl := s!"git@forge.example:org/{slug}.git"
  , version := ver
  , steward := steward
  , budget := budget
  , autonomy := autonomy }

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let expect (what : String) (ok : Bool) : IO Unit := do
    if !ok then
      IO.eprintln s!"[charter-db-check] FAILED: {what}"
      badR.modify (· + 1)

  -- 1. ProjectRow: round-trip, wellFormed, defaults, fail-closed refusals
  let pAlpha := mkProjRow "p-1" "alpha"
  let pArchived := mkProjRow "p-2" "beta" (status := "archived")
  expect "ProjectRow active round-trip" (ProjectRow.ofJson pAlpha.toJson == .ok pAlpha && pAlpha.wellFormed)
  expect "ProjectRow archived round-trip" (ProjectRow.ofJson pArchived.toJson == .ok pArchived && pArchived.wellFormed)
  let pNoStatus := Json.mkObj [
    ("project_id", Json.str "p-1"), ("slug", Json.str "alpha"),
    ("name", Json.str "alpha"), ("repo_url", Json.str "u"), ("problem_statement", Json.str "ps")
  ]
  expect "ProjectRow defaults status to active"
    (match ProjectRow.ofJson pNoStatus with | .ok p => p.status == "active" | .error _ => false)
  expect "ProjectRow missing slug refused"
    (ProjectRow.ofJson (Json.mkObj [("project_id", Json.str "p-1")]) == .error (.missing "slug"))
  expect "ProjectRow empty name refused"
    (ProjectRow.ofJson (Json.mkObj [
      ("project_id", Json.str "p-1"), ("slug", Json.str "alpha"), ("name", Json.str ""),
      ("repo_url", Json.str "u"), ("problem_statement", Json.str "ps")
    ]) == .error (.empty "name"))
  expect "ProjectRow invalid status refused"
    (ProjectRow.ofJson (Json.mkObj [
      ("project_id", Json.str "p-1"), ("slug", Json.str "alpha"), ("name", Json.str "alpha"),
      ("repo_url", Json.str "u"), ("problem_statement", Json.str "ps"), ("status", Json.str "paused")
    ]) == .error (.invalidStatus "paused"))
  expect "ProjectRow wrongType status refused"
    (ProjectRow.ofJson (Json.mkObj [
      ("project_id", Json.str "p-1"), ("slug", Json.str "alpha"), ("name", Json.str "alpha"),
      ("repo_url", Json.str "u"), ("problem_statement", Json.str "ps"), ("status", (7 : Json))
    ]) == .error (.wrongType "status"))

  -- 2. GoalRow: round-trip, wellFormed, default active, fail-closed refusals
  let g1 := mkGoalRow "g-1" "p-1" "goal-b" "Second priority" 2 true
  let g2 := mkGoalRow "g-2" "p-1" "goal-a" "First priority" 1 false
  expect "GoalRow active=true round-trip" (GoalRow.ofJson g1.toJson == .ok g1 && g1.wellFormed)
  expect "GoalRow active=false round-trip" (GoalRow.ofJson g2.toJson == .ok g2 && g2.wellFormed)
  let gNoActive := Json.mkObj [
    ("goal_id", Json.str "g-1"), ("project_id", Json.str "p-1"),
    ("slug", Json.str "s"), ("title", Json.str "t"), ("priority", (3 : Json))
  ]
  expect "GoalRow defaults active to true"
    (match GoalRow.ofJson gNoActive with | .ok g => g.active == true | .error _ => false)
  expect "GoalRow wrongType priority refused"
    (GoalRow.ofJson (Json.mkObj [
      ("goal_id", Json.str "g-1"), ("project_id", Json.str "p-1"),
      ("slug", Json.str "s"), ("title", Json.str "t"), ("priority", Json.str "high")
    ]) == .error (.wrongType "priority"))

  -- 3. CharterRow: round-trip, wellFormed, scope_type, version, autonomy, budget refusals
  let cAlpha := mkCharterRow "c-1" "p-1" "alpha" 2 "project" (some "steward:alpha")
    (some ⟨500000, 3600⟩) ⟨[.landInProject, .spend]⟩
  let cOrg := mkCharterRow "c-0" "org-1" "org" 1 "organisation" none none ⟨[]⟩
  expect "CharterRow full round-trip" (CharterRow.ofJson cAlpha.toJson == .ok cAlpha && cAlpha.wellFormed)
  expect "CharterRow organisation round-trip" (CharterRow.ofJson cOrg.toJson == .ok cOrg && cOrg.wellFormed)
  expect "CharterRow invalid scope_type refused"
    (CharterRow.ofJson (Json.mkObj [
      ("charter_id", Json.str "c-1"), ("scope_type", Json.str "team"), ("scope_id", Json.str "p-1"),
      ("project_slug", Json.str "alpha"), ("repo_url", Json.str "u"), ("version", (1 : Json))
    ]) == .error (.invalidScopeType "team"))
  expect "CharterRow version 0 refused"
    (CharterRow.ofJson (Json.mkObj [
      ("charter_id", Json.str "c-1"), ("scope_type", Json.str "project"), ("scope_id", Json.str "p-1"),
      ("project_slug", Json.str "alpha"), ("repo_url", Json.str "u"), ("version", (0 : Json))
    ]) == .error (.invalidVersion 0))
  expect "CharterRow invalid autonomy action refused"
    (CharterRow.ofJson (Json.mkObj [
      ("charter_id", Json.str "c-1"), ("scope_type", Json.str "project"), ("scope_id", Json.str "p-1"),
      ("project_slug", Json.str "alpha"), ("repo_url", Json.str "u"), ("version", (1 : Json)),
      ("autonomy", Json.mkObj [("alone", Json.arr #[Json.str "launchNukes"])])
    ]) == .error (.invalidAction "launchNukes"))
  expect "CharterRow wrongType autonomy.alone refused"
    (CharterRow.ofJson (Json.mkObj [
      ("charter_id", Json.str "c-1"), ("scope_type", Json.str "project"), ("scope_id", Json.str "p-1"),
      ("project_slug", Json.str "alpha"), ("repo_url", Json.str "u"), ("version", (1 : Json)),
      ("autonomy", Json.mkObj [("alone", Json.str "not-an-array")])
    ]) == .error (.wrongType "autonomy.alone"))
  expect "CharterRow malformed budget refused"
    (CharterRow.ofJson (Json.mkObj [
      ("charter_id", Json.str "c-1"), ("scope_type", Json.str "project"), ("scope_id", Json.str "p-1"),
      ("project_slug", Json.str "alpha"), ("repo_url", Json.str "u"), ("version", (1 : Json)),
      ("budget", Json.mkObj [("amount_pico", (100 : Json))])
    ]) == .error (.missing "window_seconds"))

  -- 4. toCharter & decodeDbCharters
  let otherGoal := mkGoalRow "g-3" "p-2" "other" "Other project goal" 1 true
  match toCharter pAlpha cAlpha [g1, g2, otherGoal] with
  | .ok ch =>
    expect "toCharter filters to project and sorts by priority"
      (ch.goals.map (·.id) == ["goal-a", "goal-b"] && ch.project == "alpha" && ch.version == 2)
  | .error e => expect s!"toCharter failed: {refusalMessage e}" false

  let dupGoal := mkGoalRow "g-dup" "p-1" "goal-a" "Duplicate" 3 true
  expect "toCharter refuses duplicate goal slug"
    (toCharter pAlpha cAlpha [g2, dupGoal] == .error (.duplicateGoal "alpha" "goal-a"))

  let pBeta := mkProjRow "p-2" "beta" "git@forge.example:org/beta.git"
  let cBeta := mkCharterRow "c-2" "p-2" "beta" 1 "project"
  let dbRes := decodeDbCharters
    [pBeta.toJson.compress, pAlpha.toJson.compress]
    [g1.toJson.compress, g2.toJson.compress, otherGoal.toJson.compress]
    [cOrg.toJson.compress, cBeta.toJson.compress, cAlpha.toJson.compress]
  match dbRes with
  | .ok cs =>
    expect "decodeDbCharters filters non-project scopes and sorts by project slug"
      (cs.map (·.project) == ["alpha", "beta"])
  | .error msg => expect s!"decodeDbCharters failed: {msg}" false

  expect "decodeDbCharters refuses duplicate project slug"
    (match decodeDbCharters [pAlpha.toJson.compress, pAlpha.toJson.compress] [] [] with
      | .error msg => hasSub msg "duplicate project slug"
      | .ok _ => false)
  expect "decodeDbCharters refuses charter referencing missing project"
    (match decodeDbCharters [pAlpha.toJson.compress] [] [cBeta.toJson.compress] with
      | .error msg => hasSub msg "references missing project"
      | .ok _ => false)
  expect "decodeDbCharters refuses malformed JSON line"
    (match decodeDbCharters ["{not json"] [] [] with | .error _ => true | .ok _ => false)

  -- 5. decodeCharterFiles & importSql
  let alphaFile :=
    "{\"project\":\"alpha\",\"repoUrl\":\"git@forge.example:org/alpha.git\",\"version\":2," ++
    "\"steward\":\"steward:alpha\",\"budget\":{\"amountPico\":500,\"windowSeconds\":60}," ++
    "\"goals\":[{\"id\":\"g1\",\"text\":\"It's fast\",\"priority\":1,\"active\":true}," ++
    "{\"id\":\"g2\",\"text\":\"Old goal\",\"priority\":2,\"active\":false}]," ++
    "\"autonomy\":{\"alone\":[\"landInProject\"]}}"
  let betaFile :=
    "{\"project\":\"beta\",\"repoUrl\":\"git@forge.example:org/beta.git\",\"version\":1,\"goals\":[]}"

  expect "decodeCharterFiles ignores non-json and sorts by project"
    (match decodeCharterFiles [("README.md", some "ignore"), ("beta.json", some betaFile), ("alpha.json", some alphaFile)] with
      | .ok cs => cs.map (·.project) == ["alpha", "beta"]
      | .error _ => false)
  expect "decodeCharterFiles refuses empty/no-json"
    (match decodeCharterFiles [("README.md", some "hi")] with | .error _ => true | .ok _ => false)
  expect "decodeCharterFiles refuses unreadable file"
    (match decodeCharterFiles [("alpha.json", none)] with | .error _ => true | .ok _ => false)
  expect "decodeCharterFiles refuses duplicate project"
    (match decodeCharterFiles [("a.json", some betaFile), ("b.json", some betaFile)] with
      | .error msg => hasSub msg "duplicate project slug beta"
      | .ok _ => false)

  match decodeCharterFiles [("alpha.json", some alphaFile)] with
  | .ok cs =>
    let sql := importSql cs
    expect "importSql wraps in transaction" (sql.startsWith "begin;" && sql.endsWith "commit;")
    expect "importSql upserts projects, goals, charters"
      (hasSub sql "insert into lung.projects" && hasSub sql "insert into lung.goals" && hasSub sql "insert into lung.charters")
    expect "importSql escapes single quotes" (hasSub sql "'It''s fast'")
    expect "importSql sets archived horizon for inactive goal" (hasSub sql "'archived'")
  | .error msg => expect s!"decodeCharterFiles alpha failed: {msg}" false

  -- 6. renderGatewayView, renderText, pure runCharters & runImport
  match dbRes with
  | .ok cs =>
    let v1 := renderGatewayView "t-1" 1763800000000 cs
    let v2 := renderGatewayView "t-1" 1763800000000 cs.reverse
    expect "renderGatewayView deterministic and charters.v1"
      (v1 == v2 && hasSub v1 "\"view\":\"charters.v1\"" && hasSub v1 "\"tenant\":\"t-1\"")
    let txt := renderText cs
    expect "renderText includes header and projects"
      (hasSub txt "# Project Charters" && hasSub txt "- alpha" && hasSub txt "- beta")
    expect "renderText empty renders (none)" (hasSub (renderText []) "(none)")
  | .error _ => pure ()

  let (rc1, seen1) := (runCharters (tracePorts (.ok [pAlpha.toJson.compress]) (.ok [g1.toJson.compress]) (.ok [cAlpha.toJson.compress])) true "t-1").run []
  expect "runCharters JSON exits 0 and emits out"
    (rc1 == 0 && seen1.any fun s => match s with | .out t => hasSub t "\"view\":\"charters.v1\"" | _ => false)
  let (rc2, seen2) := (runImport (tracePorts (.ok [pAlpha.toJson.compress]) (.ok [g1.toJson.compress]) (.ok [cAlpha.toJson.compress])
    (some ["alpha.json"]) [("alpha.json", some alphaFile)]) "docs/charters" "t-1").run []
  expect "runImport executes SQL then prints charters.v1"
    (rc2 == 0 && seen2.contains .execSql && seen2.any fun s => match s with | .out t => hasSub t "\"view\":\"charters.v1\"" | _ => false)

  -- 7. Lung.CharterDb I/O boundary over fake psql
  let projOut := pBeta.toJson.compress ++ "\n" ++ pAlpha.toJson.compress ++ "\n"
  let goalOut := g1.toJson.compress ++ "\n" ++ g2.toJson.compress ++ "\n" ++ otherGoal.toJson.compress ++ "\n"
  let chartOut := cBeta.toJson.compress ++ "\n" ++ cAlpha.toJson.compress ++ "\n"

  withFakePsql projOut goalOut chartOut "" "" 0 fun c _ => do
    match ← readCharters c with
    | .ok cs => expect "Lung.CharterDb.readCharters returns sorted charters" (cs.map (·.project) == ["alpha", "beta"])
    | .error e => expect s!"Lung.CharterDb.readCharters failed: {e}" false

  withFakePsql "" "" "" "" "" 2 fun c _ => do
    expect "Lung.CharterDb.readCharters fails closed on unreachable DB (exit 2)"
      (match ← readCharters c with | .error msg => hasSub msg "unreachable" | .ok _ => false)

  withFakePsql "" "" "" "" "" 3 fun c _ => do
    expect "Lung.CharterDb.readCharters fails closed on refused query (exit 3)"
      (match ← readCharters c with | .error _ => true | .ok _ => false)

  withFakePsql "{bad" "" "" "" "" 0 fun c _ => do
    expect "Lung.CharterDb.readCharters fails closed on malformed JSON"
      (match ← readCharters c with | .error _ => true | .ok _ => false)

  -- upsertCharters validation (before touching psql) & execution
  withFakePsql "" "" "" "" "" 0 fun c d => do
    expect "upsertCharters refuses empty list without calling psql"
      ((← upsertCharters c []).isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    let badVer : Charter :=
      { project := "alpha", repoUrl := "u", steward := none, budget := none
      , goals := [], autonomy := ⟨[]⟩, version := 0 }
    expect "upsertCharters refuses version 0 without calling psql"
      ((← upsertCharters c [badVer]).isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    let dupProj : Charter :=
      { project := "alpha", repoUrl := "u", steward := none, budget := none
      , goals := [], autonomy := ⟨[]⟩, version := 1 }
    expect "upsertCharters refuses duplicate project without calling psql"
      ((← upsertCharters c [dupProj, dupProj]).isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    let dupGoalC : Charter :=
      { project := "alpha", repoUrl := "u", steward := none, budget := none
      , goals := [{ id := "g1", text := "a", priority := 1, active := true },
                  { id := "g1", text := "b", priority := 2, active := true }]
      , autonomy := ⟨[]⟩, version := 1 }
    expect "upsertCharters refuses duplicate goal id without calling psql"
      ((← upsertCharters c [dupGoalC]).isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))
    match ← upsertCharters c [dupProj] with
    | .ok () =>
      let sql ← IO.FS.readFile s!"{d}/last_sql"
      expect "upsertCharters executes transactional SQL" (hasSub sql "begin;" && hasSub sql "insert into lung.projects" && hasSub sql "commit;")
    | .error e => expect s!"upsertCharters failed on valid charter: {e}" false

  -- importDir over temporary directory + fake psql
  withFakePsql "" "" "" "" "" 0 fun c d => do
    expect "importDir refuses missing directory without calling psql"
      ((← importDir c s!"{d}/no-such-dir").isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))

  withTempDir [("alpha.json", alphaFile), ("beta.json", betaFile), ("README.md", "ignore")] fun tmpDir => do
    withFakePsql "" "" "" "" "" 0 fun c d => do
      match ← importDir c tmpDir with
      | .ok cs =>
        let sql ← IO.FS.readFile s!"{d}/last_sql"
        expect "importDir returns decoded sorted charters" (cs.map (·.project) == ["alpha", "beta"])
        expect "importDir executes transactional upsert SQL" (hasSub sql "begin;" && hasSub sql "commit;")
      | .error e => expect s!"importDir failed: {e}" false

  withTempDir [("a.json", betaFile), ("b.json", betaFile)] fun tmpDir => do
    withFakePsql "" "" "" "" "" 0 fun c d => do
      expect "importDir refuses duplicate project without calling psql"
        ((← importDir c tmpDir).isOk == false && !(← System.FilePath.pathExists s!"{d}/calls"))

  let bad ← badR.get
  if bad == 0 then
    IO.println "charter-db-check: ok"
    return 0
  else
    IO.eprintln s!"[charter-db-check] {bad} checks failed"
    return 1

end Lung.CharterDbCheck
