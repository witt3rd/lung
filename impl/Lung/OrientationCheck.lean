import LeanJson.Compat
import LungSpec.Orientation

/-! # Lung.OrientationCheck: conformance suite for `LungSpec.Orientation` (I-06)

Offline conformance suite (auto-registered in `lung-check` via `def selfTest : IO UInt32`) covering:
1. Canonical JSON encoding (`toJson`) and fail-closed decoding (`ofJson`) round-trip for every
   sub-record (`OrientIdentity`, `OrientProject`, `OrientItem`, `OrientInitiative`, `AutonomyCut`,
   `OrientCharter`, `OrientDecision`, `OrientAsk`, `OrientMemoryRecall`) and `OrientationBundle`,
   plus `wellFormed` and default optional-field handling.
2. Fail-closed refusals: missing required object/field (`missing`), wrong JSON type (`wrongType`),
   empty required string or list element (`empty`), non-positive `version` / `decision_number`
   (`nonPositiveNat`), and recursive case-insensitive raw secret-key detection (`rawSecretForbidden`
   across top-level, nested objects, and arrays for `secret`, `api_key`, `password`, `token`,
   `private_key`).
3. Deterministic `canonicalize` ordering: `decisions` by `(decisionNumber, title)`, `openAsks` by
   `askId`, `memoryRecall` by `(bank, noteId)`, idempotence, and `wellFormed` preservation.
4. Deterministic `renderMarkdown` output: section headers, canonicalized ordering regardless of
   input order, decision doc refs, and memory recall pointers.
-/

namespace Lung.OrientationCheck

open LeanJson.Compat
open LungSpec.Orientation

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let expect (what : String) (ok : Bool) : IO Unit := do
    if !ok then
      IO.eprintln s!"[orientation-check] FAILED: {what}"
      badR.modify (· + 1)

  -- 1. Sub-record round-trips & wellFormed
  let id1 : OrientIdentity :=
    { slug := "worker-01", profileName := "coder", orientationText := "Read AGENTS.md first." }
  let proj1 : OrientProject :=
    { projectId := "00000000-0000-7000-8000-000000000001"
    , slug := "sample-proj"
    , kind := "repo"
    , repoUrl := "https://localhost/org/sample-proj" }
  let item1 : OrientItem :=
    { itemId := "00000000-0000-7000-8000-000000000002"
    , slug := "item-01"
    , title := "Add OrientationCheck"
    , brief := "Verify OrientationBundle spec."
    , doneWhen := "lung-check green"
    , files := ["impl/Lung/OrientationCheck.lean"]
    , priority := 2 }
  let init1 : OrientInitiative :=
    { initiativeId := "00000000-0000-7000-8000-000000000003"
    , title := "State in DB"
    , summary := "Operational state in Postgres"
    , status := "active"
    , nextStep := "wire bundle"
    , goalTitle := "Single source of truth" }
  let cut1 : AutonomyCut := { action := "landInProject", cut := "within_autonomy" }
  let chart1 : OrientCharter :=
    { version := 3, budgetRemainingPico := 42000000, autonomyCuts := [cut1] }
  let dec1 : OrientDecision :=
    { decisionNumber := 80
    , title := "State lives in DB"
    , areas := ["db", "spec"]
    , decisionSummary := "Postgres holds state."
    , designDocRefs := ["docs/decisions/0080-state-lives-in-the-database.md"] }
  let ask1 : OrientAsk := { askId := "ask-1", question := "Confirm cutover?", status := "open" }
  let mem1 : OrientMemoryRecall :=
    { bank := "class-a", noteId := "n-1", excerpt := "Zero warnings.", pointerHandle := "mem:1" }

  expect "OrientIdentity round-trip & wellFormed"
    (OrientIdentity.ofJson id1.toJson == .ok id1 && id1.wellFormed)
  expect "OrientProject round-trip & wellFormed"
    (OrientProject.ofJson proj1.toJson == .ok proj1 && proj1.wellFormed)
  expect "OrientItem round-trip & wellFormed"
    (OrientItem.ofJson item1.toJson == .ok item1 && item1.wellFormed)
  expect "OrientInitiative round-trip & wellFormed"
    (OrientInitiative.ofJson init1.toJson == .ok init1 && init1.wellFormed)
  expect "AutonomyCut round-trip & wellFormed"
    (AutonomyCut.ofJson cut1.toJson == .ok cut1 && cut1.wellFormed)
  expect "OrientCharter round-trip & wellFormed"
    (OrientCharter.ofJson chart1.toJson == .ok chart1 && chart1.wellFormed)
  expect "OrientDecision round-trip & wellFormed"
    (OrientDecision.ofJson dec1.toJson == .ok dec1 && dec1.wellFormed)
  expect "OrientAsk round-trip & wellFormed"
    (OrientAsk.ofJson ask1.toJson == .ok ask1 && ask1.wellFormed)
  expect "OrientMemoryRecall round-trip & wellFormed"
    (OrientMemoryRecall.ofJson mem1.toJson == .ok mem1 && mem1.wellFormed)

  -- 2. Full OrientationBundle round-trip, JSON string parse round-trip, and optional defaults
  expect "sampleBundle round-trip & wellFormed"
    (OrientationBundle.ofJson sampleBundle.toJson == .ok sampleBundle && sampleBundle.wellFormed)
  expect "sampleBundle JSON compress/parse round-trip"
    (match Json.parse sampleBundle.toJson.compress with
      | .ok j => OrientationBundle.ofJson j == .ok sampleBundle
      | .error _ => false)

  let minimalBundleJson := Json.mkObj
    [ ("identity", Json.mkObj [("slug", Json.str "w-1"), ("profile_name", Json.str "coder")])
    , ("project", Json.mkObj [("project_id", Json.str "p-1"), ("slug", Json.str "proj"), ("kind", Json.str "repo")])
    , ("item", Json.mkObj [("item_id", Json.str "i-1"), ("slug", Json.str "item"), ("title", Json.str "T"), ("brief", Json.str "B")])
    , ("initiative", Json.mkObj [("initiative_id", Json.str "in-1"), ("title", Json.str "Init"), ("status", Json.str "active")])
    , ("charter", Json.mkObj [("version", (1 : Json)), ("budget_remaining_pico", (0 : Json))])
    ]
  expect "OrientationBundle minimal defaults and wellFormed"
    (match OrientationBundle.ofJson minimalBundleJson with
      | .ok b =>
        b.wellFormed &&
        b.identity.orientationText == "" &&
        b.project.repoUrl == "" &&
        b.item.doneWhen == "" && b.item.files == [] && b.item.priority == 0 &&
        b.initiative.summary == "" && b.initiative.nextStep == "" && b.initiative.goalTitle == "" &&
        b.charter.autonomyCuts == [] &&
        b.decisions == [] && b.openAsks == [] && b.memoryRecall == []
      | .error _ => false)

  -- 3. Fail-closed missing, wrongType, empty, nonPositiveNat refusals
  expect "missing identity refused"
    (OrientationBundle.ofJson (Json.mkObj [("project", proj1.toJson)]) == .error (.missing "identity"))
  expect "null identity treated as missing"
    (OrientationBundle.ofJson (Json.mkObj [("identity", Json.null)]) == .error (.missing "identity"))
  expect "wrongType identity refused"
    (OrientationBundle.ofJson (Json.mkObj [("identity", Json.str "bad")]) == .error (.wrongType "identity"))
  expect "missing charter refused"
    (OrientationBundle.ofJson (Json.mkObj
      [ ("identity", id1.toJson), ("project", proj1.toJson)
      , ("item", item1.toJson), ("initiative", init1.toJson) ]) == .error (.missing "charter"))
  expect "empty identity.slug refused"
    (OrientIdentity.ofJson (Json.mkObj [("slug", Json.str ""), ("profile_name", Json.str "coder")]) ==
      .error (.empty "slug"))
  expect "empty item.files element refused"
    (OrientItem.ofJson (Json.mkObj
      [ ("item_id", Json.str "i-1"), ("slug", Json.str "s"), ("title", Json.str "t")
      , ("brief", Json.str "b"), ("files", Json.arr #[Json.str "ok.lean", Json.str ""]) ]) ==
      .error (.empty "files"))
  expect "wrongType item.priority refused"
    (OrientItem.ofJson (Json.mkObj
      [ ("item_id", Json.str "i-1"), ("slug", Json.str "s"), ("title", Json.str "t")
      , ("brief", Json.str "b"), ("priority", Json.str "high") ]) ==
      .error (.wrongType "priority"))
  expect "nonPositiveNat charter.version=0 refused"
    (OrientCharter.ofJson (Json.mkObj [("version", (0 : Json)), ("budget_remaining_pico", (10 : Json))]) ==
      .error (.nonPositiveNat "version"))
  expect "nonPositiveNat decision_number=0 refused"
    (OrientDecision.ofJson (Json.mkObj
      [ ("decision_number", (0 : Json)), ("title", Json.str "T"), ("decision_summary", Json.str "S") ]) ==
      .error (.nonPositiveNat "decision_number"))
  expect "wrongType decisions refused"
    (OrientationBundle.ofJson (Json.mkObj
      [ ("identity", id1.toJson), ("project", proj1.toJson), ("item", item1.toJson)
      , ("initiative", init1.toJson), ("charter", chart1.toJson)
      , ("decisions", Json.str "not-an-array") ]) == .error (.wrongType "decisions"))

  -- 4. Raw secret-key guard (case-insensitive, nested objects, arrays)
  for key in ["secret", "API_KEY", "Password", "token", "Private_Key"] do
    let top := Json.mkObj [("identity", id1.toJson), (key, Json.str "val")]
    expect s!"top-level raw secret key {key} refused"
      (OrientationBundle.ofJson top == .error (.rawSecretForbidden key))

  let nestedObj := Json.mkObj
    [ ("identity", Json.mkObj
        [ ("slug", Json.str "w-1"), ("profile_name", Json.str "coder")
        , ("Token", Json.str "raw-tok") ]) ]
  expect "nested object raw secret key refused with path"
    (OrientationBundle.ofJson nestedObj == .error (.rawSecretForbidden "identity.Token"))

  let nestedArr := Json.mkObj
    [ ("identity", id1.toJson), ("project", proj1.toJson), ("item", item1.toJson)
    , ("initiative", init1.toJson), ("charter", chart1.toJson)
    , ("decisions", Json.arr #[Json.mkObj [("password", Json.str "pw")]]) ]
  expect "nested array raw secret key refused with indexed path"
    (OrientationBundle.ofJson nestedArr == .error (.rawSecretForbidden "decisions[0].password"))

  expect "non-secret key containing substring (e.g. token_count) allowed"
    (findSecretKeyPath "" (Json.mkObj [("token_count", (5 : Json))]) == none)

  -- 5. Deterministic canonicalize ordering, idempotence, and wellFormed preservation
  let decA : OrientDecision := { decisionNumber := 80, title := "Alpha", decisionSummary := "A" }
  let decB : OrientDecision := { decisionNumber := 80, title := "Beta", decisionSummary := "B" }
  let decC : OrientDecision := { decisionNumber := 81, title := "Gamma", decisionSummary := "G" }
  let askA : OrientAsk := { askId := "ask-1", question := "Q1", status := "open" }
  let askB : OrientAsk := { askId := "ask-2", question := "Q2", status := "open" }
  let memA : OrientMemoryRecall := { bank := "bank-a", noteId := "n-1", excerpt := "E1", pointerHandle := "h1" }
  let memB : OrientMemoryRecall := { bank := "bank-a", noteId := "n-2", excerpt := "E2", pointerHandle := "h2" }
  let memC : OrientMemoryRecall := { bank := "bank-b", noteId := "n-0", excerpt := "E3", pointerHandle := "h3" }

  let unordered : OrientationBundle :=
    { sampleBundle with
      decisions := [decC, decB, decA]
      openAsks := [askB, askA]
      memoryRecall := [memC, memB, memA] }
  let canon := unordered.canonicalize
  expect "canonicalize sorts decisions by (decisionNumber, title)"
    (canon.decisions == [decA, decB, decC])
  expect "canonicalize sorts openAsks by askId"
    (canon.openAsks == [askA, askB])
  expect "canonicalize sorts memoryRecall by (bank, noteId)"
    (canon.memoryRecall == [memA, memB, memC])
  expect "canonicalize is idempotent"
    (canon.canonicalize == canon)
  expect "canonicalize preserves wellFormed"
    (unordered.wellFormed && canon.wellFormed)

  -- 6. Deterministic renderMarkdown
  let mdUnordered := unordered.renderMarkdown
  let mdCanonical := canon.renderMarkdown
  expect "renderMarkdown is invariant under canonicalize"
    (mdUnordered == mdCanonical)
  expect "renderMarkdown includes core sections and fields"
    (hasSub mdUnordered "# Orientation: item-01" &&
     hasSub mdUnordered "Identity: worker-01 (coder)" &&
     hasSub mdUnordered "Project: sample-proj (repo)" &&
     hasSub mdUnordered "Initiative: State in DB [active]" &&
     hasSub mdUnordered "Charter v1: budget_remaining_pico=5000000000000" &&
     hasSub mdUnordered "## Brief" &&
     hasSub mdUnordered "## Decisions" &&
     hasSub mdUnordered "## Open Asks" &&
     hasSub mdUnordered "## Memory Recall")
  expect "renderMarkdown formats decision doc refs and memory recall handles"
    (hasSub (sampleBundle.renderMarkdown) "(docs: docs/decisions/0080-state-lives-in-the-database.md)" ||
     hasSub (sampleBundle.renderMarkdown) "(docs: docs/studies/state-db/schema.md)")
  expect "renderMarkdown formats memory recall pointer handle"
    (hasSub mdUnordered "- [bank-a/n-1] E1 (recall: h1)")

  let bad ← badR.get
  if bad == 0 then
    IO.println "orientation-check: ok"
    return 0
  else
    IO.eprintln s!"[orientation-check] {bad} checks failed"
    return 1

end Lung.OrientationCheck
