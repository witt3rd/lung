module

meta import LungSpec.StewardRun.PlanWaveTypes
public import LeanJson.Compat
public import LungSpec.StewardRun.PlanWaveTypes

/-! # LungSpec.StewardRun.PlanWave: Pure PlanWave & CommitMeta theorems and non-vacuity witnesses

Pure, kernel-reducible theorems and non-vacuity witnesses for `LungSpec.StewardRun.PlanWaveTypes`
(I-27, part 2 of `PlanWave` split):
- **Plan JSON decoding**: `decodePlannedItem_empty_slug_error`, `decodePlannedItem_empty_title_error`,
  `decodePlannedItem_self_dep_error`, `decodePlanWaveJson_missing_items_error`,
  `decodePlanWaveJson_invalid_rec_status_error`, `witness_decodePlannedItem_guards`,
  `witness_decodePlanWave`.
- **Assessment rendering, doc paths & project slug**: `renderPlanAssessmentMd_narrative_overrides`,
  `renderPlanAssessmentMd_empty_when_none`, `witness_renderPlanAssessmentMd`,
- **Commit metadata parsing**: `parseCommitMeta_fail_closed`, `parseCommitMeta_files_ignored_on_error`,

Does not import `LungSpec.StewardRun` (avoids import cycles before downstream wiring).
Generic: no host, project, person, or vendor is named; everything is data. -/

@[expose] public section

namespace LungSpec.StewardRun.PlanWave

open LeanJson.Compat

/-! ## Plan JSON decoding theorems & non-vacuity witnesses -/

/-- `decodePlannedItem` fails closed when `slug` is empty. -/
theorem decodePlannedItem_empty_slug_error (j : Json)
    (hslug : j.getObjValAs? String "slug" = .ok "") :
    (decodePlannedItem j).toOption = none := by
  unfold decodePlannedItem
  rw [hslug]
  rfl

/-- `decodePlannedItem` fails closed when `title` is empty. -/
theorem decodePlannedItem_empty_title_error (j : Json) (slug : String)
    (hslug : j.getObjValAs? String "slug" = .ok slug)
    (hne : slug.isEmpty = false)
    (htitle : j.getObjValAs? String "title" = .ok "") :
    (decodePlannedItem j).toOption = none := by
  unfold decodePlannedItem
  rw [hslug]
  dsimp only [Bind.bind, Except.bind]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, htitle]
  rfl

/-- `decodePlannedItem` fails closed when an item lists itself in `deps`. -/
theorem decodePlannedItem_self_dep_error (j : Json) (slug title : String)
    (hslug : j.getObjValAs? String "slug" = .ok slug)
    (hne_s : slug.isEmpty = false)
    (htitle : j.getObjValAs? String "title" = .ok title)
    (hne_t : title.isEmpty = false)
    (hself : (decodeStringArr j "deps").contains slug = true) :
    (decodePlannedItem j).toOption = none := by
  unfold decodePlannedItem
  rw [hslug]
  dsimp only [Bind.bind, Except.bind]
  simp only [hne_s, Bool.false_eq_true, ↓reduceIte, htitle, hne_t, hself]
  rfl

/-- Non-vacuity witness: `decodePlannedItem` fails on empty slug, empty title, and self-dep, and succeeds on a valid item. -/
theorem witness_decodePlannedItem_guards :
    let validItemJ := Json.mkObj [("slug", .str "it-1"), ("title", .str "Item 1"), ("deps", Json.arr #[.str "it-0"])]
    let emptySlugJ := Json.mkObj [("slug", .str ""), ("title", .str "Item 1")]
    let emptyTitleJ := Json.mkObj [("slug", .str "it-1"), ("title", .str "")]
    let selfDepJ := Json.mkObj [("slug", .str "it-1"), ("title", .str "Item 1"), ("deps", Json.arr #[.str "it-1"])]
    (decodePlannedItem validItemJ).toOption = some { slug := "it-1", title := "Item 1", deps := ["it-0"] } ∧
    (decodePlannedItem emptySlugJ).toOption = none ∧
    (decodePlannedItem emptyTitleJ).toOption = none ∧
    (decodePlannedItem selfDepJ).toOption = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `decodePlanWaveJson` fails closed when `items` is missing or not an array. -/
theorem decodePlanWaveJson_missing_items_error (j : Json)
    (hno : ∀ xs, j.getObjVal? "items" ≠ .ok (.arr xs)) :
    (decodePlanWaveJson j).toOption = none := by
  unfold decodePlanWaveJson
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  cases hrec : (j.getObjValAs? String "recommended_status").toOption with
  | none =>
    cases hi : j.getObjVal? "items" with
    | error _ => rfl
    | ok v =>
      cases v with
      | arr xs => exact absurd hi (hno xs)
      | _ => rfl
  | some raw =>
    by_cases hraw : raw.isEmpty
    · simp only [hraw, ↓reduceIte]
      cases hi : j.getObjVal? "items" with
      | error _ => rfl
      | ok v =>
        cases v with
        | arr xs => exact absurd hi (hno xs)
        | _ => rfl
    · simp only [hraw, Bool.false_eq_true, ↓reduceIte]
      cases hst : StewardPlanSubmit.RecommendedStatus.ofString? raw with
      | none => rfl
      | some st =>
        cases hi : j.getObjVal? "items" with
        | error _ => rfl
        | ok v =>
          cases v with
          | arr xs => exact absurd hi (hno xs)
          | _ => rfl

/-- `decodePlanWaveJson` fails closed on unknown `recommended_status` values. -/
theorem decodePlanWaveJson_invalid_rec_status_error (j : Json) (raw : String)
    (hraw : (j.getObjValAs? String "recommended_status").toOption = some raw)
    (hne : raw.isEmpty = false)
    (hbad : StewardPlanSubmit.RecommendedStatus.ofString? raw = none) :
    (decodePlanWaveJson j).toOption = none := by
  unfold decodePlanWaveJson
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hraw]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hbad]
  rfl

/-- Witness: `decodePlanWaveJson` decodes a valid typed JSON plan (with verbal assessment) and rejects self-dependencies, duplicate slugs, missing `items`, and invalid `recommended_status`. -/
theorem witness_decodePlanWave :
    let validJ := Json.mkObj [
      ("initiative_id", .str "u1"),
      ("initiative_slug", .str "init-1"),
      ("assessment", Json.mkObj [
        ("current_state", .str "2 items ready"),
        ("rationale", .str "Unblock wave 1"),
        ("priorities", .str "it-a first"),
        ("risks", .str "minimal")
      ]),
      ("items", Json.arr #[
        Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A"), ("files", Json.arr #[.str "a.lean"]), ("deps", Json.arr #[]), ("priority", toJson 1)],
        Json.mkObj [("slug", .str "it-b"), ("title", .str "Item B"), ("files", Json.arr #[.str "b.lean"]), ("deps", Json.arr #[.str "it-a"]), ("priority", toJson 2)]
      ])
    ]
    let selfDepJ := Json.mkObj [("items", Json.arr #[Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A"), ("deps", Json.arr #[.str "it-a"])]])]
    let dupJ := Json.mkObj [("items", Json.arr #[Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A")], Json.mkObj [("slug", .str "it-a"), ("title", .str "Item A2")]])]
    let noItemsJ := Json.mkObj [("initiative_slug", .str "init-1")]
    let badStatusJ := Json.mkObj [("recommended_status", .str "bogus"), ("items", Json.arr #[])]
    decodePlanWaveJson validJ = .ok {
      initiativeId := "u1"
      initiativeSlug := "init-1"
      assessment := some { currentState := "2 items ready", rationale := "Unblock wave 1", priorities := "it-a first", risks := "minimal" }
      narrativeMd := ""
      items := [
        { slug := "it-a", title := "Item A", files := ["a.lean"], deps := [], priority := 1 },
        { slug := "it-b", title := "Item B", files := ["b.lean"], deps := ["it-a"], priority := 2 }
      ]
    } ∧
    (decodePlanWaveJson selfDepJ).toOption.isNone = true ∧
    (decodePlanWaveJson dupJ).toOption.isNone = true ∧
    (decodePlanWaveJson noItemsJ).toOption.isNone = true ∧
    (decodePlanWaveJson badStatusJ).toOption.isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Assessment rendering, doc-path filtering & project slug helpers -/

/-- `renderPlanAssessmentMd` prefers explicit `narrativeMd` over structured `assessment`. -/
theorem renderPlanAssessmentMd_narrative_overrides (doc : PlanWaveDoc)
    (h : doc.narrativeMd.isEmpty = false) :
    renderPlanAssessmentMd doc = doc.narrativeMd := by
  simp [renderPlanAssessmentMd, h]

/-- `renderPlanAssessmentMd` returns `""` when both `narrativeMd` is empty and `assessment = none`. -/
theorem renderPlanAssessmentMd_empty_when_none (doc : PlanWaveDoc)
    (hn : doc.narrativeMd.isEmpty = true) (ha : doc.assessment = none) :
    renderPlanAssessmentMd doc = "" := by
  simp [renderPlanAssessmentMd, hn, ha]

/-- Non-vacuity witness: `renderPlanAssessmentMd` uses `narrativeMd` when non-empty and returns `""` when empty. -/
theorem witness_renderPlanAssessmentMd :
    let docNarr : PlanWaveDoc := { narrativeMd := "## Custom", assessment := some { currentState := "x" }, items := [] }
    let docEmpty : PlanWaveDoc := { items := [] }
    renderPlanAssessmentMd docNarr = "## Custom" ∧
    renderPlanAssessmentMd docEmpty = "" :=
  ⟨rfl, rfl⟩

/-- `stewardProjectSlug` defaults to `"lung"` when `steward` does not start with `"steward:"`. -/
theorem stewardProjectSlug_default (steward : String)
    (h : steward.startsWith "steward:" = false) :
    stewardProjectSlug steward = "lung" := by
  simp [stewardProjectSlug, h]

/-- Every path returned by `docsFromFiles` satisfies `isDocPath`. -/
theorem docsFromFiles_all_doc_paths (files : List String) (p : String)
    (hp : p ∈ docsFromFiles files) :
    isDocPath p = true := by
  unfold docsFromFiles at hp
  exact (List.mem_filter.1 hp).2

/-! ## Commit metadata parsing theorems & non-vacuity witnesses -/

/-- `parseCommitMeta` fails closed when `sumExit ≠ 0` or the trimmed summary is empty. -/
theorem parseCommitMeta_fail_closed (sumExit filesExit : UInt32) (sumStdout filesStdout : String)
    (h : sumExit != 0 ∨ sumStdout.trimAscii.toString.isEmpty = true) :
    parseCommitMeta sumExit sumStdout filesExit filesStdout = none := by
  unfold parseCommitMeta
  rcases h with hne | hempty
  · simp [hne]
  · by_cases hs : sumExit != 0
    · simp [hs]
    · have ht : sumStdout.trimAscii.isEmpty = true := by simpa using hempty
      simp [hs, ht]

/-- `parseCommitMeta` ignores `filesStdout` when `filesExit ≠ 0`. -/
theorem parseCommitMeta_files_ignored_on_error (filesExit : UInt32) (sumStdout filesStdout : String)
    (hs : sumStdout.trimAscii.toString.isEmpty = false) (hf : filesExit != 0) :
    parseCommitMeta 0 sumStdout filesExit filesStdout =
      some { summary := sumStdout.trimAscii.toString, filesChanged := [] } := by
  have ht : sumStdout.trimAscii.isEmpty = false := by simpa using hs
  have hfeq : (filesExit == 0) = false := by
    cases h : filesExit == 0
    · rfl
    · simp_all
  simp [parseCommitMeta, ht, hfeq]


#guard stewardProjectSlug "steward:demo" == "demo"
#guard stewardProjectSlug "custom_steward" == "lung"
#guard docsFromFiles ["impl/A.lean", "docs/design.md", "README.md", "docs/spec.txt"] ==
  ["docs/design.md", "README.md", "docs/spec.txt"]
#guard parseCommitMeta 0 "  Ship item 1\n" 0 "impl/A.lean\n\n  docs/design.md  \n" ==
  some { summary := "Ship item 1", filesChanged := ["impl/A.lean", "docs/design.md"] }
#guard parseCommitMeta 0 "  Ship item 1\n" 1 "ignored.lean\n" ==
  some { summary := "Ship item 1", filesChanged := [] }
#guard parseCommitMeta 1 "Ship item 1\n" 0 "impl/A.lean\n" == none
#guard parseCommitMeta 0 "  \n" 0 "impl/A.lean\n" == none

end LungSpec.StewardRun.PlanWave
end
