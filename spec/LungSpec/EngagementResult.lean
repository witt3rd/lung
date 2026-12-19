import LungSpec.ReviewTool

/-! Scoped finding readback. The signed-journal reader supplies the review wire;
    the database authenticates the submitter and binds the archive. A finding
    is testimony, never a grant to publish or proof the reviewer is right. -/
namespace LungSpec.EngagementResult
open LeanJson.Compat

def query (engagement item : String) : String × List (String × String) :=
  ("select lung_engagement.result(:'engagement'::uuid, :'item'::uuid)",
   [("engagement", engagement), ("item", item)])

/-- `docs/composable-engagements/ROADMAP.md`, step 1: “a revision-bound finding”.
    Reject an empty report, empty locator, missing explanation, or verdict that
    disagrees with the findings. The store must also withhold mismatched revisions
    from direct SQL callers. This does not establish session identity. -/
def accepts (expected actual claimed : String) (r : VbmWork.Review) : Bool :=
  !expected.trimAscii.isEmpty && expected == actual && !r.isEmpty &&
    r.all (fun f => !f.declaration.trimAscii.isEmpty && !f.why.trimAscii.isEmpty) &&
    claimed == ReviewTool.verdictName (VbmWork.verdict r)

theorem accepted_binding (expected actual claimed : String) (r : VbmWork.Review)
    (h : accepts expected actual claimed r = true) :
    expected = actual ∧ r ≠ [] ∧ claimed = ReviewTool.verdictName (VbmWork.verdict r) := by
  simp [accepts] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.2⟩

#guard accepts "v1" "v1" "notes" [⟨"R7", .note, "preview only"⟩]
#guard !accepts "v1" "v2" "notes" [⟨"R7", .note, "preview only"⟩]
#guard !accepts "v1" "v1" "clean" []
#guard !accepts "v1" "v1" "notes" [⟨"R7", .fix, "preview only"⟩]

def field (j : Json) (key : String) : Option String := (j.getObjValAs? String key).toOption

def decode (engagement item : String) (j : Json) : Option Json := do
  guard (field j "engagement" == some engagement && field j "item" == some item)
  let status ← field j "status"
  let rev ← field j "revision"
  guard (!rev.trimAscii.isEmpty)
  let base := [("engagement", Json.str engagement), ("item", Json.str item),
    ("revision", Json.str rev), ("status", Json.str status)]
  if status == "pending" || status == "no_finding" then return Json.mkObj base
  guard (status == "finding")
  let actual ← field j "reported_revision"
  let verdict ← field j "verdict"
  let findings ← (j.getObjVal? "findings").toOption
  let r ← (ReviewWire.decode (Json.mkObj [("findings", findings)])).toOption
  guard (accepts rev actual verdict r)
  return Json.mkObj (base ++ [("verdict", Json.str verdict),
    ("findings", Json.arr (r.map ReviewTool.findingJson).toArray)])

def read (engagement item raw : String) : Except String (Option String) := do
  if raw.isEmpty then return none
  let some result := (Json.parse raw).toOption.bind (decode engagement item)
    | throw "invalid or unbound assignment result"
  return some result.compress
end LungSpec.EngagementResult
