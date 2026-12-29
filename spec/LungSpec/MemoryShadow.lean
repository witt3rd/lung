import LungSpec.MemoryExperience
namespace LungSpec.MemoryShadow
open LeanJson.Compat LungSpec.MemoryExperience

/-- A blocked review must not be misreported as a recommendation. The auto verdict
is only a counterfactual; the effective owner verdict cannot authorize publication. -/
def ownerVerdict (r : MemoryPromote.Review) :=
  MemoryPromote.verdict { r with mode := .owner, mark := .none }

theorem never_publish (r : MemoryPromote.Review) (t : MemoryNote.Target) :
    ownerVerdict r ≠ .promote t :=
  MemoryPromote.owner_mode_never_auto _ rfl rfl t

/-- Recompute the candidate at each boundary. A reviewer must return the same
canonical staged bytes; stage and review never receive a live connection. -/
def evaluate (j : Json) : Option Json := do
  let f ← facts j
  guard (MemoryReflect.reflectDue true f)
  if jstr j "step" == "facts" then return MemoryReflect.factsJson f
  let today ← MemoryNote.parseDate? (jstr j "today")
  let bank := jstr j "bank"
  let pfx := jstr j "stage_prefix"
  let g : MemoryStage.DomainGrant := ⟨f.project, ⟨true,false,[bank],some bank⟩,
    ⟨true,false,some pfx,[MemoryStage.stageBank pfx bank]⟩,
    .default, MemoryRoute.RouteThresholds.default_wellFormed, today⟩
  let [n] := MemoryReflect.candidatesOf f (← field j "writer").compress | none
  let sn ← MemoryStage.proposal g f 0 n (← admission (← field j "admission"))
  let candidate := Json.mkObj [("bank",.str sn.bank),("source",.str sn.key),("content",.str sn.text),
    ("project",.str f.project),("task",.str (jstr j "task")),("report",.str f.report)]
  if jstr j "step" == "stage" then return candidate
  guard (jstr j "step" == "review" && (← field j "candidate") == candidate)
  let a := jstr j "admission_route"
  let b := jstr j "review_route"
  guard (!a.isEmpty && !b.isEmpty && a != b)
  let js ← second (← field j "review")
  let prior ← (← field j "not_rejected").getBool?.toOption
  let r : MemoryPromote.Review := ⟨today,.default,.auto,.none,[.domain],.domain,
    MemoryNote.Note.decode sn.text,true,true,prior,js⟩
  let recommend := ownerVerdict r == .hold && MemoryPromote.verdict r == .promote .domain
  return Json.mkObj [("source",.str sn.key),("would_promote",.bool recommend)]

/-- A refused input is not an empty successful review. No output here is a write request. -/
def reply (input : String) : UInt32 × String :=
  match (Json.parse input).toOption.bind evaluate with
  | none => (2, "{\"status\":\"refused\"}")
  | some result => (0, (Json.mkObj [("status",.str "shadow"),("result", result)]).compress)

end LungSpec.MemoryShadow
