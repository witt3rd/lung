import LungSpec.DispatchRunRead
import LungSpec.HoldsRunsDb
import LungSpec.MemoryStage
import LungSpec.MemoryPromote

/-! Decision 0076 §10: “shadow first (judge and record, inject or write nothing)”.
A supervisor supplies a closed session's outcome payload, archived delivery and
independent observation. It owns provenance, project access, model routes, funding
and recording. This evaluator has no model, journal, queue or memory write port.
A recommendation is not an approval. Never infer a lesson from a push alone. -/
namespace LungSpec.MemoryShadow
open LeanJson.Compat

private def field (j : Json) (k : String) := (j.getObjVal? k).toOption

/-- Story 4.2.2: a reported candidate can differ from the rebased recipient. Compare
only the landed revision and the observer's revision. Do not accept a plan sentinel. -/
def sameRevision (recipient observed : String) : Bool :=
  (recipient.length == 40 || recipient.length == 64) && HoldsRunsDb.isValidCommitSha recipient &&
    recipient == observed

theorem matches_exact (a b : String) (h : sameRevision a b = true) : a = b := by
  simp [sameRevision] at h; exact h.2

example : sameRevision (String.ofList (List.replicate 40 'a')) (String.ofList (List.replicate 40 'a')) = true := by decide +kernel
example : sameRevision "plan_wave" "plan_wave" = false := by decide

/-- The terminal record must agree with the final report, not merely a round end.
Only the attributed observation and diff enter the report. No raw journal input. -/
def facts (j : Json) : Option MemoryReflect.SessionFacts := do
  let p ← field j "pool"
  let obs ← field p "review"
  let msg ← jreq j "msg_id"
  let gen ← jreq j "gen"
  let queue := jstr j "queue"
  guard (msg > 0 && gen > 0 && MemoryBanks.wellFormed queue)
  let run := s!"{queue}:{msg}:{gen}"
  let project := jstr p "project"
  guard (project == jstr j "project" && MemoryBanks.wellFormed project &&
    !((jstr p "id").isEmpty) && jstr p "id" == jstr j "task" && run == jstr obs "source")
  let r ← (DispatchRunRead.reportOf (← field j "report")).toOption
  let endRecord ← field j "terminal"
  guard (jstr endRecord "kind" == "outcome" && r.outcome.tag == .done && r.outcome.ok)
  let o ← Outcome.decode (← (Json.parse (jstr endRecord "j")).toOption)
  guard (o == r.outcome && !(jstr j "brief").isEmpty && !(jstr j "diff").isEmpty)
  let sha ← r.landed
  guard (jstr p "outcome" == "landed" && jstr p "kind" == "verified" && jstr p "landedCommit" == sha)
  guard (sameRevision sha (jstr obs "commit") && !(jstr obs "review").isEmpty)
  let report := Json.mkObj [("commit", .str sha), ("observation", .str (jstr obs "review")),
    ("diff", .str (jstr j "diff"))]
  return MemoryReflect.factsOf run (jstr j "brief") project "worker" report.compress [Outcome.record o]

private def votes (j : Json) (names : List String) : Option (List Nat) := do
  let .obj obj := j | none
  guard (JudgeWire.namesMatch (JudgeWire.objectNames obj) names)
  names.mapM fun k => do
    let n ← jreq j k
    guard (n ≤ 1000)
    return n

private def admission (j : Json) : Option MemoryRoute.NoteJudgments := do
  let [d,s,n,i,h,p,b] ← votes j ["durable","supported","isNew","notIndexed","secret","priv","domain"] | none
  return ⟨.answer d,.answer s,.answer n,.answer i,.answer h,.answer p,some (.choice "domain" [("domain",b)])⟩

private def second (j : Json) : Option MemoryPromote.SecondLookJudgments := do
  let [s,d,h,p,n,a,c] ← votes j ["supported","durable","secret","priv","isNew","routeAgrees","contradicts"] | none
  return ⟨.answer s,.answer d,.answer h,.answer p,.answer n,.answer a,.answer c⟩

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
