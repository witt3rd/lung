import LungSpec.DispatchRunRead
import LungSpec.HoldsRunsDb
import LungSpec.MemoryStage
import LungSpec.MemoryPromote
import LungSpec.MemoryWiring

/-! Story 4.2.2: learn from an independently observed delivery.
A supervisor supplies a closed session's outcome payload, archived delivery and
independent observation. It owns provenance, project access, model routes, funding
and recording. Never infer a lesson from a push alone. -/
namespace LungSpec.MemoryExperience
open LeanJson.Compat

def field (j : Json) (k : String) := (j.getObjVal? k).toOption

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

def admission (j : Json) : Option MemoryRoute.NoteJudgments := do
  let [d,s,n,i,h,p,b] ← votes j ["durable","supported","isNew","notIndexed","secret","priv","domain"] | none
  return ⟨.answer d,.answer s,.answer n,.answer i,.answer h,.answer p,some (.choice "domain" [("domain",b)])⟩

def second (j : Json) : Option MemoryPromote.SecondLookJudgments := do
  let [s,d,h,p,n,a,c] ← votes j ["supported","durable","secret","priv","isNew","routeAgrees","contradicts"] | none
  return ⟨.answer s,.answer d,.answer h,.answer p,.answer n,.answer a,.answer c⟩

/-- A review receives no write port. Only an approved project-domain decision
can produce the conditional publication request, keyed by its exact stage. -/
def publication (bank : String) (sn : MemoryPlan.Note) : MemoryPromote.Decision → Option MemoryPlan.Note
  | .promote .domain => some ⟨bank, sn.text, MemoryPromote.promoteKey sn.key⟩
  | _ => none

theorem publication_exact (bank : String) (sn out : MemoryPlan.Note) (d : MemoryPromote.Decision)
    (h : publication bank sn d = some out) :
    d = .promote .domain ∧ out.bank = bank ∧ out.text = sn.text ∧ out.key = MemoryPromote.promoteKey sn.key := by
  unfold publication at h
  split at h <;> simp_all
  subst out
  exact ⟨rfl,rfl,rfl⟩

example : publication "b" ⟨"stage-b","lesson","k"⟩ (.promote .domain) =
    some ⟨"b","lesson","lung:promote:k"⟩ := rfl
example : publication "b" ⟨"stage-b","lesson","k"⟩ .hold = none := rfl

inductive Plan where
  | result (status : String) (body : Json)
  | retain (w : MemoryWiring.Wiring) (note : MemoryPlan.Note) (status : String) (body : Json)

/-- The supervisor, never the writer's answer, supplies the run grant and single
write destination. A staged receipt is not approval. The separate reviewer must
judge exactly that candidate, and owner approval must bind the entire receipt. -/
def plan (j : Json) (profile : Option String) : Option Plan := do
  let f ← facts j
  guard (MemoryReflect.reflectDue true f)
  if jstr j "step" == "facts" then return .result "facts" (MemoryReflect.factsJson f)
  let prof ← (Json.parse (← profile)).toOption
  let w ← (MemoryWiring.wiringOf prof).toOption
  let grant ← field prof "learning"
  guard (jstr grant "project" == f.project && jstr grant "run_id" == f.runId)
  let today ← MemoryNote.parseDate? (jstr grant "today")
  let bank := jstr grant "bank"
  let pfx := jstr grant "stage_prefix"
  let sb := MemoryStage.stageBank pfx bank
  let dst ← w.config.writeBank
  guard (w.config.banks == [dst] && !MemoryBanks.related bank sb)
  let g : MemoryStage.DomainGrant := ⟨f.project, ⟨true,w.config.zdr,[bank],some bank⟩,
    ⟨true,w.config.zdr,some pfx,[sb]⟩, .default, MemoryRoute.RouteThresholds.default_wellFormed, today⟩
  let writer ← field j "writer"
  if writer == Json.mkObj [("candidates",.arr #[])] then return .result "no_lesson" .null
  let [n] := MemoryReflect.candidatesOf f writer.compress | none
  let sn ← MemoryStage.proposal g f 0 n (← admission (← field j "admission"))
  let candidate := Json.mkObj [("bank",.str sn.bank),("source",.str sn.key),("content",.str sn.text),
    ("project",.str f.project),("task",.str (jstr j "task")),("report",.str f.report),("destination",.str bank)]
  if jstr j "step" == "stage" then
    guard (dst == sn.bank)
    return .retain w sn "staged" candidate
  let receipt ← field j "staged"
  guard (jstr j "step" == "review" && jstr receipt "status" == "staged" && dst == bank &&
    !(jstr receipt "id").isEmpty && jstr receipt "source" == sn.key && field receipt "result" == some candidate)
  let a := jstr grant "admission_route"
  let b := jstr grant "review_route"
  guard (!a.isEmpty && !b.isEmpty && a != b)
  let js ← second (← field j "review")
  let prior ← (← field grant "not_rejected").getBool?.toOption
  let mark := if field grant "approval" == some receipt then MemoryPromote.OwnerMark.promote else .none
  let r : MemoryPromote.Review := ⟨today,.default,.owner,mark,[.domain],.domain,
    MemoryNote.Note.decode sn.text,true,true,prior,js⟩
  let d := MemoryPromote.verdict r
  let ref := Json.mkObj [("stage",.str sn.key)]
  match publication bank sn d with
  | some note => return .retain w note "promoted" ref
  | none => return .result (match d with | .hold => "held" | .defer => "deferred" | _ => "rejected") ref

/-- No automatic retry on an ambiguous acknowledgement. The stable source key
is returned so the supervisor can reconcile before a replay. -/
def run {m : Type → Type} [Monad m] (connect : MemoryRun.Settings → m (MemoryRun.PostM m))
    (input : String) (profile : Option String) : m (UInt32 × String) := do
  let some op := (Json.parse input).toOption.bind (plan · profile) | return (2,"{\"status\":\"refused\"}")
  match op with
  | .result s body => return (0, (Json.mkObj [("status",.str s),("result",body)]).compress)
  | .retain w note s body =>
    match ← MemoryRun.retain (← connect w.settings) w.config note with
    | .retained id => return (0, (Json.mkObj [("status",.str s),("source",.str note.key),
        ("id",.str id),("result",body)]).compress)
    | .unavailable why => return (3, (Json.mkObj [("status",.str "unconfirmed"),
        ("source",.str note.key),("reason",.str why.word)]).compress)

end LungSpec.MemoryExperience
