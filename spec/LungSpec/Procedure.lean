import LungSpec.MemoryWiring
import LungSpec.DurablePlan

/-! 5.2.1 / SP-4.4: the supervisor commissions a fresh worker with one
required skill. The provider resolves the effective revision. Never turn a
missing assignment, raw head or unavailable read into substitute instructions. -/
namespace LungSpec.Procedure
open LeanJson.Compat MemoryWire

def variableName := "LUNG_REQUIRED_SKILL"

structure Assignment where
  bank : String
  base : String
  path : String
  project : Nat
  role : Nat

structure Selected where
  text : String
  receipt : String

def assignment (raw : String) (banks : List String) : Option Assignment := do
  let [bank] := banks | none
  let .arr #[.str target,.str base,.str path,p,r] ← (Json.parse raw).toOption | none
  guard (target == bank && base != bank && !base.isEmpty && !path.trimAscii.isEmpty)
  return ⟨bank,base,path,← p.getNat?.toOption,← r.getNat?.toOption⟩

/-- An inherited document has the parent's revision and digest. A refinement
has its own project revision. The parent is evidence, not another prompt. -/
def bound (a : Assignment) (base path : String) (project role parentRev : Nat)
    (parentHash : String) (localRev : Nat) (d : DocRecord) : Bool :=
  base == a.base && path == a.path && project == a.project && role == a.role &&
  d.bank == a.bank && d.path == a.path && parentRev > 0 && !parentHash.isEmpty &&
  d.evidence.truncated == some false && d.evidence.contentHash.isSome &&
  if localRev == 0 then d.version == parentRev && d.evidence.contentHash == some parentHash
  else d.version == localRev

theorem bound_to_assignment (a : Assignment) (b p : String) (project role rev : Nat)
    (digest : String) (n : Nat) (d : DocRecord) (h : bound a b p project role rev digest n d = true) :
    b = a.base ∧ p = a.path ∧ project = a.project ∧ role = a.role ∧ d.bank = a.bank ∧ d.path = a.path := by
  simp only [bound, Bool.and_eq_true, beq_iff_eq] at h
  grind

example : bound ⟨"a","base","skill",1,2⟩ "base" "skill" 1 2 12 "parent" 1
    ⟨"a","skill",1,"check units","today","",{truncated := some false, contentHash := some "local"}⟩ = true := by decide

def decode (a : Assignment) (zdr : Bool) (reply : Json) : Option Selected := do
  let .found d := settleDocGet zdr [a.bank] ((decodeDocGet reply).forRequest (.docGet a.bank a.path none)) | none
  let info ← (reply.getObjVal? "procedure").toOption
  let lineage ← (info.getObjVal? "parent").toOption
  let .arr #[.str base,.str path,project,role,rev,.str hash] := lineage | none
  let n ← jreq info "local_rev"
  guard (bound a base path (← project.getNat?.toOption) (← role.getNat?.toOption)
    (← rev.getNat?.toOption) hash n d)
  let digest ← d.evidence.contentHash
  guard (!d.content.trimAscii.isEmpty && DurablePlan.sha256Hex d.content == digest)
  let receipt := Json.mkObj [("bank",.str a.bank),("parent",lineage),("local_rev",toJson n),("digest",.str digest)]
  return ⟨d.content,receipt.compress⟩

def fetch {m : Type → Type} [Monad m] (raw : String) (w : MemoryWiring.Wiring)
    (post : MemoryRun.PostM m) : m (Option Selected) := do
  let some a := assignment raw w.config.banks | return none
  let .ok body ← post (DocRequest.docGet a.bank a.path none).toJson.compress | return none
  return (Json.parse body).toOption.bind (decode a w.config.zdr)

/-- Retain the selected revision in the private journal, not as a reusable
credential. A new assignment gets a fresh authenticated read, never this cache. -/
def marker (s : Selected) : Entry := .record "procedure.selected" s.receipt

def pinned (es : Array Entry) : Bool := es.any fun
  | .record "procedure.selected" _ => true
  | _ => false

theorem cannot_resume (es tail : Array Entry) (s : Selected) :
    pinned (es.push (marker s) ++ tail) = true := by
  simp [pinned,marker]

/-- Only a fresh signed assignment may use this snapshot. A procedure-only
credential is not a grant for generic recall, tools or background writes. -/
def specialize {m : Type → Type} [Monad m] {Jr Vars Setup Env Report : Type}
    (h : CoreMainRead.CoreMainHooks m MemoryWiring.Wiring Jr Vars Setup Env Report)
    (setText : Setup → String → Setup) (s : Selected) :
    CoreMainRead.CoreMainHooks m MemoryWiring.Wiring Jr Vars Setup Env Report :=
  { h with
    memoryWiring := pure (.ok none)
    runAcp := pure 2
    setupFor := fun lim vars _ _ reviewer reply => do
      let kit ← h.setupFor lim vars true true reviewer reply
      return setText kit (h.setupSysText kit ++ "\n\n" ++ s.text)
    archive := fun jr _ _ _ signed prior => do
      unless signed && prior.isNone do return .error "required skill needs a fresh signed assignment"
      h.appendJournal jr (marker s)
      return .ok (pure ()) }

/-- Never use this credential as the ordinary memory profile on the same run.
Refuse a conflicting document or archival assignment instead of discarding it. -/
def compatible (profile : Option String) : Bool := Id.run do
  let some raw := profile | return false
  let .ok j := Json.parse raw | return false
  return ["static_docs", "dynamic_docs", "round_archive", "memory_write_bank", "story_paths"].all
    fun k => !(j.getObjVal? k).isOk

example : compatible none = false := rfl

end LungSpec.Procedure
