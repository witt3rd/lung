import LungSpec.Refusal
import LungSpec.Reading
import LungSpec.Records
/-! # What the steward is told when a member ends (decision 0007: the wording leaves the handler)

`Fleet.settle` read a member's output, let the spec move the task, and then wrote the message the steward reads, in I/O code: about 1,400
expression nodes of unproved text, including *which verb to call next*. A message that tells the model "Next: validate_task 3" is an
instruction, and nothing checked it. Here it is a wording (`Seg` lists, extending `LungSpec.Refusal`), a function of the member's reading and of the
steward's state, and:

* **Always a statement, always about its task** (`wording_bracketed`, `wording_names_task`).
* **`next_verb_is_legal`**: a verb the message tells the steward to call (`Seg.call`) is one `Steward.verb` does not refuse in the state the member's
  end left, with the principal's authority granted for landing (the message says it is needed). Where the verb would be refused the message says
  what the task is now instead.
* **Not vacuous** (`crew_commit_offers_validate`, `validator_pass_offers_land`): in the ordinary case the verb *is* offered.

**One behaviour change, and only here.** The old wording named the next verb unconditionally. A crew coder that commits after `stop_task` killed
it (the task is `failed`), or a validator that passes a task stopped meanwhile, got "Next: validate_task N" for a task that verb refuses. The
golden test (`impl/Lung/SettleCheck.lean`) pins every other byte; those cases are pinned in their new wording. -/
namespace LungSpec.Settle
open LungSpec LungSpec.Steward LungSpec.Refusal LungSpec.Reading LungSpec.Records

/-- What the wording reads: the member's end, the steward's state before it, and the recorded task. -/
structure Ctx where
  id        : Nat
  rc        : UInt32
  out       : String
  err       : String
  author    : Nat          -- the task's recorded author
  worktree  : String       -- the task's recorded worktree
  pre       : State        -- the steward's state before the member's end was applied

/-- The verb a `Seg.call` names, as the steward's step sees it (landing as the principal's authority is the message's condition). -/
def callVerb : String → Nat → Option Verb
  | "validate_task", id => some (.validate id)
  | "rework_task", id => some (.rework id)
  | "land_task", id => some (.land id true)
  | "stop_task", id => some (.stop id)
  | _, _ => none

/-- A verb the step does not refuse. -/
def legal (s : State) (v : Verb) : Bool := Refusal.fleetIsOk (verb s v).reply

/-- The call is legal in the state the member's end left. -/
def callable (c : Ctx) (ev : MemberEv) (n : String) : Bool :=
  match callVerb n c.id with
  | some v => legal (memberDone c.pre ev) v
  | none => false

/-- What the task is, when no verb follows from the member's end. -/
def stageNow (c : Ctx) (ev : MemberEv) : List Seg :=
  match (memberDone c.pre ev).find c.id with
  | some sl => [.lit " The task is '", .stage sl.task.stage, .lit "' now."]
  | none => []

/-- The worktree the task has after a crew coder's end: the one it printed, or the one on record. -/
def worktreeNow (c : Ctx) (rd : Reading) : String := if rd.worktree.isEmpty then c.worktree else rd.worktree

def tail (c : Ctx) (n : Nat) : String := lastLines (c.out ++ "\n" ++ c.err) n

def hd (c : Ctx) : List Seg := [.lit "task ", .num c.id, .lit ": "]

/-- The words for a member's end. -/
def body (c : Ctx) (rd : Reading) : List Seg :=
  let head := hd c
  match rd.ev with
  | .crewDone _ true =>
    head ++ [.lit "the crew coder finished and committed on its branch (worktree ", .lit (worktreeNow c rd), .lit ")."] ++
      (if callable c rd.ev "validate_task" then [.lit " Next: ", .call "validate_task" c.id, .lit "."] else stageNow c rd.ev)
  | .crewDone _ false =>
    head ++ [.lit "the crew coder ended without a commit (exit ", .num c.rc.toNat, .lit "); the task is failed. ", .lit (tail c 4)]
  | .validatorDone _ true =>
    head ++ [.lit "validator PASSED it (validator #", .num (validatorOf c.id), .lit ", not the author #", .num c.author, .lit ")."] ++
      (if callable c rd.ev "land_task" then
        [.lit " The task is done; landing it needs the principal's authority: ", .call "land_task" c.id, .lit "."]
      else stageNow c rd.ev)
  | .validatorDone _ false =>
    head ++ [.lit "validator did NOT pass it: ", .lit rd.verdict, .lit "."] ++
      (if callable c rd.ev "rework_task" && callable c rd.ev "stop_task" then
        [.lit " Use ", .call "rework_task" c.id, .lit " with instructions, or ", .call "stop_task" c.id, .lit "."]
      else stageNow c rd.ev)
  | .deliverDone _ url =>
    if url.isEmpty then head ++ [.lit "delivery opened no PR (exit ", .num c.rc.toNat, .lit "); the task stays done. ", .lit (tail c 6)]
    else head ++ [.lit "delivered as a pull request. PR: ", .lit url, .lit ". It stays done: merging it is the principal's."]
  | .landDone _ true => head ++ [.lit "landed (merged to main) and retired."]
  | .landDone _ false => head ++ [.lit "landing failed (exit ", .num c.rc.toNat, .lit "); the task stays done. ", .lit (tail c 6)]

def wording (c : Ctx) (rd : Reading) : String := render (bracket (body c rd))

/-! ### The messages that are not about a member's end -/

/-- A member ended and the record has no such task. -/
def noRecord (id : Nat) : String := render (bracket [.lit "task ", .num id, .lit ": finished, but no such record"])
/-- A member's process could not be waited for. -/
def failedToRun (id : Nat) (kind err : String) : String :=
  render (bracket [.lit "task ", .num id, .lit ": the ", .lit kind, .lit " process failed to run: ", .lit err])
/-- A fresh process finds a task the record shows in flight, with no member of it running. -/
def recovered (id : Nat) (st : Stage) : String :=
  render (bracket [.lit "recovered: task #", .num id, .lit " is ", .stage st,
    .lit " in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task ", .num id,
    .lit ", then rework_task it or stop_task it."])

/-- What the record holds after a member's end: a crew coder's worktree and last lines, a validator's verdict; nothing for the others. -/
def recorded (c : Ctx) (rd : Reading) (r : Rec) : Option Rec :=
  match rd.ev with
  | .crewDone _ true => some { r with worktree := worktreeNow c rd, report := rd.report }
  | .crewDone _ false => some { r with report := rd.report }
  | .validatorDone _ _ => some { r with verdict := rd.verdict }
  | .deliverDone _ _ | .landDone _ _ => none

/-! ## What the wording proves -/

theorem wording_bracketed (c : Ctx) (rd : Reading) : ∃ b : String, wording c rd = "[" ++ b ++ "]" := ⟨render (body c rd), render_bracket _⟩

/-- Every message names its task. -/
theorem wording_names_task (c : Ctx) (rd : Reading) : ∃ a b : String, wording c rd = a ++ toString c.id ++ b := by
  have h : Seg.num c.id ∈ bracket (body c rd) := by
    apply bracket_mem
    unfold body
    simp only []
    split <;> (try split) <;> simp [hd]
  obtain ⟨a, b, e⟩ := render_mentions h
  exact ⟨a, b, by simpa [wording, Seg.text] using e⟩

/-- A segment that is not a `call` is not one a legality claim is about. -/
theorem stageNow_no_call (c : Ctx) (ev : MemberEv) (n : String) (i : Nat) : Seg.call n i ∉ stageNow c ev := by
  unfold stageNow
  split <;> simp

theorem callable_legal (c : Ctx) (ev : MemberEv) (m : String) (h : callable c ev m = true) :
    ∃ v, callVerb m c.id = some v ∧ legal (memberDone c.pre ev) v = true := by
  unfold callable at h
  split at h
  · rename_i v hv; exact ⟨v, hv, h⟩
  · cases h

/-- **A verb the message names is one the step does not refuse.** Every `call` in a wording is on the message's own task, names a verb of the
table, and that verb is legal in the state the member's end left. -/
theorem next_verb_is_legal (c : Ctx) (rd : Reading) (n : String) (i : Nat) (h : Seg.call n i ∈ body c rd) :
    i = c.id ∧ ∃ v, callVerb n i = some v ∧ legal (memberDone c.pre rd.ev) v = true := by
  have hs := stageNow_no_call c rd.ev n i
  have cl := callable_legal c rd.ev
  unfold body at h
  simp only [] at h
  split at h
  all_goals (try split at h)
  all_goals simp [hd, hs] at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, cl _ ‹_›⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, cl _ ‹_›⟩
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, cl _ hc.1⟩
    · exact ⟨rfl, cl _ hc.2⟩

/-- **Not vacuous: a crew coder's commit offers the validation.** For an active task, the verb the message names is the next step. -/
theorem crew_commit_offers_validate (c : Ctx) (rd : Reading) (sl : Slot) (hf : c.pre.find c.id = some sl) (ha : sl.task.stage = .active)
    (hev : rd.ev = .crewDone c.id true) : Seg.call "validate_task" c.id ∈ body c rd := by
  have hfin : (c.pre.finish c.id .crew).find c.id = some sl := by simpa [State.find, State.finish] using hf
  have hm : memberDone c.pre rd.ev = (c.pre.finish c.id .crew).modify c.id Slot.committed := by simp [hev, memberDone]
  have hfind := find_modify _ c.id Slot.committed (fun _ => rfl) sl hfin
  have hcall : callable c rd.ev "validate_task" = true := by
    have hcw : (Slot.committed sl).crewDone = true := rfl
    simp [callable, callVerb, legal, hm, verb, hfind, Slot.committed, ha, Refusal.fleetIsOk, Out.act]
  rw [hev] at hcall
  simp [body, hev, hcall, hd]

/-- **Not vacuous: a validator's pass offers the landing.** For an active task the validator did not author, whose pass the machine accepts. -/
theorem validator_pass_offers_land (c : Ctx) (rd : Reading) (sl : Slot) (hf : c.pre.find c.id = some sl) (ha : sl.task.stage = .active)
    (hv : sl.task.author ≠ some (validatorOf c.id)) (hev : rd.ev = .validatorDone c.id true) : Seg.call "land_task" c.id ∈ body c rd := by
  have hfin : (c.pre.finish c.id .validator).find c.id = some sl := by simpa [State.find, State.finish] using hf
  have hm : memberDone c.pre rd.ev = (c.pre.finish c.id .validator).modify c.id Slot.validated := by simp [hev, memberDone]
  have hfind := find_modify _ c.id Slot.validated (fun _ => rfl) sl hfin
  have hslid : sl.id = c.id := by have := List.find?_some hf; simpa using this
  have hdone : (Slot.validated sl).task.stage = .done := validated_done sl ha (by rw [hslid]; exact hv)
  have hdone' : ((sl.task.step (.complete (validatorOf sl.id) .validator true)).getD sl.task).stage = .done := hdone
  have hcall : callable c rd.ev "land_task" = true := by
    simp [callable, callVerb, legal, hm, verb, hfind, hdone', Refusal.fleetIsOk, Out.act]
  rw [hev] at hcall
  simp [body, hev, hcall, hd]

end LungSpec.Settle
