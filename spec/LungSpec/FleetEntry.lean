import LungSpec.StewardPlan
import LungSpec.Records
/-! # The steward's door and its memory: what a call is answered with, the table a journal rebuilds, the authority the files grant (glue A2)

`Fleet.call`, `Fleet.open` and `loadTokens` still decided in I/O code after `Steward.plan` moved the acts out: which refusal a call that does not parse
gets, that `list_tasks` and `read_task` are answered from the table, which journal lines are task records and which one wins, and which authority files
are tokens. Here they are pure functions; the handler reads files and lines, hands them over, and prints what comes back.

* **A call is answered by a text or by a plan** (`Entry`, `entry_xor`): a refusal, a listing and a task's display are texts the spec words in full; every
  other call, and a `read_task` for a task the table lacks, is a `Plan` (the words of a missing task need the world's context, so they stay a reply).
  Nothing else is possible: a call that does not parse never reaches `Steward.plan` (`entry_refusal`), and a text carries no effect.
* **A call that parses and is not a read is the step's** (`entry_run`): its entry is exactly `Steward.plan`'s, so every theorem about the plan is a theorem about
  what the handler does.
* **The table is the journal's last word** (`tableOf`): one record per task (`tableOf_ids_nodup`), each of them a line the journal holds and `Rec.ofJson`
  accepts (`mem_tableOf`), and a task's last record wins (`tableOf_last_wins`). A line that is not a record is skipped, never a record of its own.
* **Authority is only a token file's** (`authorized_from_token`): the principal's merge authority holds for a project and request only if some authority file
  parses as a token for exactly that project and request that names `merge`, and the order the files were listed in changes nothing (`authorized_perm`:
  the old handler's `determinism-ok` comment, now a theorem).

What is **not** proved: that the handler reads every file of the authority directory and every line of the journal it is given; that the directory is
only writable by the principal's channel (the jail's and the permissions' job). -/
open Lean

namespace LungSpec.Steward
open LungSpec LungSpec.Records LungSpec.Calls

/-! ### The door -/

/-- What a call is answered with: words the spec wrote, or a plan to carry out. -/
inductive Entry
  | text (s : String)
  | plan (p : Plan)

def Entry.text? : Entry → Option String
  | .text s => some s
  | .plan _ => none

def Entry.plan? : Entry → Option Plan
  | .text _ => none
  | .plan p => some p

/-- **The door.** A call that does not parse is answered with its refusal; `list_tasks` with the table's listing; `read_task` with the task's display, or (the
table lacks it) with the step's reply and no effects; every other call with the plan of the step. -/
def entry (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) : Parse → Entry
  | .ok .list => .text (Say.list recs)
  | .ok (.read id) =>
    match recs.find? (·.id == id) with
    | some r => .text (Say.read r)
    | none => .plan (Plan.say (.noSuchTask id))
  | .ok call => .plan (plan c s recs auth call)
  | .badArgs => .text Refusal.badArgs
  | .repeated => .text Refusal.repeatRefused
  | .needs v a => .text (Refusal.needsArg v a)
  | .needsA v a => .text (needsAText v a)
  | .unknown n => .text (Refusal.unknownVerb n)

/-- **Text or plan, never both and never neither.** -/
theorem entry_xor (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (p : Parse) :
    ((entry c s recs auth p).text?.isSome = true ∧ (entry c s recs auth p).plan? = none) ∨
    ((entry c s recs auth p).text? = none ∧ (entry c s recs auth p).plan?.isSome = true) := by
  unfold entry
  split <;> first | (split <;> simp [Entry.text?, Entry.plan?]) | simp [Entry.text?, Entry.plan?]

/-- **A call that does not parse is answered with its refusal, and runs nothing.** -/
theorem entry_refusal (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (p : Parse) (t : String) (h : p.refusal = some t) :
    (entry c s recs auth p).text? = some t ∧ (entry c s recs auth p).plan? = none := by
  cases p <;> simp_all [Parse.refusal, entry, Entry.text?, Entry.plan?]

/-- **A call that parses and is neither a listing nor a read is the step's**: its entry is `Steward.plan`'s. -/
theorem entry_run (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (call : Call) (hl : call ≠ .list) (hr : ∀ id, call ≠ .read id) :
    (entry c s recs auth (.ok call)).plan? = some (plan c s recs auth call) := by
  cases call <;> first | rfl | exact absurd rfl hl | exact absurd rfl (hr _)

/-- A listing is the table's. -/
theorem entry_list (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) :
    (entry c s recs auth (.ok .list)).text? = some (Say.list recs) := rfl

/-- A read of a task the table holds is that task's display. -/
theorem entry_read (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (id : Nat) (r : Rec) (h : recs.find? (·.id == id) = some r) :
    (entry c s recs auth (.ok (.read id))).text? = some (Say.read r) := by
  simp [entry, h, Entry.text?]

/-- **A read of a missing task changes nothing**: the step's reply, no record, no process, no message. -/
theorem entry_read_missing (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (id : Nat) (h : recs.find? (·.id == id) = none) :
    (entry c s recs auth (.ok (.read id))).plan? = some ⟨.noSuchTask id, none, none, [], [], none⟩ := by
  simp [entry, h, Entry.plan?, Plan.say]

/-- **Only a plan has effects**: a text starts nothing, saves nothing, kills nothing and sends nothing. -/
theorem entry_text_no_plan (c : PlanCtx) (s : State) (recs : List Rec) (auth : Bool) (p : Parse) (t : String)
    (h : (entry c s recs auth p).text? = some t) : (entry c s recs auth p).plan? = none := by
  rcases entry_xor c s recs auth p with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · rw [h1] at h; cases h

/-! ### The table a journal rebuilds -/

/-- A journal line as a task record: JSON that `Rec.ofJson` accepts. -/
def Rec.ofLine (l : String) : Option Rec := (Json.parse l).toOption.bind Rec.ofJson

/-- One more journal line: a record replaces the table's record of the same task (and goes last); anything else leaves the table as it is. -/
def tableStep (recs : List Rec) (l : String) : List Rec :=
  match Rec.ofLine l with
  | some r => recs.filter (·.id != r.id) ++ [r]
  | none => recs

/-- **The task table**: the last record written for each task. -/
def tableOf (past : List String) : List Rec := past.foldl tableStep []

theorem tableStep_ids_nodup (recs : List Rec) (l : String) (h : (recs.map (·.id)).Nodup) : ((tableStep recs l).map (·.id)).Nodup := by
  unfold tableStep
  split
  · rename_i r _
    rw [List.map_append, List.nodup_append]
    refine ⟨(h.sublist (List.Sublist.map _ (List.filter_sublist))), by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_filter, List.mem_singleton] at ha hb
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := ha
    obtain ⟨a, rfl, rfl⟩ := hb
    simpa using hx
  · exact h

/-- **One record per task.** -/
theorem tableOf_ids_nodup (past : List String) : ((tableOf past).map (·.id)).Nodup := by
  have : ∀ (l : List String) (recs : List Rec), (recs.map (·.id)).Nodup → ((l.foldl tableStep recs).map (·.id)).Nodup := by
    intro l
    induction l with
    | nil => intro recs h; exact h
    | cons x xs ih => intro recs h; exact ih _ (tableStep_ids_nodup recs x h)
  exact this past [] (by simp)

/-- **Nothing is invented**: every record of the table is a line of the journal that reads as one. -/
theorem mem_tableOf (past : List String) (r : Rec) (h : r ∈ tableOf past) : ∃ l ∈ past, Rec.ofLine l = some r := by
  have : ∀ (l : List String) (recs : List Rec), r ∈ l.foldl tableStep recs → r ∈ recs ∨ ∃ x ∈ l, Rec.ofLine x = some r := by
    intro l
    induction l with
    | nil => intro recs h; exact .inl h
    | cons x xs ih =>
      intro recs h
      rcases ih _ h with h | h
      · unfold tableStep at h
        split at h
        · rename_i r' hr'
          simp only [List.mem_append, List.mem_filter, List.mem_singleton] at h
          rcases h with ⟨h, _⟩ | rfl
          · exact .inl h
          · exact .inr ⟨x, by simp, hr'⟩
        · exact .inl h
      · obtain ⟨y, hy, e⟩ := h
        exact .inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
  rcases this past [] h with h | h
  · simp at h
  · exact h

/-- **The last record wins**: after a line that reads as a record of a task, the table's record of that task is that one. -/
theorem tableOf_last_wins (past : List String) (l : String) (r : Rec) (h : Rec.ofLine l = some r) :
    (tableOf (past ++ [l])).find? (·.id == r.id) = some r := by
  simp only [tableOf, List.foldl_append, List.foldl_cons, List.foldl_nil, tableStep, h]
  rw [List.find?_append]
  have : (List.filter (fun x => x.id != r.id) (past.foldl tableStep [])).find? (·.id == r.id) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_filter] at hx
    simpa using hx.2
  simp [this]

/-- **A line that is not a record changes nothing.** -/
theorem tableStep_skip (recs : List Rec) (l : String) (h : Rec.ofLine l = none) : tableStep recs l = recs := by
  simp [tableStep, h]

/-! ### The authority the files grant -/

/-- An authority file's text as a token: JSON that `Token.ofJson` accepts (so only actions the principal may name). -/
def Token.ofText (s : String) : Option Token := (Json.parse s).toOption.bind Token.ofJson

/-- The tokens the directory's files hold (a file that is not a token holds none). -/
def tokensOf (texts : List String) : List Token := texts.filterMap Token.ofText

/-- **The principal's merge authority for a project and request**, from the texts of the authority files. -/
def authorized (texts : List String) (project request : Nat) : Bool := permittedB (tokensOf texts) project request .merge

/-- **No token carries an action the principal did not name.** -/
theorem tokensOf_grantable (texts : List String) : ∀ t ∈ tokensOf texts, ∀ a ∈ t.actions, a.needsAuthority = true := by
  intro t ht a ha
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 ht
  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.1 hs
  exact Token.ofJson_grantable hj a ha

/-- **Authority is only a token file's.** Merge authority holds only if some file of the directory is a token for exactly this project and request that names `merge`. -/
theorem authorized_from_token (texts : List String) (project request : Nat) (h : authorized texts project request = true) :
    ∃ s ∈ texts, ∃ t, Token.ofText s = some t ∧ t.project = project ∧ t.request = request ∧ Act.merge ∈ t.actions := by
  simp only [authorized, permittedB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  rcases h with h | ⟨t, ht, ⟨hp, hr⟩, ha⟩
  · simp [Act.needsAuthority] at h
  · obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 ht
    exact ⟨s, hs, t, e, hp, hr, ha⟩

/-- **The listing order changes nothing**: the files can be read in any order. -/
theorem authorized_perm {a b : List String} (h : a.Perm b) (project request : Nat) : authorized a project request = authorized b project request := by
  have hp : (tokensOf a).Perm (tokensOf b) := h.filterMap Token.ofText
  simp only [authorized, permittedB]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, hp.mem_iff]

end LungSpec.Steward
