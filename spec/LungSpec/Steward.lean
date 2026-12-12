import LungSpec.Delegation
import LungSpec.Feasibility
import LungSpec.Calls
/-! # The steward's verbs, as a pure step (decision 0007: the decisions leave the handler)

`impl/Lung/Fleet.lean` used to decide, inside I/O code, what each verb does: whether a task may be assigned, validated, reworked, steered,
landed or stopped, who the validator is, and what a member's result changes. Those decisions are here, pure. The handler parses the
model's arguments into a `Verb`, calls `verb`, performs the `Act`s (start a process, queue a steer, kill a process) and writes the `Reply`
in words. Every stage change goes through the proved ladder (`Task.step`), so the delegation rules of rung-fleet props 3 and 6 hold of the
code that runs:

* a task is assigned only with a complete brief and only while the steward holds fewer tasks than its cap;
* a validator is never the author, and a task is `done` only on a validator's pass;
* landing is started only for a `done` task and only with the principal's authority; a task is `retired` only when the landing
  merged;
* delivery (opening the task's pull request) is started only for a `done` task, once, and never retires it: the PR is the proposal,
  the merge is the principal's.
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.Steward
open LungSpec

structure Slot where
  id       : Nat
  task     : Task
  crewDone : Bool := false          -- the crew member has finished its run
  pr       : String := ""          -- the pull request opened for it (its URL); empty until delivered

inductive Member | crew | validator | land | deliver
  deriving DecidableEq

structure State where
  maxTasks : Nat
  slots    : List Slot
  running  : List (Nat × Member)    -- the processes alive, by task
  facts    : Feasibility.Facts := {}  -- what the feasibility check reads (`LungSpec.Feasibility`): the jail's read-only set, the protected set, the base's gate; set by the handler for a delegation

def State.find (s : State) (id : Nat) : Option Slot := s.slots.find? (·.id == id)

/-- The crew coder of task `id`, and the validator of task `id`: distinct actors by construction. -/
def authorOf (id : Nat) : Nat := id * 2 + 1000
def validatorOf (id : Nat) : Nat := id * 2 + 1001

/-- The verbs the step decides on: the core's (`LungSpec.Calls.Verb`), so the parser's call and the step's verb are one type. -/
abbrev Verb := LungSpec.Calls.Verb

inductive Reply
  | assigned (id author : Nat) (excluded : List Feasibility.Blocked)   -- `excluded`: named paths a crew cannot write (a mixed set); empty for every other task
  | refusedCap
  | refusedBrief
  | refusedInfeasible (why : Feasibility.Why)   -- the task cannot be done by a crew: refused before any member starts (typed, free)
  | noSuchTask (id : Nat)
  | refusedStage (id : Nat) (stage : Stage)
  | refusedNotFinished (id : Nat)
  | refusedNotRunning (id : Nat)
  | refusedAuthority (id : Nat)
  | validating (id validator author : Nat)
  | reworking (id : Nat)
  | steerQueued (id : Nat)
  | landing (id : Nat)
  | refusedDelivered (id : Nat)
  | delivering (id : Nat)
  | stopped (id : Nat)
  | listed
  | shown (id : Nat)

inductive Act
  | startCrew (id : Nat)
  | startValidator (id : Nat)
  | startLand (id : Nat)
  | startDeliver (id : Nat)
  | kill (id : Nat)
  | queueSteer (id : Nat)
  deriving DecidableEq

def State.modify (s : State) (id : Nat) (f : Slot → Slot) : State :=
  { s with slots := s.slots.map fun x => if x.id == id then f x else x }

def State.start (s : State) (id : Nat) (m : Member) : State := { s with running := s.running ++ [(id, m)] }
def State.finish (s : State) (id : Nat) (m : Member) : State := { s with running := s.running.filter (fun x => x != (id, m)) }

/-- A new task: the brief is checked by the ladder, the slot is activated with its author. -/
def delegateSlot (id : Nat) (b : Brief) : Option Slot :=
  match ({ stage := .spawned } : Task).step (.assign b) with
  | none => none
  | some t1 => (t1.step (.activate (authorOf id))).map fun t2 => { id, task := t2 }

/-- What a verb returns: the new state, the symbolic reply and the acts to perform. One flat record (one allocation), where a nested
pair `State × Reply × List Act` was two. -/
structure Out where
  state : State
  reply : Reply
  acts  : List Act

/-- An exit that changes nothing: the state as it was, a reply (a refusal says why), no acts. Every such exit of `verb` goes through this
one function, so the exit record (`Out`, with an empty act list) is built in one place instead of at every refusal: the generated C had one
copy of it per exit. The reply stays built by the caller (it reuses the verb's cell). A separate function on purpose (`noinline`): inlined,
the compiler copies it back to every exit. -/
@[simp, noinline] def Out.keep (s : State) (r : Reply) : Out := ⟨s, r, []⟩
/-- An exit with one act: likewise the one place that builds the record and the one-element list. -/
@[simp, noinline] def Out.act (s : State) (r : Reply) (a : Act) : Out := ⟨s, r, [a]⟩

/-- One verb. The state changes only through the ladder; the acts say what the world must do. -/
def verb (s : State) : Verb → Out
  | .delegate b files =>
    let id := s.slots.length + 1
    if s.maxTasks < id then Out.keep s .refusedCap
    else match delegateSlot id b with
      | none => Out.keep s .refusedBrief
      | some sl =>
        match Feasibility.check s.facts (b.autonomy.getD .edit) files with
        | .refuse why => Out.keep s (.refusedInfeasible why)
        | .allow ex => Out.act ({ s with slots := s.slots ++ [sl] }.start id .crew) (.assigned id (authorOf id) ex) (.startCrew id)
  | .validate id =>
    match s.find id with
    | none => Out.keep s (.noSuchTask id)
    | some sl =>
      if sl.task.stage ≠ .active then Out.keep s (.refusedStage id sl.task.stage)
      else if !sl.crewDone then Out.keep s (.refusedNotFinished id)
      else Out.act (s.start id .validator) (.validating id (validatorOf id) (authorOf id)) (.startValidator id)
  | .rework id =>
    match s.find id with
    | none => Out.keep s (.noSuchTask id)
    | some sl =>
      if sl.task.stage ≠ .active then Out.keep s (.refusedStage id sl.task.stage)
      else Out.act ((s.modify id fun x => { x with crewDone := false }).start id .crew) (.reworking id) (.startCrew id)
  | .steer id given =>
    match s.find id with
    | none => Out.keep s (.noSuchTask id)
    | some sl =>
      if sl.task.stage ≠ .active || !(s.running.any (· == (id, Member.crew))) then Out.keep s (.refusedNotRunning id)
      else if !given then Out.keep s .refusedBrief
      else Out.act s (.steerQueued id) (.queueSteer id)
  | .land id authorised =>
    match s.find id with
    | none => Out.keep s (.noSuchTask id)
    | some sl =>
      if sl.task.stage ≠ .done then Out.keep s (.refusedStage id sl.task.stage)
      else if !authorised then Out.keep s (.refusedAuthority id)
      else Out.act (s.start id .land) (.landing id) (.startLand id)
  | .deliver id =>
    match s.find id with
    | none => Out.keep s (.noSuchTask id)
    | some sl =>
      if sl.task.stage ≠ .done then Out.keep s (.refusedStage id sl.task.stage)
      else if !sl.pr.isEmpty || s.running.any (· == (id, Member.deliver)) then Out.keep s (.refusedDelivered id)
      else Out.act (s.start id .deliver) (.delivering id) (.startDeliver id)
  | .stop id =>
    match s.find id with
    | none => Out.keep s (.noSuchTask id)
    | some sl =>
      match sl.task.step .fail with
      | none => Out.keep s (.refusedStage id sl.task.stage)
      | some t' => Out.act (s.modify id fun x => { x with task := t' }) (.stopped id) (.kill id)
  | .list => Out.keep s .listed
  | .read id => match s.find id with | none => Out.keep s (.noSuchTask id) | some _ => Out.keep s (.shown id)

/-- What a member's run ended with. -/
inductive MemberEv
  | crewDone (id : Nat) (committed : Bool)
  | validatorDone (id : Nat) (pass : Bool)
  | landDone (id : Nat) (merged : Bool)
  | deliverDone (id : Nat) (url : String)    -- `url` is empty when the delivery opened no pull request

/-- The slot edits of `memberDone`, as functions that capture nothing: a lambda over `committed`, `id` or `pass` is a closure built on
every call (a fresh allocation, and an indirect call in `State.modify`); these are constants. The validator's id is the slot's own, which is
the slot `modify` selects. -/
@[simp] def Slot.committed (x : Slot) : Slot := { x with crewDone := true }
@[simp] def Slot.validated (x : Slot) : Slot := { x with task := (x.task.step (.complete (validatorOf x.id) .validator true)).getD x.task }

/-- **The capture-free edit is the old one.** `memberDone` used to edit the slot with a lambda over the validator's id; `Slot.validated` reads the
id from the slot instead, and `modify` only ever applies the edit to a slot whose id is that id. -/
theorem modify_validated (s : State) (id : Nat) :
    s.modify id Slot.validated =
      s.modify id fun x => { x with task := (x.task.step (.complete (validatorOf id) .validator true)).getD x.task } := by
  simp only [State.modify]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : (x.id == id) = true
  · have : x.id = id := by simpa using h
    simp [Slot.validated, this]
  · simp [h]

/-- Likewise the committed edit is the old lambda (`rfl`). -/
theorem committed_eq : Slot.committed = fun x => { x with crewDone := true } := rfl

/-- A member finished: its process is gone; the ladder moves the task only as far as the result allows. A coder that did not commit
fails the task; a validator's pass (never the author's) makes it done; only a landing that merged retires it. -/
def memberDone (s : State) : MemberEv → State
  | .crewDone id committed =>
    let s := s.finish id .crew
    if committed then s.modify id Slot.committed
    else s.modify id fun x => { x with task := (x.task.step .fail).getD x.task }
  | .validatorDone id pass =>
    let s := s.finish id .validator
    if pass then s.modify id Slot.validated else s
  | .landDone id merged =>
    let s := s.finish id .land
    if merged then s.modify id fun x => { x with task := (x.task.step (.retire (some .merged))).getD x.task } else s
  | .deliverDone id url =>
    let s := s.finish id .deliver
    if url.isEmpty then s else s.modify id fun x => { x with pr := url }

/-! ## The delegation rules, of the code that runs -/

/-- **The cap holds.** A steward never holds more tasks than its cap. -/
theorem verb_cap (s : State) (hc : s.slots.length ≤ s.maxTasks) (v : Verb) : (verb s v).state.slots.length ≤ s.maxTasks := by
  cases v <;> simp only [verb, Out.keep, Out.act]
  all_goals repeat' split
  all_goals simp_all [State.start, State.modify, List.length_map]
  all_goals omega

/-- **A task is assigned only with a complete brief.** -/
theorem delegate_needs_complete_brief (s : State) (b : Brief) (files : List String) (id author : Nat) (ex : List Feasibility.Blocked) (st : State) (acts : List Act)
    (h : verb s (.delegate b files) = ⟨st, .assigned id author ex, acts⟩) : b.complete = true := by
  simp only [verb, Out.keep, Out.act] at h
  split at h
  · simp at h
  · cases hd : delegateSlot (s.slots.length + 1) b with
    | none => simp [hd] at h
    | some sl =>
      simp only [delegateSlot] at hd
      cases h1 : ({ stage := .spawned } : Task).step (.assign b) with
      | none => simp [h1] at hd
      | some t1 => exact assign_needs_complete_brief h1

/-- **A refused delegation starts no member and issues no call.** When the feasibility check refuses (the task would change a file the crew's jail mounts read-only or the protected
set holds, names no file or a bad path, or the finish gate is red on the base), the step answers `refusedInfeasible`, changes nothing (the state is the state it was: no slot, no
process) and has no act: no member starts, so no model call is ever made for it. The refusal carries the typed reason. -/
theorem delegate_infeasible_starts_nothing (s : State) (b : Brief) (files : List String) (why : Feasibility.Why)
    (h : (verb s (.delegate b files)).reply = .refusedInfeasible why) :
    (verb s (.delegate b files)).state = s ∧ (verb s (.delegate b files)).acts = [] := by
  by_cases hc : s.maxTasks < s.slots.length + 1
  · simp [verb, hc] at h
  · cases hd : delegateSlot (s.slots.length + 1) b with
    | none => simp [verb, hc, hd] at h
    | some sl =>
      cases hf : Feasibility.check s.facts (b.autonomy.getD .edit) files with
      | refuse w => simp [verb, hc, hd, hf]
      | allow ex => simp [verb, hc, hd, hf] at h

/-- **A task is assigned only if it is feasible.** An assigned delegation passed the feasibility check on the files it named (a task that names none, discover mode, and a `read_only` task pass it) and
carries exactly the paths the check excluded. -/
theorem delegate_assigned_feasible (s : State) (b : Brief) (files : List String) (id author : Nat) (ex : List Feasibility.Blocked) (st : State) (acts : List Act)
    (h : verb s (.delegate b files) = ⟨st, .assigned id author ex, acts⟩) : Feasibility.check s.facts (b.autonomy.getD .edit) files = .allow ex := by
  by_cases hc : s.maxTasks < s.slots.length + 1
  · simp [verb, hc] at h
  · cases hd : delegateSlot (s.slots.length + 1) b with
    | none => simp [verb, hc, hd] at h
    | some sl =>
      cases hf : Feasibility.check s.facts (b.autonomy.getD .edit) files with
      | refuse w => simp [verb, hc, hd, hf] at h
      | allow e => simp [verb, hc, hd, hf] at h; simp [h]

/-- **The #91 shape, through the step**: with a project whose read-only set holds `ro/a`, a delegation that names only `ro/a` is refused (typed, naming the path), whatever else the state holds, and starts nothing. -/
theorem delegate_scripts_refused (maxTasks : Nat) (b : Brief) (hb : b.autonomy = some .editAndCommit) (hc : b.complete = true) (hm : 1 ≤ maxTasks) :
    (verb { maxTasks, slots := [], running := [], facts := { jailRO := ["ro/a"] } } (.delegate b ["ro/a"])).reply = .refusedInfeasible (.paths [⟨.readOnly, "ro/a"⟩]) := by
  have hs : delegateSlot 1 b ≠ none := by
    simp only [delegateSlot, ne_eq]
    simp only [Task.step, hc, ite_true]
    simp
  obtain ⟨sl, hsl⟩ := Option.ne_none_iff_exists'.1 hs
  have hk : Feasibility.check ({ jailRO := ["ro/a"] } : Feasibility.Facts) .editAndCommit ["ro/a"] = .refuse (.paths [⟨.readOnly, "ro/a"⟩]) := by decide +kernel
  have hlen : (([] : List Slot).length + 1) = 1 := rfl
  simp only [verb, Out.keep, List.length_nil, hsl, hb, Option.getD_some, hk]
  have : ¬ maxTasks < 0 + 1 := by omega
  simp [this]

/-- **A task is assigned only for a call whose four fields parse.** `delegate_needs_complete_brief`, tied to what the model sent. -/
theorem assigned_needs_four_fields (s : State) (auth : Bool) (g d l a fs : String) (id author : Nat) (ex : List Feasibility.Blocked) (st : State) (acts : List Act)
    (h : verb s ((LungSpec.Calls.Call.delegate g d l a fs).verb auth) = ⟨st, .assigned id author ex, acts⟩) :
    g ≠ "" ∧ d ≠ "" ∧ (LungSpec.Calls.deliveryOf l).isSome = true ∧ (LungSpec.Calls.autonomyOf a).isSome = true :=
  (LungSpec.Calls.briefOf_complete g d l a).mp (delegate_needs_complete_brief s _ _ id author ex st acts h)

/-- **A task is assigned only for a call whose files are feasible.** The files the model sent, as `parseFiles` reads them, pass the feasibility check against the state's facts. -/
theorem assigned_call_feasible (s : State) (auth : Bool) (g d l a fs : String) (id author : Nat) (ex : List Feasibility.Blocked) (st : State) (acts : List Act)
    (h : verb s ((LungSpec.Calls.Call.delegate g d l a fs).verb auth) = ⟨st, .assigned id author ex, acts⟩) :
    Feasibility.check s.facts ((LungSpec.Calls.briefOf g d l a).autonomy.getD .edit) (Feasibility.parseFiles fs) = .allow ex :=
  delegate_assigned_feasible s _ _ id author ex st acts h

/-- **The validator is never the author.** -/
theorem validator_not_author (id : Nat) : validatorOf id ≠ authorOf id := by
  unfold validatorOf authorOf; omega

/-- **Landing needs the principal's authority, and a done task.** The act to land is only ever produced for a task a validator
passed, and only when authority was given. -/
theorem land_needs_authority (s : State) (id : Nat) (auth : Bool) (st : State) (r : Reply) (acts : List Act)
    (h : verb s (.land id auth) = ⟨st, r, acts⟩) (hl : Act.startLand id ∈ acts) :
    auth = true ∧ ∃ sl, s.find id = some sl ∧ sl.task.stage = .done := by
  simp only [verb, Out.keep, Out.act] at h
  cases hf : s.find id with
  | none => simp [hf] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
  | some sl =>
    simp only [hf] at h
    by_cases hs : sl.task.stage ≠ .done
    · simp [hs] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
    · have hs' : sl.task.stage = .done := by simpa using hs
      by_cases ha : auth = true
      · exact ⟨ha, sl, rfl, hs'⟩
      · have : auth = false := by simpa using ha
        simp [hs', this] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl

theorem mem_modify (s : State) (id : Nat) (f : Slot → Slot) (sl' : Slot) (h : sl' ∈ (s.modify id f).slots) :
    ∃ sl ∈ s.slots, sl' = (if sl.id == id then f sl else sl) := by
  simp only [State.modify, List.mem_map] at h
  obtain ⟨sl, hs, rfl⟩ := h
  exact ⟨sl, hs, rfl⟩

theorem delegateSlot_active (id : Nat) (b : Brief) (sl : Slot) (h : delegateSlot id b = some sl) : sl.task.stage = .active := by
  simp only [delegateSlot] at h
  cases h1 : ({ stage := .spawned } : Task).step (.assign b) with
  | none => simp [h1] at h
  | some t1 =>
    simp only [h1, Option.map_eq_some_iff] at h
    obtain ⟨t2, h2, rfl⟩ := h
    simp only [Task.step] at h2
    cases hs : t1.stage <;> simp [hs] at h2
    subst h2; rfl

/-- **A verb never marks a task done or retired.** A slot is done (retired) after a verb only if it was before: no verb is a back door
past the validator or the landing. -/
theorem verb_never_done (s : State) (v : Verb) (sl' : Slot) (hs : sl' ∈ (verb s v).state.slots)
    (S : Stage) (hS : S = .done ∨ S = .retired) (hst : sl'.task.stage = S) :
    ∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = S := by
  have keep : sl' ∈ s.slots → ∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = S := fun h => ⟨sl', h, rfl, hst⟩
  cases v with
  | delegate b files =>
    simp only [verb, Out.keep, Out.act] at hs
    split at hs
    · exact keep hs
    · cases hd : delegateSlot (s.slots.length + 1) b with
      | none => simp only [hd] at hs; exact keep hs
      | some sl =>
        simp only [hd] at hs
        cases hf : Feasibility.check s.facts (b.autonomy.getD .edit) files with
        | refuse why => simp only [hf] at hs; exact keep hs
        | allow ex =>
          simp only [hf, State.start, List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact keep hs
          · have := delegateSlot_active _ _ _ hd
            rw [this] at hst
            rcases hS with rfl | rfl <;> cases hst
  | validate id =>
    simp only [verb, Out.keep, Out.act] at hs
    repeat' split at hs
    all_goals first | exact keep hs | (simp only [State.start] at hs; exact keep hs)
  | rework id =>
    simp only [verb, Out.keep, Out.act] at hs
    repeat' split at hs
    all_goals first | exact keep hs | skip
    simp only [State.start] at hs
    obtain ⟨sl, hsl, he⟩ := mem_modify s id _ sl' hs
    refine ⟨sl, hsl, ?_, ?_⟩
    · by_cases hid : sl.id == id <;> simp [hid] at he <;> simp [he]
    · by_cases hid : sl.id == id <;> simp [hid] at he
      · rw [← hst, he]
      · rw [he] at hst; exact hst
  | steer id g =>
    simp only [verb, Out.keep, Out.act] at hs
    repeat' split at hs
    all_goals exact keep hs
  | land id a =>
    simp only [verb, Out.keep, Out.act] at hs
    repeat' split at hs
    all_goals first | exact keep hs | (simp only [State.start] at hs; exact keep hs)
  | deliver id =>
    simp only [verb, Out.keep, Out.act] at hs
    repeat' split at hs
    all_goals first | exact keep hs | (simp only [State.start] at hs; exact keep hs)
  | stop id =>
    simp only [verb, Out.keep, Out.act] at hs
    split at hs
    · exact keep hs
    · rename_i sl0 hf
      split at hs
      · exact keep hs
      · rename_i t' hf2
        obtain ⟨sl, hsl, he⟩ := mem_modify s id _ sl' hs
        by_cases hid : sl.id == id
        · simp only [hid, ite_true] at he
          have ht : t'.stage = .failed := by
            simp only [Task.step] at hf2
            cases hs0 : sl0.task.stage <;> simp [hs0] at hf2 <;> (subst hf2; rfl)
          rw [he] at hst
          simp only [] at hst
          rw [ht] at hst
          rcases hS with rfl | rfl <;> cases hst
        · simp only [hid] at he
          subst he
          exact keep hsl
  | list => simp only [verb, Out.keep] at hs; exact keep hs
  | read id =>
    simp only [verb, Out.keep] at hs
    split at hs <;> exact keep hs

/-- A task step that does not apply leaves the task as it was; one that does is a ladder transition. -/
theorem getD_step (t : Task) (ev : Ev) : (t.step ev).getD t = t ∨ ∃ t', t.step ev = some t' ∧ (t.step ev).getD t = t' := by
  cases h : t.step ev with
  | none => left; simp
  | some t' => right; exact ⟨t', rfl, rfl⟩

theorem mod_cases (s : State) (id : Nat) (f : Slot → Slot) (sl' : Slot) (h : sl' ∈ (s.modify id f).slots) :
    ∃ sl ∈ s.slots, (sl.id ≠ id ∧ sl' = sl) ∨ (sl.id = id ∧ sl' = f sl) := by
  obtain ⟨sl, hs, he⟩ := mem_modify s id f sl' h
  refine ⟨sl, hs, ?_⟩
  by_cases hid : sl.id == id
  · right; exact ⟨by simpa using hid, by simpa [hid] using he⟩
  · left; exact ⟨by simpa using hid, by simpa [hid] using he⟩

/-- A completion that applies makes the task done. -/
theorem complete_stage_done (t : Task) (v : ActorId) (k : CrewKind) (p : Bool) (t' : Task) (h : t.step (.complete v k p) = some t') :
    t'.stage = .done := by
  cases hs : t.stage <;> simp [Task.step, hs] at h <;> (try (rcases h with ⟨_, rfl⟩; rfl))

/-- Retirement starts only from a done or failed task. -/
theorem retire_from (t : Task) (p : Option LandedProof) (t' : Task) (h : t.step (.retire p) = some t') :
    t.stage = .done ∨ t.stage = .failed := by
  cases hs : t.stage <;> cases p <;> simp [Task.step, hs] at h ⊢

/-- A finished delivery changes a slot's pull request and nothing else: every slot after it has the id and the stage of a slot before. -/
theorem deliverDone_stage (s : State) (id : Nat) (url : String) (sl' : Slot) (hs : sl' ∈ (memberDone s (.deliverDone id url)).slots) :
    ∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = sl'.task.stage := by
  simp only [memberDone, State.finish] at hs
  by_cases hu : url.isEmpty = true
  · simp only [hu, ite_true] at hs
    exact ⟨sl', hs, rfl, rfl⟩
  · simp only [hu, Bool.false_eq_true, ite_false] at hs
    obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
    rcases hcase with ⟨_, rfl⟩ | ⟨hid, rfl⟩
    · exact ⟨_, hsl, rfl, rfl⟩
    · exact ⟨_, hsl, rfl, rfl⟩

/-- **A task is done only on a validator's pass.** After a member finishes, a task is done only if it already was, or if it was active
and the validator (never the author) passed it. -/
theorem memberDone_done (s : State) (ev : MemberEv) (sl' : Slot) (hs : sl' ∈ (memberDone s ev).slots) (hd : sl'.task.stage = .done) :
    (∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = .done) ∨
    (∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = .active ∧ ev = .validatorDone sl'.id true) := by
  cases ev with
  | crewDone id committed =>
    left
    simp only [memberDone, State.finish] at hs
    by_cases hc : committed = true
    · simp only [hc, ite_true] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨_, hsl, rfl, hd⟩
      · exact ⟨_, hsl, rfl, hd⟩
    · simp only [hc, Bool.false_eq_true, ite_false] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨_, hsl, rfl, hd⟩
      · refine ⟨sl, hsl, rfl, ?_⟩
        rcases getD_step sl.task .fail with h | ⟨t', ht', hg⟩
        · simp only [] at hd; rw [h] at hd; exact hd
        · simp only [] at hd; rw [hg] at hd
          simp only [Task.step] at ht'
          cases hs0 : sl.task.stage <;> simp [hs0] at ht' <;> (subst ht'; simp at hd)
  | validatorDone id pass =>
    simp only [memberDone, State.finish] at hs
    by_cases hp : pass = true
    · simp only [hp, ite_true] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨hid, rfl⟩
      · left; exact ⟨_, hsl, rfl, hd⟩
      · rcases getD_step sl.task (.complete (validatorOf id) .validator true) with h | ⟨t', ht', hg⟩
        · left; refine ⟨sl, hsl, rfl, ?_⟩; simp only [Slot.validated, hid] at hd; rw [h] at hd; exact hd
        · right
          simp only [Slot.validated, hid] at hd; rw [hg] at hd
          have := done_needs_disjoint_validator ht' hd
          exact ⟨sl, hsl, rfl, this.1, by simp [hp, hid]⟩
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false] at hs
      left; exact ⟨sl', hs, rfl, hd⟩
  | deliverDone id url =>
    left
    obtain ⟨sl, hsl, hid, hst⟩ := deliverDone_stage s id url sl' hs
    exact ⟨sl, hsl, hid, hst.trans hd⟩
  | landDone id merged =>
    left
    simp only [memberDone, State.finish] at hs
    by_cases hm : merged = true
    · simp only [hm, ite_true] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨_, hsl, rfl, hd⟩
      · refine ⟨sl, hsl, rfl, ?_⟩
        rcases getD_step sl.task (.retire (some .merged)) with h | ⟨t', ht', hg⟩
        · simp only [] at hd; rw [h] at hd; exact hd
        · simp only [] at hd; rw [hg] at hd
          simp only [Task.step] at ht'
          cases hs0 : sl.task.stage <;> simp [hs0] at ht' <;> (subst ht'; simp at hd)
    · have hm' : merged = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false] at hs
      exact ⟨sl', hs, rfl, hd⟩

/-- **A task is retired only by a landing that merged.** -/
theorem memberDone_retired (s : State) (ev : MemberEv) (sl' : Slot) (hs : sl' ∈ (memberDone s ev).slots) (hr : sl'.task.stage = .retired) :
    (∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = .retired) ∨
    (∃ sl ∈ s.slots, sl.id = sl'.id ∧ (sl.task.stage = .done ∨ sl.task.stage = .failed) ∧ ev = .landDone sl'.id true) := by
  cases ev with
  | crewDone id committed =>
    left
    simp only [memberDone, State.finish] at hs
    by_cases hc : committed = true
    · simp only [hc, ite_true] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, hsl, rfl, hr⟩
    · simp only [hc, Bool.false_eq_true, ite_false] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨_, hsl, rfl, hr⟩
      · refine ⟨sl, hsl, rfl, ?_⟩
        rcases getD_step sl.task .fail with h | ⟨t', ht', hg⟩
        · simp only [] at hr; rw [h] at hr; exact hr
        · simp only [] at hr; rw [hg] at hr
          simp only [Task.step] at ht'
          cases hs0 : sl.task.stage <;> simp [hs0] at ht' <;> (subst ht'; simp at hr)
  | validatorDone id pass =>
    left
    simp only [memberDone, State.finish] at hs
    by_cases hp : pass = true
    · simp only [hp, ite_true] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨hid, rfl⟩
      · exact ⟨_, hsl, rfl, hr⟩
      · refine ⟨sl, hsl, rfl, ?_⟩
        rcases getD_step sl.task (.complete (validatorOf id) .validator true) with h | ⟨t', ht', hg⟩
        · simp only [Slot.validated, hid] at hr; rw [h] at hr; exact hr
        · simp only [Slot.validated, hid] at hr; rw [hg] at hr
          have := complete_stage_done _ _ _ _ _ ht'
          rw [this] at hr; cases hr
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false] at hs
      exact ⟨sl', hs, rfl, hr⟩
  | deliverDone id url =>
    left
    obtain ⟨sl, hsl, hid, hst⟩ := deliverDone_stage s id url sl' hs
    exact ⟨sl, hsl, hid, hst.trans hr⟩
  | landDone id merged =>
    simp only [memberDone, State.finish] at hs
    by_cases hm : merged = true
    · simp only [hm, ite_true] at hs
      obtain ⟨sl, hsl, hcase⟩ := mod_cases _ id _ sl' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨hid, rfl⟩
      · left; exact ⟨_, hsl, rfl, hr⟩
      · rcases getD_step sl.task (.retire (some .merged)) with h | ⟨t', ht', hg⟩
        · left; refine ⟨sl, hsl, rfl, ?_⟩; simp only [] at hr; rw [h] at hr; exact hr
        · right
          simp only [] at hr; rw [hg] at hr
          have := retire_from _ _ _ ht'
          exact ⟨sl, hsl, rfl, this, by simp [hm, hid]⟩
    · have hm' : merged = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false] at hs
      left; exact ⟨sl', hs, rfl, hr⟩

/-- **Delivery needs a done task.** The act to deliver is only ever produced for a task a validator passed. -/
theorem deliver_needs_done (s : State) (id : Nat) (st : State) (r : Reply) (acts : List Act)
    (h : verb s (.deliver id) = ⟨st, r, acts⟩) (hl : Act.startDeliver id ∈ acts) :
    ∃ sl, s.find id = some sl ∧ sl.task.stage = .done := by
  simp only [verb, Out.keep, Out.act] at h
  cases hf : s.find id with
  | none => simp [hf] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
  | some sl =>
    simp only [hf] at h
    by_cases hs : sl.task.stage ≠ .done
    · simp [hs] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
    · exact ⟨sl, rfl, by simpa using hs⟩

/-- **Delivery happens once.** The act to deliver is produced only for a task that has no pull request yet and whose delivery is not
already running; so a task with a pull request is never delivered again. -/
theorem deliver_once (s : State) (id : Nat) (st : State) (r : Reply) (acts : List Act)
    (h : verb s (.deliver id) = ⟨st, r, acts⟩) (hl : Act.startDeliver id ∈ acts) :
    (∃ sl, s.find id = some sl ∧ sl.pr.isEmpty = true) ∧ (id, Member.deliver) ∉ s.running := by
  simp only [verb, Out.keep, Out.act] at h
  cases hf : s.find id with
  | none => simp [hf] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
  | some sl =>
    simp only [hf] at h
    by_cases hs : sl.task.stage ≠ .done
    · simp [hs] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
    · by_cases hd : (!sl.pr.isEmpty || s.running.any (· == (id, Member.deliver))) = true
      · simp [hs, hd] at h; obtain ⟨_, _, rfl⟩ := h; simp at hl
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hd
        refine ⟨⟨sl, rfl, by simpa using hd.1⟩, ?_⟩
        intro hm
        have := hd.2
        simp only [List.any_eq_true, not_exists, not_and] at this
        exact absurd (by simp) (this _ hm)

/-- **Delivery never retires.** Neither starting a delivery nor its result moves any task's stage: every slot after has the id and the stage of
a slot before. Only a landing that merged retires a task (`memberDone_retired`). -/
theorem deliver_never_retires (s : State) (id : Nat) (url : String) :
    (∀ sl' ∈ (verb s (.deliver id)).state.slots, ∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = sl'.task.stage) ∧
    (∀ sl' ∈ (memberDone s (.deliverDone id url)).slots, ∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = sl'.task.stage) := by
  refine ⟨fun sl' hs => ?_, deliverDone_stage s id url⟩
  have keep : sl' ∈ s.slots → ∃ sl ∈ s.slots, sl.id = sl'.id ∧ sl.task.stage = sl'.task.stage := fun h => ⟨sl', h, rfl, rfl⟩
  simp only [verb, Out.keep, Out.act] at hs
  repeat' split at hs
  all_goals first | exact keep hs | (simp only [State.start] at hs; exact keep hs)


/-! ### Non-vacuity witnesses -/

private def sampleBrief : Brief :=
  { goal := some 1, doneWhen := some 1, delivery := some .pullRequest, autonomy := some .editAndCommit }

private def sampleEmpty : State :=
  { maxTasks := 2, slots := [], running := [], facts := {} }

private def sampleActiveSlot : Slot :=
  { id := 1, task := { stage := .active, author := some (authorOf 1), brief := some sampleBrief } }

private def sampleDoneSlot : Slot :=
  { id := 1, task := { stage := .done, author := some (authorOf 1), brief := some sampleBrief }, crewDone := true }

private def sampleActiveState : State :=
  { maxTasks := 2, slots := [sampleActiveSlot], running := [] }

private def sampleDoneState : State :=
  { maxTasks := 2, slots := [sampleDoneSlot], running := [] }

/-- Non-vacuity for `verb_cap`, `delegate_needs_complete_brief`, `delegate_assigned_feasible`, `delegateSlot_active`,
    `assigned_needs_four_fields`, and `assigned_call_feasible`: a complete feasible call is assigned under cap,
    activates slot 1, and keeps `slots.length ≤ maxTasks`. -/
example : sampleEmpty.slots.length ≤ sampleEmpty.maxTasks ∧
    (verb sampleEmpty (.delegate sampleBrief ["src/a.lean"])).reply =
      .assigned 1 (authorOf 1) [] ∧
    (verb sampleEmpty (.delegate sampleBrief ["src/a.lean"])).state.slots.length ≤
      sampleEmpty.maxTasks ∧
    (delegateSlot 1 sampleBrief).map (·.task.stage) = some .active := by
  have hk : Feasibility.check ({} : Feasibility.Facts) .editAndCommit ["src/a.lean"] = .allow [] := by
    decide +kernel
  refine ⟨by decide, ?_, ?_, rfl⟩
  · simp [verb, sampleEmpty, sampleBrief, delegateSlot, Task.step, Brief.complete, hk, State.start]
  · simp [verb, sampleEmpty, sampleBrief, delegateSlot, Task.step, Brief.complete, hk, State.start]

#guard match (verb sampleEmpty ((LungSpec.Calls.Call.delegate "goal" "done" "pr" "edit_and_commit" "src/a.lean").verb true)).reply with
  | .assigned 1 _ [] => true
  | _ => false

/-- Non-vacuity for `delegate_infeasible_starts_nothing` and `delegate_scripts_refused`:
    a delegation naming only a read-only path is refused with `refusedInfeasible` and leaves state/acts unchanged. -/
example : sampleBrief.autonomy = some .editAndCommit ∧
    sampleBrief.complete = true ∧
    (1 : Nat) ≤ 2 ∧
    (verb { maxTasks := 2, slots := [], running := [], facts := { jailRO := ["ro/a"] } }
      (.delegate sampleBrief ["ro/a"])).reply = .refusedInfeasible (.paths [⟨.readOnly, "ro/a"⟩]) ∧
    (verb { maxTasks := 2, slots := [], running := [], facts := { jailRO := ["ro/a"] } }
      (.delegate sampleBrief ["ro/a"])).acts = [] := by
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · exact delegate_scripts_refused 2 sampleBrief rfl rfl (by decide)
  · exact (delegate_infeasible_starts_nothing
      { maxTasks := 2, slots := [], running := [], facts := { jailRO := ["ro/a"] } }
      sampleBrief ["ro/a"] (.paths [⟨.readOnly, "ro/a"⟩])
      (delegate_scripts_refused 2 sampleBrief rfl rfl (by decide))).2

/-- Non-vacuity for `land_needs_authority`: landing a `.done` task with `auth = true` emits `Act.startLand 1`. -/
example : Act.startLand 1 ∈ (verb sampleDoneState (.land 1 true)).acts ∧
    (verb sampleDoneState (.land 1 false)).reply = .refusedAuthority 1 := by
  refine ⟨?_, rfl⟩
  · simp [verb, sampleDoneState, State.find, sampleDoneSlot]

/-- Non-vacuity for `mem_modify`, `mod_cases`, `verb_never_done`, `complete_stage_done`, and `memberDone_done`:
    a validator pass moves active slot 1 to `.done`, and `verb` on a `.done` slot (`deliver`) keeps its `.done` stage. -/
example : sampleActiveSlot ∈ sampleActiveState.slots ∧
    sampleActiveSlot.task.stage = .active ∧
    (memberDone sampleActiveState (.validatorDone 1 true)).slots.map (·.task.stage) = [.done] ∧
    (verb sampleDoneState (.deliver 1)).state.slots.map (·.task.stage) = [.done] := by
  refine ⟨by simp [sampleActiveState], rfl, rfl, rfl⟩

/-- Non-vacuity for `retire_from` and `memberDone_retired`:
    a merged landing moves done slot 1 to `.retired`. -/
example : (sampleDoneSlot.task.step (.retire (some .merged))).map (·.stage) = some .retired ∧
    (memberDone sampleDoneState (.landDone 1 true)).slots.map (·.task.stage) = [.retired] := ⟨rfl, rfl⟩

/-- Non-vacuity for `deliver_needs_done`, `deliver_once`, `deliverDone_stage`, and `deliver_never_retires`:
    delivering done slot 1 with empty `pr` and not running emits `Act.startDeliver 1`, and `deliverDone` sets `pr` without changing stage. -/
example : sampleDoneState.find 1 = some sampleDoneSlot ∧
    sampleDoneSlot.task.stage = .done ∧
    sampleDoneSlot.pr.isEmpty = true ∧
    (1, Member.deliver) ∉ sampleDoneState.running ∧
    Act.startDeliver 1 ∈ (verb sampleDoneState (.deliver 1)).acts ∧
    (memberDone sampleDoneState (.deliverDone 1 "pr-1")).slots.map (fun x => (x.task.stage, x.pr)) =
      [(.done, "pr-1")] := by
  refine ⟨rfl, rfl, rfl, by simp [sampleDoneState], ?_, rfl⟩
  · simp [verb, sampleDoneState, State.find, sampleDoneSlot]

end LungSpec.Steward
