import LungSpec.Steward
/-! # The chief's verbs, as a pure step (decision 0007: the decisions leave the handler)

The chief takes asks into its own record, hands each to a steward, has the result verified, holds a decision for the principal, and
closes the ask. `impl/Lung/Chief.lean` decided all of that inside I/O code. The decisions are here, pure: `verb` returns the new
state, a symbolic reply and the acts to perform; `memberDone` is what a finished steward or validator changes; `resolve` is what the
principal's answer changes. Every stage change goes through the proved ladder, so rung-fleet props 3, 6 and 7 hold of the code that runs:

* an ask is taken only with an Intent and a Done when (never guessed), and only while the record has room;
* an ask is closed (retired) only by consuming proof that its work **landed** (the handler's git check is an input);
* a verified ask is `done` only on a validator's pass; a verb never marks anything done;
* a steward is restarted at most twice; a decision's key is never reused, even after its hold is resolved (`hold_key_never_reused`); a hold is left only by the principal's resolution.
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.Chief
open LungSpec

structure Item where
  issue     : Nat
  task      : Task               -- stage, hold key, the steward
  hasReport : Bool := false      -- the steward has reported
  restarts  : Nat := 0           -- times the steward was started again after it ended without finishing

inductive Member | steward | validator
  deriving DecidableEq

/-- Equality by cases: the derived one compares constructor indices (boxed numbers that are counted and released); this is a branch. -/
def Member.beq : Member → Member → Bool
  | .steward, .steward => true
  | .validator, .validator => true
  | _, _ => false

/-- The same for a stage (the verbs compare it with `==`). -/
def Stage.beq : Stage → Stage → Bool
  | .spawned, .spawned | .assigned, .assigned | .active, .active | .held, .held
  | .stalled, .stalled | .done, .done | .failed, .failed | .retired, .retired => true
  | _, _ => false

instance : BEq Stage := ⟨Stage.beq⟩
instance : LawfulBEq Stage where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | (simp [BEq.beq, Stage.beq] at h)
  rfl {a} := by cases a <;> rfl

instance : BEq Member := ⟨Member.beq⟩
instance : LawfulBEq Member where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | (simp [BEq.beq, Member.beq] at h)
  rfl {a} := by cases a <;> rfl

structure State where
  maxItems : Nat
  items    : List Item
  running  : List (Nat × Member)
  /-- The next hold key. It only rises, and is above every key any hold has ever had (not only the live ones): the handler reloads it as the
  maximum over **all** hold records of the queue journal, plus one. -/
  nextKey  : Nat

/-- Work in flight: handed on and not yet finished, validated or stopped (a held ask waits for the principal, a done one for authority). -/
def inFlightStage : Stage → Bool
  | .assigned | .active | .stalled => true
  | .spawned | .held | .done | .failed | .retired => false

-- no `simp [inFlightStage]`: unfolding its match generates a splitter, and a compiled splitter is rc the cgate counts
theorem inFlightStage_assigned : inFlightStage .assigned = true := rfl
theorem inFlightStage_active : inFlightStage .active = true := rfl
theorem inFlightStage_stalled : inFlightStage .stalled = true := rfl
theorem inFlightStage_spawned : inFlightStage .spawned = false := rfl
theorem inFlightStage_held : inFlightStage .held = false := rfl
theorem inFlightStage_done : inFlightStage .done = false := rfl
theorem inFlightStage_failed : inFlightStage .failed = false := rfl
theorem inFlightStage_retired : inFlightStage .retired = false := rfl

/-- The items that count toward the cap: those in flight. The record itself is unbounded; held, done, failed and retired items are history. -/
def State.inFlight (s : State) : Nat := s.items.countP fun i => inFlightStage i.task.stage

/-- The running total of `flightGo`: a machine word, so that counting releases no number (the cgate counts reference-count operations). -/
def flightGo : List Item → UInt64 → UInt64
  | [], a => a
  | i :: r, a => flightGo r (if inFlightStage i.task.stage then a + 1 else a)

/-- The number of items in flight, as the handler computes it. -/
def flightCount (l : List Item) : UInt64 := flightGo l 0

theorem flightGo_toNat (l : List Item) (a : UInt64) (h : a.toNat + l.length < 2 ^ 64) :
    (flightGo l a).toNat = a.toNat + l.countP fun i => inFlightStage i.task.stage := by
  induction l generalizing a with
  | nil => simp [flightGo]
  | cons i r ih =>
    simp only [List.length_cons] at h
    by_cases hf : inFlightStage i.task.stage = true
    · have h1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have e : flightGo (i :: r) a = flightGo r (a + 1) := by simp [flightGo, hf]
      rw [e, ih _ (by omega), h1, List.countP_cons_of_pos (by simpa using hf)]; omega
    · have e : flightGo (i :: r) a = flightGo r a := by simp [flightGo, hf]
      rw [e, ih _ (by omega), List.countP_cons_of_neg (by simpa using hf)]

/-- The cap's test, with the record's length bounded (it lives in memory). -/
theorem flightCount_toNat (l : List Item) (h : l.length < 2 ^ 64) :
    (flightCount l).toNat = l.countP fun i => inFlightStage i.task.stage := by
  have := flightGo_toNat l 0 (by simpa using h); simpa [flightCount] using this

def State.find (s : State) (n : Nat) : Option Item := s.items.find? (·.issue == n)
def stewardOf (n : Nat) : Nat := n * 10 + 1
def validatorOf (n : Nat) : Nat := n * 10 + 7

/-- Edit item `n`. A hold (`bump := 1`; it took the key `nextKey`) also moves the counter past it in the same update of the state; every other edit leaves it. -/
def State.modify (s : State) (n : Nat) (f : Item → Item) (bump : Nat := 0) : State :=
  { s with items := s.items.map fun x => if x.issue == n then f x else x, nextKey := s.nextKey + bump }
def State.start (s : State) (n : Nat) (m : Member) : State := { s with running := s.running ++ [(n, m)] }
def State.finish (s : State) (n : Nat) (m : Member) : State := { s with running := s.running.filter (fun x => x != (n, m)) }

inductive Verb
  | take (issue : Nat) (inLedger intentGiven doneGiven : Bool)
  | startSteward (n : Nat)
  | steer (n : Nat) (msgGiven : Bool)
  | verify (n : Nat)
  | askPrincipal (n : Nat) (questionGiven : Bool)
  | close (n : Nat) (landed : Bool)
  | list
  | read (n : Nat)

inductive Reply
  | alreadyTaken (n : Nat)
  | refusedCap
  | noSuchAsk (n : Nat)
  | refusedIncomplete (intentMissing : Bool)
  | taken (n : Nat)
  | notInRecord (n : Nat)
  | refusedRunning (n : Nat)
  | refusedStage (n : Nat) (st : Stage)
  | refusedRestarts (n k : Nat)
  | started (n steward : Nat)
  | refusedNotRunning (n : Nat) (st : Stage)
  | needsMessage
  | steerQueued (n : Nat)
  | refusedVerify (n : Nat) (st : Stage) (reportMissing : Bool)
  | validating (n : Nat)
  | needsQuestion
  | held (n key : Nat)
  | refusedNotLanded (n : Nat)
  | closed (n : Nat)
  | listed
  | shown (n : Nat)

inductive Act
  | startSteward (n : Nat)
  | startValidator (n : Nat)
  | queueSteer (n : Nat)
  | postDecision (n key : Nat)
  | noteClosed (n : Nat)

/-- What a verb returns: the new state, the symbolic reply and the acts to perform. One flat record (one allocation), where a nested
pair `State × Reply × List Act` was two. -/
structure Out where
  state : State
  reply : Reply
  acts  : List Act

def verb (s : State) : Verb → Out
  | .take n inLedger intentGiven doneGiven =>
    if (s.find n).isSome then ⟨s, .alreadyTaken n, []⟩
    else if s.maxItems ≤ (flightCount s.items).toNat then ⟨s, .refusedCap, []⟩
    else if !inLedger then ⟨s, .noSuchAsk n, []⟩
    else
      let brief : Brief := { goal := if intentGiven then some 1 else none, doneWhen := if doneGiven then some 1 else none,
                             delivery := some .pullRequest, autonomy := some .editAndCommit }
      match ({ stage := .spawned } : Task).step (.assign brief) with
      | none => ⟨s, .refusedIncomplete (!intentGiven), []⟩
      | some t => ⟨{ s with items := s.items ++ [{ issue := n, task := t }] }, .taken n, []⟩
  | .startSteward n =>
    match s.find n with
    | none => ⟨s, .notInRecord n, []⟩
    | some it =>
      if s.running.any (· == (n, Member.steward)) then ⟨s, .refusedRunning n, []⟩
      else
        let restart := it.task.stage == .active
        if it.task.stage ≠ .assigned && !restart then ⟨s, .refusedStage n it.task.stage, []⟩
        else if restart && 2 ≤ it.restarts then ⟨s, .refusedRestarts n it.restarts, []⟩
        else
          match it.task.stage with
          | .assigned =>
            match it.task.step (.activate (stewardOf n)) with
            | none => ⟨s, .refusedStage n it.task.stage, []⟩
            | some t => ⟨(s.modify n fun x => { x with task := t }).start n .steward, .started n (stewardOf n), [.startSteward n]⟩
          | _ => ⟨(s.modify n fun x => { x with restarts := x.restarts + 1 }).start n .steward, .started n (stewardOf n), [.startSteward n]⟩
  | .steer n msgGiven =>
    match s.find n with
    | none => ⟨s, .notInRecord n, []⟩
    | some it =>
      if !msgGiven then ⟨s, .needsMessage, []⟩
      else if it.task.stage ≠ .active || !(s.running.any (· == (n, Member.steward))) then ⟨s, .refusedNotRunning n it.task.stage, []⟩
      else ⟨s, .steerQueued n, [.queueSteer n]⟩
  | .verify n =>
    match s.find n with
    | none => ⟨s, .notInRecord n, []⟩
    | some it =>
      if it.task.stage ≠ .active || !it.hasReport then ⟨s, .refusedVerify n it.task.stage (!it.hasReport), []⟩
      else ⟨s.start n .validator, .validating n, [.startValidator n]⟩
  | .askPrincipal n questionGiven =>
    match s.find n with
    | none => ⟨s, .notInRecord n, []⟩
    | some it =>
      if !questionGiven then ⟨s, .needsQuestion, []⟩
      else
        let k := s.nextKey
        -- an active ask is held (the ladder's `held` stage); a verified (`done`) ask keeps its stage and carries the keyed decision
        let stepped : Option Task := if it.task.stage == .done then some { it.task with key := some k } else it.task.step (.hold k)
        match stepped with
        | none => ⟨s, .refusedStage n it.task.stage, []⟩
        | some t => ⟨s.modify n (fun x => { x with task := t }) 1, .held n k, [.postDecision n k]⟩
  | .close n landed =>
    match s.find n with
    | none => ⟨s, .notInRecord n, []⟩
    | some it =>
      if it.task.stage == .done && !landed then ⟨s, .refusedNotLanded n, []⟩
      else
        match it.task.step (.retire (some .merged)) with
        | none => ⟨s, .refusedStage n it.task.stage, []⟩
        | some t => ⟨s.modify n fun x => { x with task := t }, .closed n, [.noteClosed n]⟩
  | .list => ⟨s, .listed, []⟩
  | .read n => match s.find n with | none => ⟨s, .notInRecord n, []⟩ | some _ => ⟨s, .shown n, []⟩

inductive MemberEv
  | stewardDone (n : Nat) (diedWithoutReport : Bool)
  | validatorDone (n : Nat) (pass : Bool)

/-- A member finished. A steward that died without reporting changes nothing (it may be started again, twice); one that reported is
recorded as having reported; a validator's pass (never the steward's) is the only way an ask becomes done. -/
def memberDone (s : State) : MemberEv → State
  | .stewardDone n died =>
    let s := s.finish n .steward
    if died then s else s.modify n fun x => { x with hasReport := true }
  | .validatorDone n pass =>
    let s := s.finish n .validator
    if pass then s.modify n fun x => { x with task := (x.task.step (.complete (validatorOf n) .validator true)).getD x.task } else s

/-- The principal's resolution for item `n`'s hold arrived. A held ask goes back to active; a done ask just loses its decision. -/
def resolve (s : State) (n : Nat) : State :=
  s.modify n fun x =>
    match x.task.stage, x.task.key with
    | .done, some _ => { x with task := { x.task with key := none } }
    | .held, some k => { x with task := (x.task.step (.resolve k)).getD x.task }
    | _, _ => x

/-! ## The chief's rules, of the code that runs -/

theorem mem_modify (s : State) (n : Nat) (f : Item → Item) (it' : Item) (h : it' ∈ (s.modify n f).items) :
    ∃ it ∈ s.items, (it.issue ≠ n ∧ it' = it) ∨ (it.issue = n ∧ it' = f it) := by
  simp only [State.modify, List.mem_map] at h
  obtain ⟨it, hs, rfl⟩ := h
  refine ⟨it, hs, ?_⟩
  by_cases hid : it.issue == n
  · right; exact ⟨by simpa using hid, by simp [hid]⟩
  · left; exact ⟨by simpa using hid, by simp [hid]⟩

theorem start_inFlight (s : State) (n : Nat) (m : Member) : (s.start n m).inFlight = s.inFlight := rfl

theorem eq_of_nodup_map (l : List Item) (hu : (l.map (·.issue)).Nodup) (a b : Item) (ha : a ∈ l) (hb : b ∈ l) (h : a.issue = b.issue) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (h ▸ List.mem_map_of_mem hb') hu.1
    · exact absurd (h ▸ List.mem_map_of_mem ha') hu.1
    · exact ih hu.2 ha' hb'

/-- Editing the one item `n` (issues are unique) so that it is in flight afterwards only if it was before never raises the count in flight. -/
theorem modify_inFlight_le (s : State) (n : Nat) (f : Item → Item) (bump : Nat) (it : Item) (hu : (s.items.map (·.issue)).Nodup)
    (hf : s.find n = some it) (h : inFlightStage (f it).task.stage = true → inFlightStage it.task.stage = true) :
    (s.modify n f bump).inFlight ≤ s.inFlight := by
  have hs := List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [State.inFlight, State.modify, List.countP_map]
  apply List.countP_mono_left
  intro x hx hp
  by_cases hxn : x.issue = n
  · have hin : it.issue = n := by simpa using hs
    have : x = it := eq_of_nodup_map _ hu x it hx hm (by rw [hxn, hin])
    subst this
    simp only [Function.comp, hxn, ite_true, beq_self_eq_true] at hp
    exact h hp
  · simpa [Function.comp, hxn] using hp

set_option linter.unusedSimpArgs false in
/-- **The cap counts work in flight, not the record.** From a record with unique issues, no verb takes the number of items in flight past the cap. A hold's
resolution (`resolve`) is the principal's act and may put a held ask back in flight; `take` then refuses until the count is under the cap again. -/
theorem verb_cap (s : State) (hl : s.items.length < 2 ^ 64) (hu : (s.items.map (·.issue)).Nodup) (hc : s.inFlight ≤ s.maxItems) (v : Verb) :
    (verb s v).state.inFlight ≤ s.maxItems := by
  cases v <;> simp only [verb]
  all_goals repeat' split
  all_goals try dsimp only
  all_goals try simp only [start_inFlight]
  all_goals try exact hc
  all_goals try (
    unfold State.inFlight at *
    simp only [flightCount_toNat _ hl, List.countP_append] at *
    refine Nat.le_trans (Nat.add_le_add_left (List.countP_le_length) _) ?_
    simp only [List.length_singleton]
    omega)
  all_goals (
    refine Nat.le_trans (modify_inFlight_le _ _ _ _ _ hu (by assumption) ?_) hc
    · intro hp
      cases hst : (‹Item›).task.stage <;> simp_all [Task.step, inFlightStage_assigned, inFlightStage_active, inFlightStage_stalled, inFlightStage_spawned, inFlightStage_held, inFlightStage_done, inFlightStage_failed, inFlightStage_retired]
      all_goals (subst_vars; simp [inFlightStage_assigned, inFlightStage_active, inFlightStage_stalled, inFlightStage_spawned, inFlightStage_held, inFlightStage_done, inFlightStage_failed, inFlightStage_retired] at *))


/-- **An ask is taken only with an Intent and a Done when.** -/
theorem take_needs_complete_ask (s : State) (n : Nat) (l i d : Bool) (st : State) (acts : List Act)
    (h : verb s (.take n l i d) = ⟨st, .taken n, acts⟩) : i = true ∧ d = true := by
  cases i <;> cases d <;> simp [verb, Task.step, Brief.complete] at h ⊢
  all_goals (repeat' split at h) <;> simp_all

/-- The steward and the validator of an ask are different actors. -/
theorem validator_not_steward (n : Nat) : validatorOf n ≠ stewardOf n := by unfold validatorOf stewardOf; omega

theorem retire_from (t : Task) (p : Option LandedProof) (t' : Task) (h : t.step (.retire p) = some t') :
    t.stage = .done ∨ t.stage = .failed := by
  cases hs : t.stage <;> cases p <;> simp [Task.step, hs] at h ⊢

theorem mod_cases (s : State) (n : Nat) (f : Item → Item) (it' : Item) (h : it' ∈ (s.modify n f).items) :
    ∃ it ∈ s.items, (it.issue ≠ n ∧ it' = it) ∨ (it.issue = n ∧ it' = f it) := mem_modify s n f it' h

/-- **An ask is closed (retired) only with proof that its work landed.** The `closed` reply happens only for an ask a validator passed
(done) whose landing was proved, or one already failed; a verified ask whose work is still on a branch is refused. -/
theorem close_needs_landed (s : State) (n : Nat) (landed : Bool) (st : State) (acts : List Act)
    (h : verb s (.close n landed) = ⟨st, .closed n, acts⟩) :
    ∃ it ∈ s.items, it.issue = n ∧ (it.task.stage = .failed ∨ (it.task.stage = .done ∧ landed = true)) := by
  simp only [verb] at h
  cases hf : s.find n with
  | none => simp [hf] at h
  | some it =>
    simp only [hf] at h
    have hmem : it ∈ s.items := List.mem_of_find?_eq_some hf
    have hid : it.issue = n := by simpa using List.find?_some hf
    by_cases hd : it.task.stage == .done && !landed
    · simp [hd] at h
    · cases hs : it.task.step (.retire (some .merged)) with
      | none => simp [hd, hs] at h
      | some t =>
        refine ⟨it, hmem, hid, ?_⟩
        have hr := retire_from _ _ _ hs
        rcases hr with hr | hr
        · right; refine ⟨hr, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd
          by_cases hl : landed = true
          · exact hl
          · exact absurd ⟨hr, by simpa using hl⟩ hd
        · left; exact hr

/-- **A decision's key is the counter.** Any verb that holds takes `nextKey` and moves the counter past it. -/
theorem hold_key_fresh (s : State) (v : Verb) (st : State) (n k : Nat) (acts : List Act)
    (h : verb s v = ⟨st, .held n k, acts⟩) : k = s.nextKey ∧ st.nextKey = k + 1 := by
  cases v <;> simp only [verb] at h
  all_goals repeat' split at h
  all_goals first | (simp at h; done) | skip
  all_goals (simp at h; obtain ⟨hs, hk, _⟩ := h; subst hs; exact ⟨by omega, by simp [State.modify]; omega⟩)

/-! ### A hold key is never reused

Over any sequence of verbs, member events and resolutions, the keys that holds are given are pairwise different, and all of them differ from
every key the state started with. The state carries the counter (`nextKey`), so a resolved hold does not free its number. The invariant:
every key in the record is below the counter. -/

/-- Every hold key in the record is below the counter. -/
def State.KeysBelow (s : State) : Prop := ∀ it ∈ s.items, ∀ k, it.task.key = some k → k < s.nextKey

/-- A task step keeps its key, or is the hold that gives it. -/
theorem step_key (t t' : Task) (ev : Ev) (h : t.step ev = some t') (k : Nat) (hk : t'.key = some k) : t.key = some k ∨ ev = .hold k := by
  cases ev <;> cases hr : t.stage <;> simp [Task.step, hr] at h <;> grind

theorem keysBelow_modify (s : State) (n : Nat) (f : Item → Item) (N : Nat) (hs : ∀ it ∈ s.items, ∀ k, it.task.key = some k → k < N)
    (hf : ∀ it ∈ s.items, ∀ k, (f it).task.key = some k → k < N) :
    ∀ it ∈ (s.modify n f).items, ∀ k, it.task.key = some k → k < N := by
  intro it hit k hk
  obtain ⟨x, hx, hc⟩ := mem_modify s n f it hit
  rcases hc with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h] at hk; exact hs x hx k hk
  · rw [h] at hk; exact hf x hx k hk

/-- An edit that keeps every task, or replaces the edited item's task by one whose key is below the counter, keeps the invariant. -/
theorem keysBelow_modify_task (s : State) (hs : s.KeysBelow) (n : Nat) (t : Task) (N : Nat) (hN : s.nextKey ≤ N)
    (ht : ∀ k, t.key = some k → k < N) (g : Item → Item) (hg : ∀ x, (g x).task = x.task ∨ (g x).task = t) :
    ∀ it ∈ (s.modify n g).items, ∀ k, it.task.key = some k → k < N := by
  apply keysBelow_modify s n g N (fun it hit k hk => Nat.lt_of_lt_of_le (hs it hit k hk) hN)
  intro it hit k hk
  rcases hg it with h | h
  · rw [h] at hk; exact Nat.lt_of_lt_of_le (hs it hit k hk) hN
  · rw [h] at hk; exact ht k hk

theorem find_mem {s : State} {n : Nat} {it : Item} (h : s.find n = some it) : it ∈ s.items := List.mem_of_find?_eq_some h

/-- A verb never lowers the counter and keeps every key in the record below it. -/
theorem verb_keys (s : State) (hs : s.KeysBelow) (v : Verb) :
    s.nextKey ≤ (verb s v).state.nextKey ∧ (verb s v).state.KeysBelow := by
  -- the task a step of an existing item produces carries only keys below the counter, unless the step is a hold
  have below : ∀ (it : Item), it ∈ s.items → ∀ (ev : Ev) (t : Task), it.task.step ev = some t → (∀ k, ev ≠ .hold k) →
      ∀ k, t.key = some k → k < s.nextKey := by
    intro it hit ev t h hne k hk
    rcases step_key _ _ _ h k hk with h1 | h1
    · exact hs it hit k h1
    · exact absurd h1 (hne k)
  have setTask : ∀ (n : Nat) (t : Task) (N : Nat), s.nextKey ≤ N → (∀ k, t.key = some k → k < N) →
      ∀ it ∈ (s.modify n fun x => { x with task := t }).items, ∀ k, it.task.key = some k → k < N :=
    fun n t N hN ht => keysBelow_modify_task s hs n t N hN ht _ (fun _ => Or.inr rfl)
  cases v <;> simp only [verb]
  all_goals repeat' split
  all_goals first | exact ⟨Nat.le_refl _, hs⟩ | skip
  -- take: the new item's task comes from `assign`, which sets no key
  · rename_i heq
    refine ⟨Nat.le_refl _, ?_⟩
    intro it hit k hk
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact hs it hit k hk
    · simp [Task.step] at heq
      obtain ⟨_, rfl⟩ := heq
      simp at hk
  -- start_steward: the first start (activate)
  · have hit := find_mem (by assumption)
    exact ⟨Nat.le_refl _, setTask _ _ _ (Nat.le_refl _) (below _ hit _ _ (by assumption) (fun _ => by simp))⟩
  -- start_steward: a restart changes no task
  · have hit := find_mem (by assumption)
    exact ⟨Nat.le_refl _, keysBelow_modify_task s hs _ _ s.nextKey (Nat.le_refl _) (hs _ hit) _ (fun _ => Or.inl rfl)⟩
  -- ask_principal: the key is the counter, and the counter moves past it
  · rename_i heq
    have hit := find_mem (by assumption)
    refine ⟨Nat.le_succ _, ?_⟩
    apply setTask _ _ (s.nextKey + 1) (Nat.le_succ _)
    intro k hk
    split at heq
    · simp at heq; subst heq; simp at hk; omega
    · rcases step_key _ _ _ heq k hk with h | h
      · exact Nat.lt_succ_of_lt (hs _ hit k h)
      · simp at h; omega
  -- close: retire sets no key
  · have hit := find_mem (by assumption)
    exact ⟨Nat.le_refl _, setTask _ _ _ (Nat.le_refl _) (below _ hit _ _ (by assumption) (fun _ => by simp))⟩

/-- A step that is not a hold, or its refusal (the task unchanged), carries no key the task did not have. -/
theorem getD_step_key (t : Task) (ev : Ev) (hne : ∀ k, ev ≠ .hold k) (k : Nat) (hk : ((t.step ev).getD t).key = some k) : t.key = some k := by
  cases h : t.step ev with
  | none => simpa [h] using hk
  | some t' =>
    rw [h] at hk
    rcases step_key t t' ev h k hk with h1 | h1
    · exact h1
    · exact absurd h1 (hne k)

/-- A finished member leaves the counter alone and keeps every key below it. -/
theorem memberDone_keys (s : State) (hs : s.KeysBelow) (ev : MemberEv) :
    (memberDone s ev).nextKey = s.nextKey ∧ (memberDone s ev).KeysBelow := by
  cases ev with
  | stewardDone n died =>
    simp only [memberDone, State.finish]
    by_cases hd : died = true
    · simp only [hd, ite_true]; exact ⟨by first | rfl | trivial, hs⟩
    · simp only [hd, Bool.false_eq_true, ite_false]
      exact ⟨by first | rfl | trivial, keysBelow_modify _ n _ s.nextKey hs fun it hit k hk => hs it hit k hk⟩
  | validatorDone n pass =>
    simp only [memberDone, State.finish]
    by_cases hp : pass = true
    · simp only [hp, ite_true]
      refine ⟨by first | rfl | trivial, keysBelow_modify _ n _ s.nextKey hs fun it hit k hk => hs it hit k (getD_step_key _ _ (fun _ => by simp) k hk)⟩
    · simp only [hp, Bool.false_eq_true, ite_false]; exact ⟨by first | rfl | trivial, hs⟩

/-- The principal's resolution leaves the counter alone and keeps every key below it. -/
theorem resolve_keys (s : State) (hs : s.KeysBelow) (n : Nat) : (resolve s n).nextKey = s.nextKey ∧ (resolve s n).KeysBelow := by
  refine ⟨rfl, keysBelow_modify s n _ s.nextKey hs ?_⟩
  intro it hit k hk
  apply hs it hit k
  split at hk
  · simp at hk
  · exact getD_step_key _ _ (fun _ => by simp) k hk
  · exact hk

/-- What can happen to the chief's state: a verb, a member's result, the principal's resolution. -/
inductive Op
  | ofVerb (v : Verb)
  | ofMember (ev : MemberEv)
  | ofResolve (n : Nat)

/-- One operation: the new state and the key a hold was given, if the operation made one. -/
def Op.apply (s : State) : Op → State × Option Nat
  | .ofVerb v => ((verb s v).state, match (verb s v).reply with | .held _ k => some k | _ => none)
  | .ofMember ev => (memberDone s ev, none)
  | .ofResolve n => (Chief.resolve s n, none)

/-- A run of operations: the final state and, in order, the keys the holds were given. -/
def run (s : State) : List Op → State × List Nat
  | [] => (s, [])
  | op :: ops => ((run (op.apply s).1 ops).1, ((op.apply s).2).toList ++ (run (op.apply s).1 ops).2)

theorem Op.apply_keys (s : State) (hs : s.KeysBelow) (op : Op) :
    (op.apply s).1.KeysBelow ∧ s.nextKey ≤ (op.apply s).1.nextKey ∧
    ∀ k, (op.apply s).2 = some k → k = s.nextKey ∧ (op.apply s).1.nextKey = k + 1 := by
  cases op with
  | ofVerb v =>
    obtain ⟨hn, hb⟩ := verb_keys s hs v
    refine ⟨hb, hn, ?_⟩
    intro k hk
    simp only [Op.apply] at hk ⊢
    cases hv : verb s v with
    | mk st reply acts =>
      rw [hv] at hk hn
      cases reply <;> simp at hk
      rename_i n k'
      subst hk
      exact hold_key_fresh s v st n _ acts hv
  | ofMember ev =>
    obtain ⟨hn, hb⟩ := memberDone_keys s hs ev
    exact ⟨hb, hn ▸ Nat.le_refl _, by simp [Op.apply]⟩
  | ofResolve n =>
    obtain ⟨hn, hb⟩ := resolve_keys s hs n
    exact ⟨hb, hn ▸ Nat.le_refl _, by simp [Op.apply]⟩

/-- **A hold key is never reused.** Over any sequence of verbs, members' results and resolutions, starting from a state whose keys are all
below its counter (a fresh record, or one reloaded with the counter above every hold the journal has ever recorded), the keys the holds are
given are pairwise different, every one is at least the starting counter (so none is a key of the starting record, live or resolved), and a
resolved hold's number is not given again. This is what lets a stale resolution (`resolutions/KEY.txt`) never meet a new hold. -/
theorem hold_key_never_reused (s : State) (hs : s.KeysBelow) (ops : List Op) :
    (run s ops).2.Nodup ∧ (∀ k ∈ (run s ops).2, s.nextKey ≤ k ∧ ∀ it ∈ s.items, it.task.key ≠ some k) := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons op ops ih =>
    obtain ⟨hb, hn, hk⟩ := Op.apply_keys s hs op
    obtain ⟨hnd, hge⟩ := ih (op.apply s).1 hb
    simp only [run]
    refine ⟨?_, ?_⟩
    · cases h : (op.apply s).2 with
      | none => simpa using hnd
      | some k =>
        obtain ⟨hk1, hk2⟩ := hk k h
        simp only [Option.toList_some, List.singleton_append, List.nodup_cons]
        refine ⟨fun hmem => ?_, hnd⟩
        have := (hge k hmem).1
        omega
    · intro k hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hm | hm
      · cases h : (op.apply s).2 with
        | none => simp [h] at hm
        | some k' =>
          rw [h] at hm
          simp at hm
          subst hm
          have hk1 := (hk k h).1
          exact ⟨by omega, fun it hit hkey => by have := hs it hit k hkey; omega⟩
      · have := (hge k hm).1
        exact ⟨by omega, fun it hit hkey => by have := hs it hit k hkey; omega⟩

/-- **A steward is started again only while it has restarts left.** An active ask whose steward is gone is restarted only if it was
restarted fewer than twice before, so a steward that keeps dying ends with the principal, not in a loop. -/
theorem restart_guard (s : State) (n sid : Nat) (st : State) (acts : List Act)
    (h : verb s (.startSteward n) = ⟨st, .started n sid, acts⟩) (it : Item) (hf : s.find n = some it) (ha : it.task.stage = .active) :
    it.restarts < 2 := by
  simp only [verb, hf] at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  all_goals simp_all
  all_goals omega

/-- **An ask is done only on a validator's pass.** After a member finishes, an ask is done only if it already was, or it was active and
a validator (never the steward) passed it. -/
theorem memberDone_done (s : State) (ev : MemberEv) (it' : Item) (hs : it' ∈ (memberDone s ev).items) (hd : it'.task.stage = .done) :
    (∃ it ∈ s.items, it.issue = it'.issue ∧ it.task.stage = .done) ∨
    (∃ it ∈ s.items, it.issue = it'.issue ∧ it.task.stage = .active ∧ ev = .validatorDone it'.issue true) := by
  cases ev with
  | stewardDone n died =>
    left
    simp only [memberDone, State.finish] at hs
    by_cases hc : died = true
    · simp only [hc, ite_true] at hs; exact ⟨it', hs, rfl, hd⟩
    · simp only [hc, Bool.false_eq_true, ite_false] at hs
      obtain ⟨it, hit, hcase⟩ := mod_cases _ n _ it' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, hit, rfl, hd⟩
  | validatorDone n pass =>
    simp only [memberDone, State.finish] at hs
    by_cases hp : pass = true
    · simp only [hp, ite_true] at hs
      obtain ⟨it, hit, hcase⟩ := mod_cases _ n _ it' hs
      rcases hcase with ⟨_, rfl⟩ | ⟨hid, rfl⟩
      · left; exact ⟨_, hit, rfl, hd⟩
      · rcases Steward.getD_step it.task (.complete (validatorOf n) .validator true) with h | ⟨t', ht', hg⟩
        · left; refine ⟨it, hit, rfl, ?_⟩; simp only [] at hd; rw [h] at hd; exact hd
        · right
          simp only [] at hd; rw [hg] at hd
          have := done_needs_disjoint_validator ht' hd
          exact ⟨it, hit, rfl, this.1, by simp [hp, hid]⟩
    · have hp' : pass = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false] at hs
      left; exact ⟨it', hs, rfl, hd⟩


/-! ## Non-vacuity witnesses -/

private def sampleBrief : Brief :=
  { goal := some 1, doneWhen := some 1, delivery := some .pullRequest, autonomy := some .editAndCommit }

private def sampleAssigned : Item :=
  { issue := 1, task := { stage := .assigned, brief := some sampleBrief } }

private def sampleActive : Item :=
  { issue := 1, task := { stage := .active, author := some (stewardOf 1), brief := some sampleBrief }, restarts := 1 }

private def sampleDone : Item :=
  { issue := 2, task := { stage := .done, author := some (stewardOf 2), brief := some sampleBrief }, hasReport := true }

private def sampleEmpty : State :=
  { maxItems := 1, items := [], running := [], nextKey := 0 }

private def sampleActiveState : State :=
  { maxItems := 2, items := [sampleActive], running := [], nextKey := 0 }

private def sampleDoneState : State :=
  { maxItems := 2, items := [sampleDone], running := [], nextKey := 0 }

/-- Non-vacuity for `flightCount_toNat` and `flightGo_toNat`: length < 2^64 and mixed in-flight / non-in-flight stages. -/
example : ([sampleAssigned, sampleDone].length < 2 ^ 64) ∧
    (flightCount [sampleAssigned, sampleDone]).toNat = 1 := by decide

/-- Non-vacuity for `find_mem`, `eq_of_nodup_map`, and `modify_inFlight_le`: unique issues, found item, and non-increasing `inFlight`. -/
example : (sampleActiveState.items.map (·.issue)).Nodup ∧
    sampleActiveState.find 1 = some sampleActive ∧
    (sampleActiveState.modify 1 (fun x => { x with hasReport := true })).inFlight ≤ sampleActiveState.inFlight := by
  refine ⟨by decide, rfl, by decide⟩

/-- Non-vacuity for `verb_cap` and `take_needs_complete_ask`: `take` with complete ask under cap succeeds and keeps `inFlight ≤ maxItems`. -/
example : sampleEmpty.inFlight ≤ sampleEmpty.maxItems ∧
    (verb sampleEmpty (.take 1 true true true)).reply = .taken 1 ∧
    (verb sampleEmpty (.take 1 true true true)).state.inFlight ≤ sampleEmpty.maxItems := by
  refine ⟨by decide, rfl, by decide⟩

/-- Non-vacuity for `close_needs_landed` and `retire_from`: closing a `done` ask succeeds when `landed = true` and refuses when `landed = false`. -/
example : (verb sampleDoneState (.close 2 true)).reply = .closed 2 ∧
    (verb sampleDoneState (.close 2 false)).reply = .refusedNotLanded 2 := ⟨rfl, rfl⟩

/-- Non-vacuity for `hold_key_fresh` and `step_key`: `askPrincipal` takes `nextKey = 0` and advances `nextKey` to `1`. -/
example : (verb sampleActiveState (.askPrincipal 1 true)).reply = .held 1 0 ∧
    (verb sampleActiveState (.askPrincipal 1 true)).state.nextKey = 1 := ⟨rfl, rfl⟩

/-- Non-vacuity for `getD_step_key`: a non-hold step (`fail`) on a held task preserves `key = some 0`. -/
example : (({ stage := .held, key := some 0 } : Task).step .fail |>.getD { stage := .held, key := some 0 }).key = some 0 := rfl

/-- Non-vacuity for `hold_key_never_reused`, `verb_keys`, `resolve_keys`, and `Op.apply_keys`:
    starting from `sampleEmpty.KeysBelow`, two holds separated by `resolve` emit distinct keys `[0, 1]`. -/
example : sampleEmpty.KeysBelow ∧
    (run sampleEmpty
      [ .ofVerb (.take 1 true true true)
      , .ofVerb (.startSteward 1)
      , .ofVerb (.askPrincipal 1 true)
      , .ofResolve 1
      , .ofVerb (.askPrincipal 1 true) ]).2 = [0, 1] := by
  refine ⟨fun _ h => by simp [sampleEmpty] at h, rfl⟩

/-- Non-vacuity for `restart_guard`: an active item with `restarts = 1 < 2` and no running steward can be restarted. -/
example : sampleActive.restarts < 2 ∧
    (verb sampleActiveState (.startSteward 1)).reply = .started 1 (stewardOf 1) := ⟨by decide, rfl⟩

/-- Non-vacuity for `memberDone_done`: a validator's pass transitions an active item to `.done`. -/
example : (memberDone sampleActiveState (.validatorDone 1 true)).items.map (fun it => it.task.stage) = [.done] := rfl

end LungSpec.Chief
