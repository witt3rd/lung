import LungSpec.Steward
import LungSpec.InPlace
/-! # The chief's verbs, as a pure step (decision 0007: the decisions leave the handler)

The chief takes asks into its own record, hands each to a steward, has the result verified, holds a decision for the principal, and
closes the ask. `impl/Lung/Chief.lean` decided all of that inside I/O code. The decisions are here, pure: `verb` returns the new
state, a symbolic reply and the acts to perform; `memberDone` is what a finished steward or validator changes; `resolve` is what the
principal's answer changes. Every stage change goes through the proved ladder, so rung-fleet props 3, 6 and 7 hold of the code that runs:

* an ask is taken only with an Intent and a Done when (never guessed), and only while the record has room;
* an ask is closed (retired) only by consuming proof that its work **landed** (the handler's git check is an input);
* a verified ask is `done` only on a validator's pass; a verb never marks anything done;
* a steward is restarted at most twice; a decision's key is fresh; a hold is left only by the principal's resolution. -/
namespace LungSpec.Chief
open LungSpec

structure Item where
  issue     : Nat
  task      : Task               -- stage, hold key, the steward
  hasReport : Bool := false      -- the steward has reported
  restarts  : Nat := 0           -- times the steward was started again after it ended without finishing

inductive Member | steward | validator
  deriving DecidableEq

structure State where
  maxItems : Nat
  items    : List Item
  running  : List (Nat × Member)

def State.find (s : State) (n : Nat) : Option Item := s.items.find? (·.issue == n)
def stewardOf (n : Nat) : Nat := n * 10 + 1
def validatorOf (n : Nat) : Nat := n * 10 + 7

def State.modify (s : State) (n : Nat) (f : Item → Item) : State :=
  { s with items := modifyBy (·.issue == n) f s.items }
def State.start (s : State) (n : Nat) (m : Member) : State := { s with running := snoc (n, m) s.running }
def State.finish (s : State) (n : Nat) (m : Member) : State := { s with running := keepIf (fun x => x != (n, m)) s.running }

/-- The largest hold key in use. A new hold takes the next one, so keys never repeat. -/
def State.maxKey (s : State) : Nat := s.items.foldl (fun m it => max m (it.task.key.getD 0)) 0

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
    else if s.maxItems ≤ s.items.length then ⟨s, .refusedCap, []⟩
    else if !inLedger then ⟨s, .noSuchAsk n, []⟩
    else
      let brief : Brief := { goal := if intentGiven then some 1 else none, doneWhen := if doneGiven then some 1 else none,
                             delivery := some .pullRequest, autonomy := some .editAndCommit }
      match ({ stage := .spawned } : Task).step (.assign brief) with
      | none => ⟨s, .refusedIncomplete (!intentGiven), []⟩
      | some t => ⟨{ s with items := snoc { issue := n, task := t } s.items }, .taken n, []⟩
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
        let k := s.maxKey + 1
        -- an active ask is held (the ladder's `held` stage); a verified (`done`) ask keeps its stage and carries the keyed decision
        let stepped : Option Task := if it.task.stage == .done then some { it.task with key := some k } else it.task.step (.hold k)
        match stepped with
        | none => ⟨s, .refusedStage n it.task.stage, []⟩
        | some t => ⟨s.modify n fun x => { x with task := t }, .held n k, [.postDecision n k]⟩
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
  simp only [State.modify, modifyBy_eq, List.mem_map] at h
  obtain ⟨it, hs, rfl⟩ := h
  refine ⟨it, hs, ?_⟩
  by_cases hid : it.issue == n
  · right; exact ⟨by simpa using hid, by simp [hid]⟩
  · left; exact ⟨by simpa using hid, by simp [hid]⟩

/-- **The record has a cap.** -/
theorem verb_cap (s : State) (hc : s.items.length ≤ s.maxItems) (v : Verb) : (verb s v).state.items.length ≤ s.maxItems := by
  cases v <;> simp only [verb]
  all_goals repeat' split
  all_goals simp_all [State.start, State.modify, snoc_eq, modifyBy_eq, List.length_map]
  all_goals omega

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

/-- **A decision's key is fresh.** A hold takes a key larger than any in use, so a resolution can never be taken for another
question's answer (props 7.3). -/
theorem hold_key_fresh (s : State) (n : Nat) (q : Bool) (st : State) (k : Nat) (acts : List Act)
    (h : verb s (.askPrincipal n q) = ⟨st, .held n k, acts⟩) : k = s.maxKey + 1 := by
  simp only [verb] at h
  cases hf : s.find n with
  | none => simp [hf] at h
  | some it =>
    simp only [hf] at h
    repeat' split at h
    all_goals first | (simp at h; done) | skip
    all_goals (simp at h; obtain ⟨_, hk, _⟩ := h; exact hk.symm)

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

end LungSpec.Chief
