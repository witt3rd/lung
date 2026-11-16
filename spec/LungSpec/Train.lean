/-! # The validation train

N changes racing to land each lose the race and re-validate, so N landings cost about N*(N+1)/2 validations
(decision 0044, roadmap section 9). A train validates the ready changes together once, lands them all on a green
and bisects on a red. This is the pure machine: events in, actions out, nothing wired. -/
namespace LungSpec.Train

abbrev Id := Nat

inductive Verdict
  | green | red
  deriving DecidableEq, Repr

inductive Outcome
  | landed | failed | cancelled
  deriving DecidableEq, Repr

inductive Phase
  | idle
  | validating (run : List Id)
  | pushing (run : List Id)
  deriving DecidableEq, Repr

structure State where
  waiting : List Id := []
  phase : Phase := .idle
  deriving DecidableEq, Repr

inductive Event
  | ready (e : Id)
  | validated (v : Verdict)
  | pushed (ok : Bool)
  | cancel (e : Id)
  deriving DecidableEq, Repr

inductive Action
  | validate (members : List Id)
  | push (members : List Id)
  | report (e : Id) (o : Outcome)
  deriving DecidableEq, Repr

def halves (l : List Id) : List Id × List Id :=
  (l.take (l.length / 2), l.drop (l.length / 2))

def kick (s : State) : State × List Action :=
  match s.phase, s.waiting with
  | .idle, [] => (s, [])
  | .idle, w => ({ waiting := [], phase := .validating w }, [.validate w])
  | _, _ => (s, [])

def reports (run : List Id) (o : Outcome) : List Action :=
  run.map (.report · o)

def step (s : State) (e : Event) : State × List Action :=
  match s.phase, e with
  | _, .ready x => kick { s with waiting := s.waiting ++ [x] }
  | .validating run, .validated .green => ({ s with phase := .pushing run }, [.push run])
  | .validating run, .validated .red =>
    match run with
    | [] => (s, [])
    | [x] => let r := kick { s with phase := .idle }; (r.1, .report x .failed :: r.2)
    | _ => let ab := halves run; ({ waiting := ab.2 ++ s.waiting, phase := .validating ab.1 }, [.validate ab.1])
  | .pushing run, .pushed true => let r := kick { s with phase := .idle }; (r.1, reports run .landed ++ r.2)
  | .pushing run, .pushed false => ({ s with phase := .validating run }, [.validate run])
  | _, .cancel x =>
    if x ∈ s.waiting then ({ s with waiting := s.waiting.erase x }, [.report x .cancelled]) else (s, [])
  | _, _ => (s, [])

def inflight (s : State) : List Id :=
  s.waiting ++ (match s.phase with | .idle => [] | .validating r => r | .pushing r => r)

def arrival : Event → List Id
  | .ready x => [x]
  | _ => []

def reported : List Action → List Id
  | [] => []
  | .report x _ :: t => x :: reported t
  | _ :: t => reported t

def Good (s : State) : Prop :=
  (s.phase = .idle → s.waiting = []) ∧ (∀ r, s.phase = .validating r ∨ s.phase = .pushing r → r ≠ [])


theorem reported_append (a b : List Action) : reported (a ++ b) = reported a ++ reported b := by
  induction a with
  | nil => rfl
  | cons h t ih => cases h <;> simp [reported, ih]

theorem reported_reports (run : List Id) (o : Outcome) : reported (reports run o) = run := by
  induction run with
  | nil => rfl
  | cons h t ih => simp [reports, reported] at ih ⊢; exact ih

/-- Rules out a halving that loses, duplicates or reorders members, or that does not shrink the run: bisecting a
run of two or more gives a non-empty first half strictly shorter than the run, and the halves joined are the run. -/
theorem bisect_shrinks (run : List Id) (h : 2 ≤ run.length) :
    (halves run).1.length < run.length ∧ 0 < (halves run).1.length ∧ (halves run).1 ++ (halves run).2 = run := by
  unfold halves
  refine ⟨?_, ?_, List.take_append_drop _ _⟩ <;> simp [List.length_take] <;> omega

theorem kick_conserve (s : State) :
    ((inflight (kick s).1) ++ reported (kick s).2).Perm (inflight s) := by
  unfold kick
  rcases s with ⟨w, p⟩
  cases p <;> cases w <;> simp [inflight, reported]

/-- Rules out an entry vanishing or being duplicated: after any event, the entries still in flight plus the entries
reported are exactly the entries in flight before plus the one that arrived (as a permutation). -/
theorem conservation (s : State) (e : Event) :
    ((inflight (step s e).1) ++ reported (step s e).2).Perm (inflight s ++ arrival e) := by
  rcases s with ⟨w, p⟩
  cases e with
  | ready x =>
    have := kick_conserve { waiting := w ++ [x], phase := p }
    simp only [step, arrival]
    refine this.trans ?_
    rw [List.perm_iff_count]; intro a
    cases p <;> simp [inflight, List.count_append, List.count_cons] <;> omega
  | validated v =>
    cases p with
    | idle => simp [step, arrival, inflight, reported]
    | pushing r => simp [step, arrival, inflight, reported]
    | validating r =>
      cases v with
      | green => simp [step, arrival, inflight, reported]
      | red =>
        rcases r with _ | ⟨x, _ | ⟨y, t⟩⟩
        · simp [step, arrival, inflight, reported]
        · 
          have := kick_conserve { waiting := w, phase := .idle }
          simp only [step, arrival, reported, List.append_nil]
          rw [List.perm_iff_count] at this ⊢; intro a
          have := this a
          simp [inflight, List.count_append, List.count_cons] at this ⊢; omega
        · have hh := (bisect_shrinks (x :: y :: t) (by simp)).2.2
          simp only [step, arrival, halves, inflight, reported, List.append_nil]
          rw [List.perm_iff_count]; intro a
          have := congrArg (List.count a) hh
          simp only [halves, List.count_append] at this ⊢
          simp [List.count_cons] at this ⊢; omega
  | pushed ok =>
    cases p with
    | idle => simp [step, arrival, inflight, reported]
    | validating r => simp [step, arrival, inflight, reported]
    | pushing r =>
      cases ok with
      | false => simp [step, arrival, inflight, reported]
      | true =>
        have := kick_conserve { waiting := w, phase := .idle }
        simp only [step, arrival, reported_append, reported_reports, List.append_nil]
        rw [List.perm_iff_count] at this ⊢; intro a
        have := this a
        simp [inflight, List.count_append] at this ⊢; omega
  | cancel x =>
    simp only [step, arrival, List.append_nil]
    by_cases hx : x ∈ w
    · simp only [hx, ite_true, reported, inflight]
      have h1 := (List.perm_cons_erase hx).count_eq
      rw [List.perm_iff_count]; intro a
      have := h1 a
      cases p <;> simp [List.count_cons] at this ⊢ <;> omega
    · simp [hx, inflight, reported]


/-- Rules out an entry landing, or a push being ordered, without a green verdict: a `push` action comes only from
a `validated .green` event on exactly the run that was being validated. -/
theorem push_needs_green (s : State) (e : Event) (m : List Id) (h : Action.push m ∈ (step s e).2) :
    s.phase = .validating m ∧ e = .validated .green := by
  rcases s with ⟨w, p⟩
  cases e with
  | ready x => simp [step, kick] at h; split at h <;> simp_all
  | validated v =>
    cases p with
    | idle => simp [step] at h
    | pushing r => simp [step] at h
    | validating r =>
      cases v with
      | green => simp [step] at h; simp [h]
      | red =>
        rcases r with _ | ⟨x, _ | ⟨y, t⟩⟩
        · simp [step] at h
        · simp [step, kick] at h; split at h <;> simp_all
        · simp [step] at h
  | pushed ok =>
    cases p with
    | idle => simp [step] at h
    | validating r => simp [step] at h
    | pushing r =>
      cases ok
      · simp [step] at h
      · simp [step, kick, reports] at h; split at h <;> simp_all
  | cancel x => simp only [step] at h; split at h <;> simp_all

/-- Rules out an entry landing without a green verdict on a train containing it, or landing at any moment other
than the successful push of a run that holds it: a `landed` report comes only from `pushed true` while pushing a run with the entry in it. -/
theorem landed_needs_push (s : State) (e : Event) (x : Id) (h : Action.report x .landed ∈ (step s e).2) :
    ∃ m, s.phase = .pushing m ∧ e = .pushed true ∧ x ∈ m := by
  rcases s with ⟨w, p⟩
  cases e with
  | ready y => simp [step, kick] at h; split at h <;> simp_all
  | validated v =>
    cases p with
    | idle => simp [step] at h
    | pushing r => simp [step] at h
    | validating r =>
      cases v with
      | green => simp [step] at h
      | red =>
        rcases r with _ | ⟨y, _ | ⟨z, t⟩⟩
        · simp [step] at h
        · simp [step, kick] at h; split at h <;> simp_all
        · simp [step] at h
  | pushed ok =>
    cases p with
    | idle => simp [step] at h
    | validating r => simp [step] at h
    | pushing r =>
      cases ok
      · simp [step] at h
      · simp only [step, reports, List.mem_append, List.mem_map] at h
        rcases h with ⟨a, ha, hh⟩ | h
        · cases hh
          exact ⟨r, rfl, rfl, ha⟩
        · simp only [kick] at h
          split at h <;> simp_all
  | cancel y => simp only [step] at h; split at h <;> simp_all

/-- Rules out the machine reaching a stuck or malformed state: an idle machine has nothing waiting (so a waiting
entry is never stranded), and a run being validated or pushed is never empty. Preserved by every event. -/
theorem step_good (s : State) (e : Event) (h : Good s) : Good (step s e).1 := by
  obtain ⟨h1, h2⟩ := h
  rcases s with ⟨w, p⟩
  simp only at h1 h2
  cases e with
  | ready x =>
    cases p with
    | idle => simp [step, kick, Good]
    | validating r => simp [step, kick, Good]; exact h2 r (Or.inl rfl)
    | pushing r => simp [step, kick, Good]; exact h2 r (Or.inr rfl)
  | validated v =>
    cases p with
    | idle => simp [step, Good, h1 rfl]
    | pushing r => simp [step, Good]; exact h2 r (Or.inr rfl)
    | validating r =>
      cases v with
      | green => have := h2 r (Or.inl rfl); simp [step, Good, this]
      | red =>
        rcases r with _ | ⟨x, _ | ⟨y, t⟩⟩
        · exact absurd rfl (h2 [] (Or.inl rfl))
        · simp [step, kick, Good]
          split <;> simp_all
        · simp [step, Good, halves]
  | pushed ok =>
    cases p with
    | idle => simp [step, Good, h1 rfl]
    | validating r => simp [step, Good]; exact h2 r (Or.inl rfl)
    | pushing r =>
      cases ok
      · have := h2 r (Or.inr rfl); simp [step, Good, this]
      · simp [step, kick, Good]
        split <;> simp_all
  | cancel x =>
    simp only [step]
    split
    · cases p <;> simp_all [Good]
    · exact ⟨h1, h2⟩

/-- Rules out a lone failing entry being bisected forever or lost: a red on a train of one reports that entry failed. -/
theorem red_singleton_failed (x : Id) (w : List Id) :
    Action.report x .failed ∈ (step ⟨w, .validating [x]⟩ (.validated .red)).2 := by
  simp [step, kick]

def run (s : State) : List Event → State × List Action
  | [] => (s, [])
  | e :: es => let r := step s e; let t := run r.1 es; (t.1, r.2 ++ t.2)

/-- A scenario that exercises the whole machine: 1 starts a train alone; 2 and 3 arrive while it validates and ride together; the pair is red, so it is bisected: 2 alone is red (failed), 3 alone is green and lands. -/
example : (run {} [.ready 1, .ready 2, .ready 3, .validated .green, .pushed true, .validated .red, .validated .red, .validated .green, .pushed true]).2 = [.validate [1], .push [1], .report 1 .landed, .validate [2, 3], .validate [2], .report 2 .failed, .validate [3], .push [3], .report 3 .landed] := by decide

/-- The base moved under a push (`pushed false`): the same members are validated again, none is reported. -/
example : (run {} [.ready 1, .validated .green, .pushed false, .validated .green, .pushed true]).2 = [.validate [1], .push [1], .validate [1], .push [1], .report 1 .landed] := by decide

/-- Non-vacuity of `cancel`: a waiting entry is reported cancelled and leaves the queue. -/
example : step ⟨[2, 3], .validating [1]⟩ (.cancel 2) = (⟨[3], .validating [1]⟩, [.report 2 .cancelled]) := by decide

/-- A cancel of an entry that is not waiting (here the one being validated) is ignored. -/
example : step ⟨[2, 3], .validating [1]⟩ (.cancel 1) = (⟨[2, 3], .validating [1]⟩, []) := by decide

/-- A stale event is ignored: a verdict when idle changes nothing and says nothing. -/
example : step {} (.validated .green) = ({}, []) := by decide

/-- Rules out a stale or foreign event doing anything: a verdict or a push result that no phase is waiting for
(verdict or push when idle, push result while validating) leaves the state as it was and emits no action. -/
theorem ignored_events_change_nothing (s : State) :
    (s.phase = .idle → ∀ v, step s (.validated v) = (s, [])) ∧
    (s.phase = .idle → ∀ ok, step s (.pushed ok) = (s, [])) ∧
    (∀ r, s.phase = .validating r → ∀ ok, step s (.pushed ok) = (s, [])) := by
  rcases s with ⟨w, p⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h v; simp only at h; subst h; cases v <;> simp [step]
  · intro h ok; simp only at h; subst h; cases ok <;> simp [step]
  · intro r h ok; simp only at h; subst h; cases ok <;> simp [step]

end LungSpec.Train
