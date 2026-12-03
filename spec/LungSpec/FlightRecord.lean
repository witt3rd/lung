import LeanJson.Compat
import LungSpec.TelemetryEvent
import LungSpec.SortCore
/-! # LungSpec.FlightRecord: a run reconstructed from its typed events, with every gap named (decision 0070 V1 and V8; 0054)

The supervisor must be able to reconstruct any run from storage alone (V1) and no failure may be silent (V8). This module is the pure reader of that: it takes the typed events of ONE run (`TelemetryEvent.Event`, as the sink delivered them: in any order, at least once), and gives back the run as a `FlightRecord`
(its events in `seq` order, viewed as phases with their start and end times) or a typed `Refusal`, and it names, with a typed `Gap`, everything that is missing or unexplained. **Nothing imports it** (the spec lands first, a reader is a later item).
The specification names no vendor, no cloud, no storage product, no machine and no person: the events come from a PORT (an `analytical sink`, an `object store`). It decides nothing from text: every rule reads the TYPE of an event, its `seq` and its infrastructure reason. No number here is a design choice; time is an input
(`at`, epoch milliseconds, only copied into a phase's start and end), and there is no float, no randomness, no model.

## The phases (`phasesOfKind`)

`enqueue` (`enqueued`), `claim` (`claimed`), `prepare` (`prepared`), `rounds` (`roundStarted`, `roundEnded`, `toolCall`, `modelCall`), `gate` (`gateStep`), `landing` (`landed`) and `end` (`landed`, `blocked`, `infraFailure`, `reaped`: how the run stopped; a landing is both). The events with no phase
(`leaseBeat`, `leaseLapsed`, `resourceSample`, `log`, `loss`) belong to the whole run. A phase's start and end are the `at` of its first and last event in `seq` order (`phaseSpan`).

## Reconstruction (`reconstruct`)

A refusal is typed and is the FIRST fault: `mixedRuns` (events of more than one run), `conflict seq` (two different events with the same `(run, seq)`: the least such `seq`, the emitter is wrong or a store is corrupt: neither is kept silently), `noEvents`.
Otherwise events are sorted by `seq` (core's merge sort through `SortCore`) and the redeliveries (the SAME event twice: at-least-once delivery) are kept once. `reconstruct_perm`: the result is a function of the multiset of events: any permutation of the input gives the same result.

## The gaps (`gaps`), all of them, in this order

`missingSeq n` for EVERY number `n` from 1 up to the highest `seq` that no event carries (one gap per missing number: filling one removes exactly that gap and adds none, `fill_missingSeq`; the number is the gap's field, and the first in the list is the first missing number, `firstMissing_least`);
`startedNeverEnded phase` for every phase that has events and has no event in a later phase (the run was last seen inside it: a run still in flight, or a worker that stopped without a trace; `end` is never open);
`failureWithoutReason` (an `infraFailure` whose reason is the explicit `unknown`); `leaseLapsedWithoutReap` (a `leaseLapsed` with no `reaped` after it, or a DEAD worker whose lapse and reap were not both seen: below);
`endedWithoutOutcome` (an end event, a `reaped`, and none of `landed`, `blocked`, `infraFailure`: the run ended and nothing says how); `claimedWithoutHeartbeat` (a `claimed` and no `leaseBeat` in the run: the lease is the only liveness, so a claim with no beat is not shown alive).
`Complete r` is `gaps r = []`.

## The V8 rule (`dead_complete`)

A worker is DEAD when the record has an `infraFailure` and neither `landed` nor `blocked`. A dead worker's record is `Complete` only if the failure's reason is not `unknown` AND a `leaseLapsed` followed by a `reaped` is present. The orphan and the held lock of 2026-11-21 are exactly a run whose reap is missing:
`orphan_reported` is that case, reported. `normal_complete` is a landed run with every phase, complete; `dead_with_reap_complete` is a dead worker that IS complete (its failure named, its lapse reaped), so the rule is not vacuous.

## What is proved (each theorem has a witness below it)

`reconstruct_perm` (invariance under a permutation), `reconstruct_ok` (what a successful reconstruction holds: the same events, one run, no conflict), `mem_gaps_missingSeq` and `mem_gaps_startedNeverEnded` (exactly when each is reported),
`gaps_sound_missingSeq` and `gaps_sound_startedNeverEnded` (every reported gap's evidence is in the INPUT events), `fill_missingSeq` (monotone), `firstMissing_least`, `dead_complete`.

Not proved, and not decided here: that an emitter numbers its run without gaps (a gap is what this reports); that a `loss` event's count accounts for the missing numbers (a `loss` is carried in the record, not subtracted: a reader may compare the two, a later item); how long a lease lives (`claimed.lease` is not read: the unit is the lease machine's);
that a round started was ended (only phases are checked); that the `at` of events are in order (a phase's span is by `seq`).

incubating: none (specific to lung's telemetry). -/
open LeanJson.Compat
open LungSpec.TelemetryEvent (Event Kind InfraReason)

namespace LungSpec.FlightRecord

/-! ## Phases -/

/-- The stages of a run, in order. -/
inductive Phase where
  | enqueue
  | claim
  | prepare
  | rounds
  | gate
  | landing
  | «end»
  deriving DecidableEq, Repr

/-- Every phase, in order. -/
def Phase.all : List Phase := [.enqueue, .claim, .prepare, .rounds, .gate, .landing, .«end»]

/-- The position of a phase in a run. -/
def Phase.rank : Phase → Nat
  | .enqueue => 0 | .claim => 1 | .prepare => 2 | .rounds => 3 | .gate => 4 | .landing => 5 | .«end» => 6

/-- The phases an event belongs to (none: it belongs to the whole run). -/
def phasesOfKind : Kind → List Phase
  | .enqueued => [.enqueue]
  | .claimed _ => [.claim]
  | .prepared _ => [.prepare]
  | .roundStarted _ => [.rounds]
  | .roundEnded .. => [.rounds]
  | .toolCall .. => [.rounds]
  | .modelCall .. => [.rounds]
  | .gateStep .. => [.gate]
  | .landed _ => [.landing, .«end»]
  | .blocked _ => [.«end»]
  | .infraFailure _ => [.«end»]
  | .reaped _ => [.«end»]
  | .leaseBeat => []
  | .leaseLapsed => []
  | .resourceSample .. => []
  | .log .. => []
  | .loss .. => []
  | .memoryCall .. => []

/-! ## The record -/

/-- A phase of a run: its events in `seq` order, the time of the first and the time of the last. -/
structure PhaseSpan where
  phase : Phase
  start : Nat
  finish : Nat
  events : List Event
  deriving DecidableEq, Repr

/-- The span of a phase over the events that belong to it (already in `seq` order); none when it has no event. -/
def phaseSpan (p : Phase) : List Event → Option PhaseSpan
  | [] => none
  | e :: rest => some ⟨p, e.env.«at», ((e :: rest).getLast?.getD e).env.«at», e :: rest⟩

/-- The events of a phase, in the order given. -/
def phaseEvents (p : Phase) (evs : List Event) : List Event := evs.filter fun e => (phasesOfKind e.kind).contains p

/-- The phases that have events, in phase order. -/
def phasesOf (evs : List Event) : List PhaseSpan := Phase.all.filterMap fun p => phaseSpan p (phaseEvents p evs)

/-- **One run**: its id and its events in `seq` order, one of each. The phases are a view of them (`phases`), never a second copy. -/
structure FlightRecord where
  run : String
  events : List Event
  deriving DecidableEq, Repr

/-- The record grouped into phases with their start and end times. -/
def FlightRecord.phases (r : FlightRecord) : List PhaseSpan := phasesOf r.events

/-! ## Reconstruction -/

/-- Why a list of events is not one run. -/
inductive Refusal where
  /-- No event at all. -/
  | noEvents
  /-- Events of more than one run. -/
  | mixedRuns
  /-- Two different events with the same `seq` (the least such `seq`). -/
  | conflict (seq : Nat)
  deriving DecidableEq, Repr

/-- Two events of different runs are present. -/
def mixedRuns (evs : List Event) : Bool := evs.any fun a => evs.any fun b => a.env.run != b.env.run

/-- `a` shares its `seq` with a different event. -/
def clashes (evs : List Event) (a : Event) : Bool := evs.any fun b => a.env.seq == b.env.seq && a != b

/-- The least `seq` two different events share, if any. -/
def conflictSeq (evs : List Event) : Option Nat :=
  (SortCore.sortBy Nat.ble ((evs.filter (clashes evs)).map fun e => e.env.seq)).head?

/-- `a` may come before `b`: by `seq`. -/
def seqLe : Event → Event → Bool := SortCore.keyLe (fun e => e.env.seq) Nat.ble

theorem seqLe_totalPre : SortCore.TotalPre seqLe := SortCore.keyLe_totalPre _ SortCore.ble_totalPre

/-- The events in `seq` order. -/
def sortedEvents (evs : List Event) : List Event := SortCore.sortBy seqLe evs

/-- A redelivery (the same event twice, next to each other once sorted) is kept once. -/
def dedupAdj : List Event → List Event
  | a :: b :: t => if a = b then dedupAdj (b :: t) else a :: dedupAdj (b :: t)
  | l => l

/-- **The run reconstructed from its events**, in any order: the first fault is a typed refusal. -/
def reconstruct (evs : List Event) : Except Refusal FlightRecord :=
  if mixedRuns evs then .error .mixedRuns else
  match conflictSeq evs with
  | some s => .error (.conflict s)
  | none =>
    match dedupAdj (sortedEvents evs) with
    | [] => .error .noEvents
    | e :: t => .ok ⟨e.env.run, e :: t⟩

/-! ## Reconstruction is a function of the multiset of events -/

theorem mem_dedupAdj : ∀ (l : List Event) (x : Event), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | [a], x => by simp [dedupAdj]
  | a :: b :: t, x => by
    by_cases h : a = b
    · subst h; simp [dedupAdj, mem_dedupAdj (a :: t) x]
    · simp [dedupAdj, h, mem_dedupAdj (b :: t) x]

theorem dedupAdj_ne_nil : ∀ (l : List Event), l ≠ [] → dedupAdj l ≠ []
  | [], h => absurd rfl h
  | [a], _ => by simp [dedupAdj]
  | a :: b :: t, _ => by
    by_cases h : a = b
    · simp only [dedupAdj, h, ite_true]; exact dedupAdj_ne_nil (b :: t) (by simp)
    · simp [dedupAdj, h]

theorem mixedRuns_perm {l₁ l₂ : List Event} (h : l₁.Perm l₂) : mixedRuns l₁ = mixedRuns l₂ := by
  have : (fun a : Event => l₁.any fun b => a.env.run != b.env.run) = (fun a : Event => l₂.any fun b => a.env.run != b.env.run) :=
    funext fun a => h.any_eq
  simp only [mixedRuns]
  rw [this]
  exact h.any_eq

theorem clashes_perm {l₁ l₂ : List Event} (h : l₁.Perm l₂) : clashes l₁ = clashes l₂ :=
  funext fun _ => h.any_eq

theorem conflictSeq_perm {l₁ l₂ : List Event} (h : l₁.Perm l₂) : conflictSeq l₁ = conflictSeq l₂ := by
  have hp : ((l₁.filter (clashes l₁)).map fun e => e.env.seq).Perm ((l₂.filter (clashes l₂)).map fun e => e.env.seq) := by
    rw [clashes_perm h]
    exact (h.filter _).map _
  unfold conflictSeq
  rw [SortCore.sortBy_eq_of_perm SortCore.ble_totalPre SortCore.ble_antisymm hp]

/-- **No conflict**: any two events of the list with the same `seq` are the same event. -/
theorem conflictSeq_none_iff (evs : List Event) :
    conflictSeq evs = none ↔ ∀ a ∈ evs, ∀ b ∈ evs, a.env.seq = b.env.seq → a = b := by
  constructor
  · intro h
    have h1 : (SortCore.sortBy Nat.ble ((evs.filter (clashes evs)).map fun e => e.env.seq)) = [] := by
      unfold conflictSeq at h
      cases hs : SortCore.sortBy Nat.ble ((evs.filter (clashes evs)).map fun e => e.env.seq) with
      | nil => rfl
      | cons x t => rw [hs] at h; simp at h
    have h2 := SortCore.sortBy_length Nat.ble ((evs.filter (clashes evs)).map fun e => e.env.seq)
    rw [h1] at h2
    have h3 : evs.filter (clashes evs) = [] := by
      simpa using h2.symm
    intro a ha b hb hab
    rw [List.filter_eq_nil_iff] at h3
    have := h3 a ha
    refine Classical.byContradiction fun hne => ?_
    apply this
    simp only [clashes, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    exact ⟨b, hb, hab, hne⟩
  · intro h
    have h3 : evs.filter (clashes evs) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      intro hcl
      simp only [clashes, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcl
      obtain ⟨b, hb, hab, hne⟩ := hcl
      exact hne (h a ha b hb hab)
    unfold conflictSeq
    rw [h3]
    simp [SortCore.sortBy]

/-- With no conflict, two orderings by `seq` of the same events are the same list. -/
theorem sortedEvents_perm {l₁ l₂ : List Event} (h : l₁.Perm l₂) (hn : conflictSeq l₂ = none) :
    sortedEvents l₁ = sortedEvents l₂ := by
  have hc := (conflictSeq_none_iff l₂).1 hn
  have hm : ∀ a, a ∈ sortedEvents l₂ ↔ a ∈ l₂ := fun a => SortCore.sortBy_mem seqLe l₂ a
  apply List.Perm.eq_of_pairwise (le := fun a b => seqLe a b = true)
  · intro a b ha hb hab hba
    have ha' := (hm a).1 ((SortCore.sortBy_perm seqLe l₁ |>.trans h |>.trans (SortCore.sortBy_perm seqLe l₂).symm).mem_iff.1 ha)
    have hb' := (hm b).1 hb
    simp only [seqLe, SortCore.keyLe, Nat.ble_eq] at hab hba
    exact hc a ha' b hb' (Nat.le_antisymm hab hba)
  · exact SortCore.sortBy_sorted seqLe_totalPre l₁
  · exact SortCore.sortBy_sorted seqLe_totalPre l₂
  · exact ((SortCore.sortBy_perm seqLe l₁).trans h).trans (SortCore.sortBy_perm seqLe l₂).symm

/-- **Reconstruction is a function of the multiset of events**: any permutation of the input (the order of arrival) gives the same result, record or refusal. -/
theorem reconstruct_perm {l₁ l₂ : List Event} (h : l₁.Perm l₂) : reconstruct l₁ = reconstruct l₂ := by
  unfold reconstruct
  rw [mixedRuns_perm h, conflictSeq_perm h]
  cases hm : mixedRuns l₂ with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hc : conflictSeq l₂ with
    | some s => rfl
    | none => simp only [sortedEvents_perm h hc]

/-! ## What a successful reconstruction holds -/

theorem reconstruct_ok {evs : List Event} {r : FlightRecord} (h : reconstruct evs = .ok r) :
    mixedRuns evs = false ∧ conflictSeq evs = none ∧ r.events = dedupAdj (sortedEvents evs) ∧ r.events ≠ [] ∧
      ∀ e ∈ r.events, e.env.run = r.run := by
  unfold reconstruct at h
  cases hm : mixedRuns evs with
  | true => simp [hm] at h
  | false =>
    simp only [hm, Bool.false_eq_true, ite_false] at h
    cases hc : conflictSeq evs with
    | some s => simp [hc] at h
    | none =>
      simp only [hc] at h
      cases hd : dedupAdj (sortedEvents evs) with
      | nil => simp [hd] at h
      | cons e t =>
        simp only [hd] at h
        have hr : r = ⟨e.env.run, e :: t⟩ := by injection h with h; exact h.symm
        subst hr
        refine ⟨rfl, rfl, rfl, by simp, ?_⟩
        intro x hx
        have hx' : x ∈ evs := by
          have h1 : x ∈ dedupAdj (sortedEvents evs) := by rw [hd]; exact hx
          exact (SortCore.sortBy_mem seqLe evs x).1 ((mem_dedupAdj _ x).1 h1)
        have he' : e ∈ evs := by
          have h1 : e ∈ dedupAdj (sortedEvents evs) := by rw [hd]; simp
          exact (SortCore.sortBy_mem seqLe evs e).1 ((mem_dedupAdj _ e).1 h1)
        have := hm
        simp only [mixedRuns, List.any_eq_true, bne_iff_ne, ne_eq, Bool.eq_false_iff, not_exists, not_and] at this
        have h3 := this x hx' e he'
        simp at h3
        exact h3

/-- The record holds exactly the events that were given. -/
theorem reconstruct_mem {evs : List Event} {r : FlightRecord} (h : reconstruct evs = .ok r) (x : Event) : x ∈ r.events ↔ x ∈ evs := by
  obtain ⟨_, _, h3, _⟩ := reconstruct_ok h
  rw [h3, mem_dedupAdj]; exact SortCore.sortBy_mem seqLe evs x

/-- A list of events of one run, with no conflict and at least one event, reconstructs. -/
theorem reconstruct_of {evs : List Event} (hne : evs ≠ []) (hr : ∀ a ∈ evs, ∀ b ∈ evs, a.env.run = b.env.run)
    (hc : ∀ a ∈ evs, ∀ b ∈ evs, a.env.seq = b.env.seq → a = b) : ∃ r, reconstruct evs = .ok r := by
  have hm : mixedRuns evs = false := by
    simp only [mixedRuns, List.any_eq_true, bne_iff_ne, ne_eq, Bool.eq_false_iff, not_exists, not_and]
    intro a ha b hb
    simpa using hr a ha b hb
  have hn : conflictSeq evs = none := (conflictSeq_none_iff evs).2 hc
  have hs : sortedEvents evs ≠ [] := by
    intro h
    have := SortCore.sortBy_length seqLe evs
    simp only [sortedEvents] at h
    rw [h] at this
    exact hne (List.length_eq_zero_iff.1 this.symm)
  have hd := dedupAdj_ne_nil _ hs
  unfold reconstruct
  rw [hm, hn]
  cases hx : dedupAdj (sortedEvents evs) with
  | nil => exact absurd hx hd
  | cons e t => exact ⟨⟨e.env.run, e :: t⟩, by simp⟩

/-! ## The gaps -/

/-- What is missing or unexplained in a run. -/
inductive Gap where
  /-- No event carries this `seq`, and a later one does. -/
  | missingSeq (seq : Nat)
  /-- The run was last seen inside this phase. -/
  | startedNeverEnded (phase : Phase)
  /-- An infrastructure failure whose reason is the explicit `unknown`. -/
  | failureWithoutReason
  /-- A lapsed lease with no reap after it, or a dead worker without a lapse and a reap. -/
  | leaseLapsedWithoutReap
  /-- A run ended (a reap) and nothing says how. -/
  | endedWithoutOutcome
  /-- A claim and no heartbeat. -/
  | claimedWithoutHeartbeat
  deriving DecidableEq, Repr

/-- The highest `seq` of the list (zero for none). -/
def maxSeq : List Event → Nat
  | [] => 0
  | e :: t => max e.env.seq (maxSeq t)

theorem lt_maxSeq_iff : ∀ (l : List Event) (m : Nat), m < maxSeq l ↔ ∃ e ∈ l, m < e.env.seq
  | [], m => by simp [maxSeq]
  | e :: t, m => by
    have := lt_maxSeq_iff t m
    simp only [maxSeq, List.mem_cons, exists_eq_or_imp, ← this]
    omega

/-- Is some event numbered `m`? -/
def hasSeq (l : List Event) (m : Nat) : Bool := l.any fun e => e.env.seq == m

/-- Every number from 1 up to the highest `seq` that no event carries, ascending. -/
def missingSeqs (l : List Event) : List Nat := (List.range (maxSeq l)).filter fun m => 0 < m && !hasSeq l m

/-- **Exactly the missing numbers**: positive, below some event's `seq`, and carried by none. -/
theorem mem_missingSeqs (l : List Event) (n : Nat) :
    n ∈ missingSeqs l ↔ 1 ≤ n ∧ (∃ e ∈ l, n < e.env.seq) ∧ ∀ e ∈ l, e.env.seq ≠ n := by
  simp only [missingSeqs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hasSeq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq, not_exists, not_and, lt_maxSeq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩

theorem sorted_missingSeqs (l : List Event) : (missingSeqs l).Pairwise (· < ·) := by
  unfold missingSeqs
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Does the list have an event of this kind? -/
def hasKind (l : List Event) (f : Kind → Bool) : Bool := l.any fun e => f e.kind

def isFailure : Kind → Bool | .infraFailure _ => true | _ => false
def isUnknownFailure : Kind → Bool | .infraFailure .unknown => true | _ => false
def isOutcome : Kind → Bool | .landed _ => true | .blocked _ => true | _ => false
def isLapse : Kind → Bool | .leaseLapsed => true | _ => false
def isReap : Kind → Bool | .reaped _ => true | _ => false
def isClaim : Kind → Bool | .claimed _ => true | _ => false
def isBeat : Kind → Bool | .leaseBeat => true | _ => false

/-- Is some event in this phase? -/
def hasPhase (l : List Event) (p : Phase) : Bool := l.any fun e => (phasesOfKind e.kind).contains p

/-- Is some event in a phase after this one? -/
def laterPhase (l : List Event) (p : Phase) : Bool := l.any fun e => (phasesOfKind e.kind).any fun q => Nat.blt p.rank q.rank

/-- The phases the run was last seen inside: they have events, none comes after, and the run did not end (`end` itself is never open). -/
def openPhases (l : List Event) : List Phase := Phase.all.filter fun p => p != .«end» && hasPhase l p && !laterPhase l p

theorem mem_openPhases (l : List Event) (p : Phase) :
    p ∈ openPhases l ↔ p ≠ .«end» ∧ (∃ e ∈ l, p ∈ phasesOfKind e.kind) ∧ ∀ e ∈ l, ∀ q ∈ phasesOfKind e.kind, ¬ p.rank < q.rank := by
  have hall : p ∈ Phase.all := by cases p <;> simp [Phase.all]
  simp only [openPhases, List.mem_filter, hall, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', hasPhase,
    laterPhase, List.any_eq_true, Bool.eq_false_iff, not_exists, not_and, List.contains_iff_mem, Nat.blt_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun e he q hq hlt => h3 e he q hq hlt⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun e he q hq hlt => h3 e he q hq hlt⟩

/-- A lapse of the lease and a reap after it (by `seq`) are both present. -/
def lapseClosed (l : List Event) : Bool :=
  l.any fun a => isLapse a.kind && l.any fun b => isReap b.kind && Nat.blt a.env.seq b.env.seq

/-- A lapse of the lease with no reap after it. -/
def lapseOpen (l : List Event) : Bool :=
  l.any fun a => isLapse a.kind && !(l.any fun b => isReap b.kind && Nat.blt a.env.seq b.env.seq)

/-- **A dead worker**: an infrastructure failure and neither a landing nor a block. -/
def dead (l : List Event) : Bool := hasKind l isFailure && !hasKind l isOutcome

/-- **All the gaps, in order**: missing numbers (ascending), open phases (in phase order), then one of each of the other kinds that holds. -/
def gaps (r : FlightRecord) : List Gap :=
  let l := r.events
  (missingSeqs l).map Gap.missingSeq ++ (openPhases l).map Gap.startedNeverEnded ++
    (if hasKind l isUnknownFailure then [Gap.failureWithoutReason] else []) ++
    (if lapseOpen l || (dead l && !lapseClosed l) then [Gap.leaseLapsedWithoutReap] else []) ++
    (if hasPhase l .«end» && !(hasKind l isOutcome || hasKind l isFailure) then [Gap.endedWithoutOutcome] else []) ++
    (if hasKind l isClaim && !hasKind l isBeat then [Gap.claimedWithoutHeartbeat] else [])

/-- **Complete**: no gap. -/
def Complete (r : FlightRecord) : Prop := gaps r = []

instance (r : FlightRecord) : Decidable (Complete r) := by unfold Complete; infer_instance

/-- Exactly when a missing number is reported. -/
theorem mem_gaps_missingSeq (r : FlightRecord) (n : Nat) :
    Gap.missingSeq n ∈ gaps r ↔ 1 ≤ n ∧ (∃ e ∈ r.events, n < e.env.seq) ∧ ∀ e ∈ r.events, e.env.seq ≠ n := by
  rw [← mem_missingSeqs]
  simp only [gaps, List.mem_append, List.mem_map, Gap.missingSeq.injEq, reduceCtorEq, and_false, exists_false, or_false]
  split <;> split <;> split <;> split <;> simp_all

/-- Exactly when an open phase is reported. -/
theorem mem_gaps_startedNeverEnded (r : FlightRecord) (p : Phase) :
    Gap.startedNeverEnded p ∈ gaps r ↔ p ≠ .«end» ∧ (∃ e ∈ r.events, p ∈ phasesOfKind e.kind) ∧ ∀ e ∈ r.events, ∀ q ∈ phasesOfKind e.kind, ¬ p.rank < q.rank := by
  rw [← mem_openPhases]
  simp only [gaps, List.mem_append, List.mem_map, Gap.startedNeverEnded.injEq, reduceCtorEq, and_false, exists_false]
  split <;> split <;> split <;> split <;> simp_all

/-! ## Soundness: a gap is never invented -/

/-- **A missing number is evidenced by the input**: no event carries it, and a later one does. -/
theorem gaps_sound_missingSeq {evs : List Event} {r : FlightRecord} (h : reconstruct evs = .ok r) (n : Nat)
    (hg : Gap.missingSeq n ∈ gaps r) : 1 ≤ n ∧ (∃ e ∈ evs, n < e.env.seq) ∧ ∀ e ∈ evs, e.env.seq ≠ n := by
  have hm := reconstruct_mem h
  obtain ⟨h1, ⟨e, he, hlt⟩, h3⟩ := (mem_gaps_missingSeq r n).1 hg
  exact ⟨h1, ⟨e, (hm e).1 he, hlt⟩, fun x hx => h3 x ((hm x).2 hx)⟩

/-- **An open phase is evidenced by the input**: an event is in it and none is in a later phase. -/
theorem gaps_sound_startedNeverEnded {evs : List Event} {r : FlightRecord} (h : reconstruct evs = .ok r) (p : Phase)
    (hg : Gap.startedNeverEnded p ∈ gaps r) :
    p ≠ .«end» ∧ (∃ e ∈ evs, p ∈ phasesOfKind e.kind) ∧ ∀ e ∈ evs, ∀ q ∈ phasesOfKind e.kind, ¬ p.rank < q.rank := by
  have hm := reconstruct_mem h
  obtain ⟨h1, ⟨e, he, hp⟩, h3⟩ := (mem_gaps_startedNeverEnded r p).1 hg
  exact ⟨h1, ⟨e, (hm e).1 he, hp⟩, fun x hx => h3 x ((hm x).2 hx)⟩

/-! ## Monotone: filling a gap -/

/-- **Appending an event that fills a reported missing number removes that gap and adds none.** The event is of the run and carries the number; the new list still reconstructs; every missing number it reports was reported before. -/
theorem fill_missingSeq {evs : List Event} {r : FlightRecord} (h : reconstruct evs = .ok r) (e : Event) (n : Nat)
    (hg : Gap.missingSeq n ∈ gaps r) (hrun : e.env.run = r.run) (hseq : e.env.seq = n) :
    ∃ r', reconstruct (e :: evs) = .ok r' ∧ Gap.missingSeq n ∉ gaps r' ∧ ∀ m, Gap.missingSeq m ∈ gaps r' → Gap.missingSeq m ∈ gaps r := by
  obtain ⟨_, hn, _, hne, hruns⟩ := reconstruct_ok h
  have hmem := reconstruct_mem h
  obtain ⟨hn1, ⟨e0, he0, hlt⟩, hnone⟩ := (mem_gaps_missingSeq r n).1 hg
  have hc := (conflictSeq_none_iff evs).1 hn
  have hrunAll : ∀ x ∈ evs, x.env.run = r.run := fun x hx => hruns x ((hmem x).2 hx)
  have hfresh : ∀ x ∈ evs, x.env.seq ≠ e.env.seq := fun x hx => by rw [hseq]; exact hnone x ((hmem x).2 hx)
  obtain ⟨r', hr'⟩ := reconstruct_of (evs := e :: evs) (by simp)
    (by
      intro a ha b hb
      simp only [List.mem_cons] at ha hb
      have ra : a.env.run = r.run := by rcases ha with rfl | ha; exact hrun; exact hrunAll a ha
      have rb : b.env.run = r.run := by rcases hb with rfl | hb; exact hrun; exact hrunAll b hb
      rw [ra, rb])
    (by
      intro a ha b hb hab
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact absurd hab.symm (hfresh b hb)
      · exact absurd hab (hfresh a ha)
      · exact hc a ha b hb hab)
  have hm' := reconstruct_mem hr'
  refine ⟨r', hr', ?_, ?_⟩
  · rw [mem_gaps_missingSeq]
    rintro ⟨_, _, h3⟩
    exact h3 e ((hm' e).2 (by simp)) hseq
  · intro m hm
    rw [mem_gaps_missingSeq] at hm ⊢
    obtain ⟨m1, ⟨e1, he1, hlt1⟩, m3⟩ := hm
    have he1' := (hm' e1).1 he1
    simp only [List.mem_cons] at he1'
    refine ⟨m1, ?_, fun x hx => m3 x ((hm' x).2 (by simp [(hmem x).1 hx]))⟩
    rcases he1' with rfl | he1'
    · rw [hseq] at hlt1
      exact ⟨e0, he0, by omega⟩
    · exact ⟨e1, (hmem e1).2 he1', hlt1⟩

/-- **The first reported number is the first missing one**: if the first missing number is `n`, every positive number below it is carried by an event. -/
theorem firstMissing_least (l : List Event) (n : Nat) (h : (missingSeqs l).head? = some n) :
    n ∈ missingSeqs l ∧ ∀ m, 1 ≤ m → m < n → ∃ e ∈ l, e.env.seq = m := by
  have hs := sorted_missingSeqs l
  cases hl : missingSeqs l with
  | nil => simp [hl] at h
  | cons a t =>
    rw [hl] at h hs
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    refine ⟨by simp, fun m hm1 hmn => ?_⟩
    refine Classical.byContradiction fun hno => ?_
    have hmem : m ∈ missingSeqs l := by
      rw [mem_missingSeqs]
      have := (mem_missingSeqs l m)
      have hn := (mem_missingSeqs l m).2
      have hnmem : m ∈ missingSeqs l := by
        rw [mem_missingSeqs]
        have ha : a ∈ missingSeqs l := by rw [hl]; simp
        obtain ⟨_, ⟨e, he, hlt⟩, _⟩ := (mem_missingSeqs l a).1 ha
        exact ⟨hm1, ⟨e, he, by omega⟩, fun e he hq => hno ⟨e, he, hq⟩⟩
      exact (mem_missingSeqs l m).1 hnmem
    rw [hl] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmt
    · omega
    · have := (List.pairwise_cons.1 hs).1 m hmt
      omega

/-! ## The V8 rule -/

/-- **A dead worker is complete only if its failure is named and its lapse was reaped**: a record with an `infraFailure` and neither `landed` nor `blocked` that is `Complete` has no failure of reason `unknown`, and a `leaseLapsed` with a `reaped` after it. -/
theorem dead_complete (r : FlightRecord) (hd : dead r.events = true) (hc : Complete r) :
    hasKind r.events isUnknownFailure = false ∧ lapseClosed r.events = true := by
  unfold Complete gaps at hc
  constructor
  · refine Classical.byContradiction fun hk => ?_
    have hk' : hasKind r.events isUnknownFailure = true := by simpa using hk
    simp [hk'] at hc
  · refine Classical.byContradiction fun hk => ?_
    have hk' : lapseClosed r.events = false := by simpa using hk
    simp [hd, hk'] at hc

/-- A record that is `Complete` has no gap of any kind: the converse of naming them (witnesses below). -/
theorem complete_no_gap (r : FlightRecord) (hc : Complete r) (g : Gap) : g ∉ gaps r := by
  unfold Complete at hc; rw [hc]; simp

/-- **The first gap is the first missing number**: the missing numbers lead the list, ascending. -/
theorem gaps_head_missing (r : FlightRecord) (n : Nat) (h : (missingSeqs r.events).head? = some n) :
    (gaps r).head? = some (Gap.missingSeq n) := by
  cases hl : missingSeqs r.events with
  | nil => simp [hl] at h
  | cons a t =>
    rw [hl] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [gaps, hl]

/-! ## Witnesses

The data are illustrative strings, not a tenant, an image or a commit of anyone. `reconstruct` goes through core's merge sort, which no `decide` evaluates, so a witness of it is shown from the theorems; `gaps` is evaluated. -/

/-- An event of the run `r0`, numbered `n`, at time `t`. -/
def ev (n t : Nat) (k : Kind) : Event :=
  ⟨{ version := 1, tenant := "t0", run := "r0", item := "i0", «instance» := "w0", image := "sha256:d0", commit := "c0", seq := n, «at» := t }, k⟩

/-- A normal landed run with every phase: 1 enqueued, 2 claimed, 3 prepared, 4 beat, 5 and 6 a round, 7 a tool call, 8 a gate step, 9 landed. -/
def landedRun : List Event :=
  [ev 1 100 .enqueued, ev 2 200 (.claimed 30), ev 3 300 (.prepared 4), ev 4 350 .leaseBeat, ev 5 400 (.roundStarted 1),
   ev 6 500 (.toolCall "read" 12 0 340), ev 7 600 (.roundEnded 1 "done"), ev 8 700 (.gateStep "build" 5000 0 "ok"), ev 9 800 (.landed "abc1234")]

/-- A worker that died and was reaped, its failure named: 1 enqueued, 2 claimed, 3 beat, 4 prepared, 5 round, 6 lapse, 7 failure (timed out), 8 reaped. -/
def reapedRun : List Event :=
  [ev 1 100 .enqueued, ev 2 200 (.claimed 30), ev 3 250 .leaseBeat, ev 4 300 (.prepared 4), ev 5 400 (.roundStarted 1),
   ev 6 900 .leaseLapsed, ev 7 950 (.infraFailure .timedOut), ev 8 1000 (.reaped "scope0")]

/-- THE ORPHAN (2026-11-21): the same worker, killed, its failure on record, but the reap never written: the lapse is open. -/
def orphanRun : List Event := reapedRun.take 7

/-- The hole: numbers 1, 2 and 4. -/
def holeRun : List Event := [ev 1 100 .enqueued, ev 2 200 (.claimed 30), ev 4 400 .leaseBeat]

/-- **A normal landed run is `Complete`** (non-vacuity of "complete": every phase is present, none open). -/
theorem normal_complete : Complete ⟨"r0", landedRun⟩ := by decide

/-- Every phase of the landed run has events, in order, with its start and end time (`end` is the landing's too). -/
example : ((FlightRecord.phases ⟨"r0", landedRun⟩).map fun p => (p.phase, p.start, p.finish)) =
    [(.enqueue, 100, 100), (.claim, 200, 200), (.prepare, 300, 300), (.rounds, 400, 600), (.gate, 700, 700), (.landing, 800, 800), (.«end», 800, 800)] := by decide

/-- **A dead worker with its failure named and its lapse reaped is `Complete`**: the V8 rule is not vacuous. -/
theorem dead_with_reap_complete : dead reapedRun = true ∧ Complete ⟨"r0", reapedRun⟩ := by decide

/-- **The orphan is reported, and it is not `Complete`**: a dead worker whose reap is missing. -/
theorem orphan_reported : dead orphanRun = true ∧ Gap.leaseLapsedWithoutReap ∈ gaps ⟨"r0", orphanRun⟩ ∧ ¬ Complete ⟨"r0", orphanRun⟩ := by decide

/-- It is the only gap of that record. -/
example : gaps ⟨"r0", orphanRun⟩ = [Gap.leaseLapsedWithoutReap] := by decide

/-- A dead worker with an `unknown` reason is reported even when the reap is present. -/
example : gaps ⟨"r0", reapedRun.map fun e => if e.env.seq = 7 then ev 7 950 (.infraFailure .unknown) else e⟩ = [Gap.failureWithoutReason] := by decide

/-- A dead worker with neither a lapse nor a reap (the failure alone) is reported too, and every other gap that holds is listed with it (rounds was last seen; the claim has no beat). -/
example : gaps ⟨"r0", [ev 1 100 .enqueued, ev 2 200 (.claimed 30), ev 3 400 (.infraFailure (.exited 137))]⟩ =
    [Gap.leaseLapsedWithoutReap, Gap.claimedWithoutHeartbeat] := by decide

/-- A run that stopped inside a phase: seen last in `rounds`. -/
example : gaps ⟨"r0", [ev 1 100 .enqueued, ev 2 200 (.claimed 30), ev 3 250 .leaseBeat, ev 4 300 (.prepared 4), ev 5 400 (.roundStarted 1)]⟩ =
    [Gap.startedNeverEnded .rounds] := by decide

/-- An end (a reap) and nothing saying how. -/
example : gaps ⟨"r0", [ev 1 100 (.reaped "scope0")]⟩ = [Gap.endedWithoutOutcome] := by decide

/-- A claim and no beat. -/
example : gaps ⟨"r0", landedRun.filter fun e => e.env.seq != 4⟩ = [Gap.missingSeq 4, Gap.claimedWithoutHeartbeat] := by decide

/-- **The hole, 1 2 4: the first gap is `missingSeq 3`.** -/
example : (gaps ⟨"r0", holeRun⟩).head? = some (Gap.missingSeq 3) := by decide

/-- All the gaps of a record are listed, never only the first: seq 1, 2, 5, 7 miss 3, 4 and 6. -/
example : (gaps ⟨"r0", [ev 1 1 .enqueued, ev 2 2 .leaseBeat, ev 5 5 .leaseBeat, ev 7 7 .leaseBeat]⟩).take 3 =
    [Gap.missingSeq 3, Gap.missingSeq 4, Gap.missingSeq 6] := by decide

/-- The hole reconstructs (in any order), is reported by `reconstruct`'s record, and the gap's evidence is in the input: non-vacuity of `gaps_sound_missingSeq` and of `fill_missingSeq`. -/
theorem hole_reconstructs : ∃ r, reconstruct holeRun = .ok r ∧ Gap.missingSeq 3 ∈ gaps r := by
  obtain ⟨r, hr⟩ := reconstruct_of (evs := holeRun) (by decide) (by decide) (by decide)
  refine ⟨r, hr, (mem_gaps_missingSeq r 3).2 ⟨by decide, ⟨ev 4 400 .leaseBeat, ?_, by decide⟩, ?_⟩⟩
  · exact (reconstruct_mem hr _).2 (by decide)
  · intro e he
    have h2 := (reconstruct_mem hr e).1 he
    simp only [holeRun, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | h2 | h2 <;> subst h2 <;> decide

/-- **Filling the hole**: the event numbered 3, appended to the hole 1 2 4, removes `missingSeq 3` and adds no missing number. -/
example : ∃ r', reconstruct (ev 3 300 (.prepared 4) :: holeRun) = .ok r' ∧ Gap.missingSeq 3 ∉ gaps r' := by
  obtain ⟨r, hr, hg⟩ := hole_reconstructs
  obtain ⟨r', h1, h2, _⟩ := fill_missingSeq hr (ev 3 300 (.prepared 4)) 3 hg (by
    obtain ⟨_, _, _, _, hruns⟩ := reconstruct_ok hr
    have := hruns (ev 4 400 .leaseBeat) ((reconstruct_mem hr _).2 (by decide))
    rw [← this]; rfl) rfl
  exact ⟨r', h1, h2⟩

/-- **Invariance, witnessed**: the hole's events in two orders are a permutation of each other, so the two reconstructions are equal (both succeed, by `reconstruct_of`). -/
example : reconstruct holeRun = reconstruct [ev 4 400 .leaseBeat, ev 1 100 .enqueued, ev 2 200 (.claimed 30)] :=
  reconstruct_perm (by decide)

/-- Non-vacuity of the refusals' hypotheses is shown by the theorems: a list of one run with distinct numbers reconstructs (`hole_reconstructs`), and the same event delivered twice is one event. -/
example : dedupAdj [ev 1 100 .enqueued, ev 1 100 .enqueued, ev 2 200 (.claimed 30)] = [ev 1 100 .enqueued, ev 2 200 (.claimed 30)] := by decide

/-- Two runs are refused; two different events of one number are refused (the number named); no events are refused. (Evaluated by unfolding the sort on a literal.) -/
example : reconstruct [] = .error .noEvents := by
  simp [reconstruct, mixedRuns, conflictSeq, sortedEvents, SortCore.sortBy, dedupAdj]

example : mixedRuns [ev 1 100 .enqueued, { ev 2 200 .leaseBeat with env := { (ev 2 200 .leaseBeat).env with run := "r1" } }] = true := by decide

example : conflictSeq [ev 1 100 .enqueued, ev 1 100 .leaseBeat] = some 1 := by
  simp [conflictSeq, clashes, SortCore.sortBy, ev]


/-! ## CLI & rendering for `lung-telemetry trace` -/

/-- Parsed CLI arguments for `lung-telemetry trace`. -/
structure TraceCli where
  profile : Option String := none
  runId : Option String := none
  tenant : Option String := none
  human : Bool := false
  requireEvidence : Bool := false
  deriving DecidableEq, Repr

/-- Parse flags after `trace`: `--human`, `--evidence`, `--run RUN`, `--tenant TENANT`, and an optional profile path (requires `--run`, no duplicates, no unknown flags). -/
def parseTraceFlags (c : TraceCli) : List String → Option TraceCli
  | [] => if c.runId.isSome then some c else none
  | "--human" :: r => if c.human then none else parseTraceFlags { c with human := true } r
  | "--evidence" :: r => if c.requireEvidence then none else parseTraceFlags { c with requireEvidence := true } r
  | "--run" :: v :: r => if c.runId.isSome || v.isEmpty then none else parseTraceFlags { c with runId := some v } r
  | "--tenant" :: v :: r => if c.tenant.isSome || v.isEmpty then none else parseTraceFlags { c with tenant := some v } r
  | x :: r =>
    if x.startsWith "-" then none
    else if c.profile.isSome then none
    else parseTraceFlags { c with profile := some x } r

/-- Parse `args` starting with `"trace"`. -/
def parseTraceCli : List String → Option TraceCli
  | "trace" :: r => parseTraceFlags {} r
  | _ => none

/-- Usage line printed when `parseTraceCli` rejects the arguments. -/
def traceUsage : String :=
  "usage: lung-telemetry trace [PROFILE.json] --run RUN [--tenant TENANT] [--human] [--evidence]"

/-- Lowercase JSON / human name of a `Phase`. -/
def phaseName : Phase → String
  | .enqueue => "enqueue"
  | .claim => "claim"
  | .prepare => "prepare"
  | .rounds => "rounds"
  | .gate => "gate"
  | .landing => "landing"
  | .«end» => "end"

/-- JSON representation of a `Gap`. -/
def gapJson : Gap → Json
  | .missingSeq n => Json.mkObj [("kind", .str "missingSeq"), ("seq", Json.num n)]
  | .startedNeverEnded p => Json.mkObj [("kind", .str "startedNeverEnded"), ("phase", .str (phaseName p))]
  | .failureWithoutReason => Json.mkObj [("kind", .str "failureWithoutReason")]
  | .leaseLapsedWithoutReap => Json.mkObj [("kind", .str "leaseLapsedWithoutReap")]
  | .endedWithoutOutcome => Json.mkObj [("kind", .str "endedWithoutOutcome")]
  | .claimedWithoutHeartbeat => Json.mkObj [("kind", .str "claimedWithoutHeartbeat")]

/-- Human-readable label of a `Gap`. -/
def gapLabel : Gap → String
  | .missingSeq n => s!"missingSeq:{n}"
  | .startedNeverEnded p => s!"startedNeverEnded:{phaseName p}"
  | .failureWithoutReason => "failureWithoutReason"
  | .leaseLapsedWithoutReap => "leaseLapsedWithoutReap"
  | .endedWithoutOutcome => "endedWithoutOutcome"
  | .claimedWithoutHeartbeat => "claimedWithoutHeartbeat"

/-- JSON representation of a `PhaseSpan`. -/
def phaseJson (ps : PhaseSpan) : Json :=
  Json.mkObj [
    ("phase", .str (phaseName ps.phase)),
    ("start", Json.num ps.start),
    ("finish", Json.num ps.finish),
    ("events", Json.num ps.events.length)
  ]

/-- Pure summary view of evidence verification status (mirrors `SinkLaws.VerifyResult` without requiring `VbmJournal`). -/
inductive EvidenceStatus where
  | unconfigured
  | intact (count : Nat) (headHex : String)
  | broken (index : Nat)
  deriving DecidableEq, Repr

/-- JSON representation of `EvidenceStatus`. -/
def evidenceJson : EvidenceStatus → Json
  | .unconfigured => Json.mkObj [("status", .str "unconfigured")]
  | .intact count hd =>
    Json.mkObj [("status", .str "intact"), ("count", Json.num count), ("head", .str hd)]
  | .broken idx =>
    Json.mkObj [("status", .str "broken"), ("index", Json.num idx)]

/-- Pure summary of a reconstructed `FlightRecord` for rendering. -/
structure TraceView where
  eventCount : Nat
  «phases» : List PhaseSpan
  gaps : List Gap
  complete : Bool
  dead : Bool
  deriving DecidableEq, Repr

/-- Render a `TraceView` and `EvidenceStatus` as compact JSON. -/
def renderTraceJson (tenant runId : String) (v : TraceView) (ev : EvidenceStatus) : String :=
  (Json.mkObj [
    ("tenant", .str tenant),
    ("run", .str runId),
    ("events", Json.num v.eventCount),
    ("complete", .bool v.complete),
    ("dead", .bool v.dead),
    ("phases", Json.arr (v.phases.map phaseJson).toArray),
    ("gaps", Json.arr (v.gaps.map gapJson).toArray),
    ("evidence", evidenceJson ev)
  ]).compress

/-- Render a `TraceView` and `EvidenceStatus` as human-readable lines. -/
def renderTraceHuman (tenant runId : String) (v : TraceView) (ev : EvidenceStatus) : String :=
  let statusStr := if v.dead then "dead" else if v.complete then "complete" else "incomplete"
  let evStr := match ev with
    | .unconfigured => "unconfigured"
    | .intact count hd => s!"intact ({count} chunks, head={hd})"
    | .broken idx => s!"broken (first bad chunk={idx})"
  let phaseLines := v.phases.map fun p =>
    s!"  phase {phaseName p.phase}: start={p.start} finish={p.finish} events={p.events.length}"
  let gapLines := if v.gaps.isEmpty then ["  gaps: none"] else
    v.gaps.map fun g => s!"  gap: {gapLabel g}"
  String.intercalate "
" ([
    s!"run {runId} (tenant={tenant}): {statusStr}, events={v.eventCount}, evidence={evStr}"
  ] ++ phaseLines ++ gapLines)

/-- Human-readable refusal message for `Refusal`. -/
def refusalMessage : Refusal → String
  | .noEvents => "lung-telemetry: trace refused: no events found for run"
  | .mixedRuns => "lung-telemetry: trace refused: mixed runs in query response"
  | .conflict seq => s!"lung-telemetry: trace refused: conflicting events at seq {seq}"

/-! ### CLI & renderer theorems and witnesses -/

theorem parseTraceCli_empty : parseTraceCli [] = none := rfl

theorem parseTraceCli_other (cmd : String) (r : List String) (h : cmd ≠ "trace") :
    parseTraceCli (cmd :: r) = none := by
  simp [parseTraceCli, h]

theorem parseTraceFlags_nil_no_run (c : TraceCli) (h : c.runId = none) :
    parseTraceFlags c [] = none := by
  simp [parseTraceFlags, h]

theorem parseTraceFlags_human_dup (c : TraceCli) (r : List String) (h : c.human = true) :
    parseTraceFlags c ("--human" :: r) = none := by
  simp [parseTraceFlags, h]

theorem parseTraceFlags_evidence_dup (c : TraceCli) (r : List String) (h : c.requireEvidence = true) :
    parseTraceFlags c ("--evidence" :: r) = none := by
  simp [parseTraceFlags, h]

theorem parseTraceFlags_run_empty (c : TraceCli) (r : List String) :
    parseTraceFlags c ("--run" :: "" :: r) = none := by
  simp [parseTraceFlags]

theorem parseTraceFlags_tenant_empty (c : TraceCli) (r : List String) :
    parseTraceFlags c ("--tenant" :: "" :: r) = none := by
  simp [parseTraceFlags]

theorem phaseName_injective : ∀ a b : Phase, phaseName a = phaseName b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [phaseName] at h <;> rfl

theorem evidenceJson_unconfigured :
    evidenceJson .unconfigured = Json.mkObj [("status", .str "unconfigured")] := rfl

theorem evidenceJson_intact (n : Nat) (hd : String) :
    evidenceJson (.intact n hd) = Json.mkObj [("status", .str "intact"), ("count", Json.num n), ("head", .str hd)] := rfl

theorem evidenceJson_broken (idx : Nat) :
    evidenceJson (.broken idx) = Json.mkObj [("status", .str "broken"), ("index", Json.num idx)] := rfl

theorem gapJson_missingSeq (n : Nat) :
    gapJson (.missingSeq n) = Json.mkObj [("kind", .str "missingSeq"), ("seq", Json.num n)] := rfl

theorem gapJson_startedNeverEnded (p : Phase) :
    gapJson (.startedNeverEnded p) = Json.mkObj [("kind", .str "startedNeverEnded"), ("phase", .str (phaseName p))] := rfl

theorem gapLabel_missingSeq (n : Nat) :
    gapLabel (.missingSeq n) = s!"missingSeq:{n}" := rfl

theorem phaseJson_eq (ps : PhaseSpan) :
    phaseJson ps = Json.mkObj [("phase", .str (phaseName ps.phase)), ("start", Json.num ps.start), ("finish", Json.num ps.finish), ("events", Json.num ps.events.length)] := rfl

theorem renderTraceJson_eq (tenant runId : String) (v : TraceView) (ev : EvidenceStatus) :
    renderTraceJson tenant runId v ev =
      (Json.mkObj [
        ("tenant", .str tenant),
        ("run", .str runId),
        ("events", Json.num v.eventCount),
        ("complete", .bool v.complete),
        ("dead", .bool v.dead),
        ("phases", Json.arr (v.phases.map phaseJson).toArray),
        ("gaps", Json.arr (v.gaps.map gapJson).toArray),
        ("evidence", evidenceJson ev)
      ]).compress := rfl

theorem renderTraceHuman_eq (tenant runId : String) (v : TraceView) (ev : EvidenceStatus) :
    renderTraceHuman tenant runId v ev =
      let statusStr := if v.dead then "dead" else if v.complete then "complete" else "incomplete"
      let evStr := match ev with
        | .unconfigured => "unconfigured"
        | .intact count hd => s!"intact ({count} chunks, head={hd})"
        | .broken idx => s!"broken (first bad chunk={idx})"
      let phaseLines := v.phases.map fun p =>
        s!"  phase {phaseName p.phase}: start={p.start} finish={p.finish} events={p.events.length}"
      let gapLines := if v.gaps.isEmpty then ["  gaps: none"] else
        v.gaps.map fun g => s!"  gap: {gapLabel g}"
      String.intercalate "
" ([
        s!"run {runId} (tenant={tenant}): {statusStr}, events={v.eventCount}, evidence={evStr}"
      ] ++ phaseLines ++ gapLines) := rfl

theorem refusalMessage_noEvents :
    refusalMessage .noEvents = "lung-telemetry: trace refused: no events found for run" := rfl

theorem refusalMessage_mixedRuns :
    refusalMessage .mixedRuns = "lung-telemetry: trace refused: mixed runs in query response" := rfl

theorem refusalMessage_conflict (s : Nat) :
    refusalMessage (.conflict s) = s!"lung-telemetry: trace refused: conflicting events at seq {s}" := rfl

theorem refusalMessage_distinct_noEvents_mixedRuns :
    refusalMessage .noEvents ≠ refusalMessage .mixedRuns := by decide

-- Non-vacuity witnesses
#guard parseTraceCli ["trace", "--run", "r0"] == some { runId := some "r0" }
#guard parseTraceCli ["trace", "prof.json", "--run", "r0", "--tenant", "t0", "--human", "--evidence"] ==
    some { profile := some "prof.json", runId := some "r0", tenant := some "t0", human := true, requireEvidence := true }
#guard parseTraceCli ["trace", "--bogus"] == none
example : parseTraceCli ["trace"] = none := rfl
example : parseTraceCli ["ship", "--run", "r0"] = none := rfl
example : refusalMessage .noEvents ≠ refusalMessage .mixedRuns := by decide
#guard (Json.parse (renderTraceJson "t0" "r0" ⟨1, [], [], true, false⟩ .unconfigured)).toOption.bind (fun j => (j.getObjVal? "tenant").toOption) == some (.str "t0")
#guard renderTraceHuman "t0" "r0" ⟨1, [], [], true, false⟩ .unconfigured ==
    "run r0 (tenant=t0): complete, events=1, evidence=unconfigured\n  gaps: none"



/-! ## FlightRead query, config validation, and JSONEachRow decoding -/

/-- Upper-case environment variable identifier (`[A-Z][A-Z0-9_]*`), never a raw secret value. -/
def isEnvVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isUpper && cs.all fun x => x.isUpper || x.isDigit || x == '_'

/-- Safe SQL/URL identifier (`[A-Za-z_][A-Za-z0-9_]*`) for database names. -/
def isSafeIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun x => x.isAlpha || x.isDigit || x == '_'

/-- Strip a single trailing `/` from an endpoint URL. -/
def trimSlash (s : String) : String :=
  match s.toList.reverse with
  | '/' :: rest => String.ofList rest.reverse
  | _ => s

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + (n - 10))

/-- Percent-encode a query parameter value (UTF-8 bytes, keeping unreserved + `:` literal). -/
def pctEncode (s : String) : String :=
  String.join (s.toUTF8.toList.map fun b =>
    let n := b.toNat
    let ch := Char.ofNat n
    if ch.isAlpha || ch.isDigit || ch == '-' || ch == '_' || ch == '.' || ch == ':' then String.singleton ch
    else String.ofList ['%', hexDigit (n / 16), hexDigit (n % 16)])

/-- Analytical-sink connection settings (all data, no hardcoded defaults or credentials). -/
structure ReadConfig where
  endpoint : String
  database : String
  user : String
  passwordEnv : String
  timeoutMs : UInt32 := 30000
  deriving DecidableEq, Repr

/-- Typed refusals of `FlightRead` (never embeds any secret value). -/
inductive ReadError where
  | badConfig (key : String)
  | unsetEnv (varName : String)
  | transport (msg : String)
  | badRow (rowIndex : Nat) (msg : String)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

/-- SQL `SELECT` statement for one `(tenant, run)` in `JSONEachRow` format. -/
def selectQuery (database : String) : String :=
  s!"SELECT * FROM {database}.telemetry_events FINAL WHERE tenant = \{tenant:String} AND run = \{run:String} ORDER BY seq ASC FORMAT JSONEachRow"

/-- Analytical-sink HTTP query URL with bound `tenant` and `run` query parameters. -/
def queryUrl (cfg : ReadConfig) (tenant run : String) : String :=
  s!"{trimSlash cfg.endpoint}/?database={pctEncode cfg.database}&param_tenant={pctEncode tenant}&param_run={pctEncode run}&query={pctEncode (selectQuery cfg.database)}"

/-- Validate `ReadConfig` fail-closed without touching I/O. -/
def validateReadConfig (cfg : ReadConfig) : Except ReadError Unit :=
  if cfg.endpoint.isEmpty then .error (.badConfig "endpoint")
  else if !isSafeIdent cfg.database then .error (.badConfig "database")
  else if cfg.user.isEmpty then .error (.badConfig "user")
  else if !isEnvVarName cfg.passwordEnv then .error (.badConfig "passwordEnv")
  else if cfg.timeoutMs == 0 then .error (.badConfig "timeoutMs")
  else .ok ()

/-- Resolve a credential from an optional environment variable value: never embeds the secret value in a refusal. -/
def resolveReadCred (varName : String) (val : Option String) : Except ReadError String :=
  match val with
  | some s => if s.isEmpty then .error (.unsetEnv varName) else .ok s
  | none => .error (.unsetEnv varName)

/-- Open a `FlightRead` handle over an abstract monad `m`, validating `cfg` and resolving `cfg.passwordEnv` fail-closed. -/
def openReadM {m : Type → Type} [Monad m] {H : Type}
    (getEnv : String → m (Option String))
    (mk : ReadConfig → String → H)
    (cfg : ReadConfig) : m (Except ReadError H) := do
  match validateReadConfig cfg with
  | .error e => pure (.error e)
  | .ok () =>
    match resolveReadCred cfg.passwordEnv (← getEnv cfg.passwordEnv) with
    | .error e => pure (.error e)
    | .ok pw => pure (.ok (mk cfg pw))

/-- Decode non-empty `JSONEachRow` lines sequentially, failing closed with `ReadError.badRow` on the first invalid line. -/
def decodeRowsGo (idx : Nat) (ls : List String) (acc : List Event) : Except ReadError (List Event) :=
  match ls with
  | [] => .ok acc.reverse
  | l :: rest =>
    match Json.parse l with
    | .error err => .error (.badRow idx err)
    | .ok j =>
      match TelemetryEvent.decode j with
      | .error r => .error (.badRow idx (reprStr r))
      | .ok ev => decodeRowsGo (idx + 1) rest (ev :: acc)

/-- Decode a `JSONEachRow` response body into typed `TelemetryEvent.Event` rows. -/
def decodeRows (body : String) : Except ReadError (List Event) :=
  decodeRowsGo 0 ((body.splitOn "\n").filter (· != "")) []

/-- Reconstructed run together with its phase spans and V1/V8 gap summary. -/
structure Report where
  record : FlightRecord
  «phases» : List PhaseSpan
  gaps : List Gap
  complete : Bool
  dead : Bool
  deriving DecidableEq, Repr

/-- Project a `FlightRecord` into a `Report`. -/
def Report.ofRecord (r : FlightRecord) : Report :=
  let gs := FlightRecord.gaps r
  { record := r
    «phases» := phasesOf r.events
    gaps := gs
    complete := gs.isEmpty
    dead := FlightRecord.dead r.events }

/-- ClickHouse HTTP authentication headers for `ReadConfig` and a resolved credential. -/
def readHeaders (cfg : ReadConfig) (password : String) : String :=
  s!"X-ClickHouse-User: {cfg.user}\nX-ClickHouse-Key: {password}"

/-- Fetch and decode `TelemetryEvent.Event` rows for `(tenant, run)` over an abstract HTTP GET effect. -/
def readEventsM {m : Type → Type} [Monad m]
    (get : String → String → m (Except String String))
    (cfg : ReadConfig) (password tenant run : String) : m (Except ReadError (List Event)) := do
  match ← get (queryUrl cfg tenant run) (readHeaders cfg password) with
  | .error msg => pure (.error (.transport msg))
  | .ok body => pure (decodeRows body)

/-- Fetch, decode, and reconstruct a `FlightRecord` for `(tenant, run)` over an abstract HTTP GET effect. -/
def reconstructRunM {m : Type → Type} [Monad m]
    (get : String → String → m (Except String String))
    (cfg : ReadConfig) (password tenant run : String) : m (Except ReadError FlightRecord) := do
  match ← readEventsM get cfg password tenant run with
  | .error e => pure (.error e)
  | .ok evs =>
    match reconstruct evs with
    | .error r => pure (.error (.refused r))
    | .ok rec => pure (.ok rec)

/-- Fetch, decode, reconstruct, and summarize a `Report` for `(tenant, run)` over an abstract HTTP GET effect. -/
def inspectM {m : Type → Type} [Monad m]
    (get : String → String → m (Except String String))
    (cfg : ReadConfig) (password tenant run : String) : m (Except ReadError Report) := do
  match ← reconstructRunM get cfg password tenant run with
  | .error e => pure (.error e)
  | .ok rec => pure (.ok (Report.ofRecord rec))

/-! ### FlightRead theorems and non-vacuity witnesses -/

theorem selectQuery_eq (db : String) :
    selectQuery db =
      "SELECT * FROM " ++ db ++ ".telemetry_events FINAL WHERE tenant = {tenant:String} AND run = {run:String} ORDER BY seq ASC FORMAT JSONEachRow" :=
  rfl

theorem queryUrl_eq (cfg : ReadConfig) (tenant run : String) :
    queryUrl cfg tenant run =
      trimSlash cfg.endpoint ++ "/?database=" ++ pctEncode cfg.database ++
        "&param_tenant=" ++ pctEncode tenant ++
        "&param_run=" ++ pctEncode run ++
        "&query=" ++ pctEncode (selectQuery cfg.database) :=
  rfl

theorem validateReadConfig_ok (cfg : ReadConfig) :
    validateReadConfig cfg = .ok () ↔
      cfg.endpoint.isEmpty = false ∧
      isSafeIdent cfg.database = true ∧
      cfg.user.isEmpty = false ∧
      isEnvVarName cfg.passwordEnv = true ∧
      cfg.timeoutMs ≠ 0 := by
  unfold validateReadConfig
  by_cases h1 : cfg.endpoint.isEmpty = true
  · simp [h1]
  · have h1' : cfg.endpoint.isEmpty = false := Bool.eq_false_iff.mpr h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases h2 : isSafeIdent cfg.database = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases h3 : cfg.user.isEmpty = true
      · simp [h3]
      · have h3' : cfg.user.isEmpty = false := Bool.eq_false_iff.mpr h3
        simp only [h3', Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases h4 : isEnvVarName cfg.passwordEnv = true
        · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases h5 : (cfg.timeoutMs == 0) = true
          · have h5' : cfg.timeoutMs = 0 := beq_iff_eq.mp h5
            simp [h5']
          · have h5' : (cfg.timeoutMs == 0) = false := Bool.eq_false_iff.mpr h5
            have h5'' : cfg.timeoutMs ≠ 0 := by intro heq; rw [heq] at h5'; simp at h5'
            simp [h5', h5'']
        · have h4' : isEnvVarName cfg.passwordEnv = false := Bool.eq_false_iff.mpr h4
          simp [h4']
    · have h2' : isSafeIdent cfg.database = false := Bool.eq_false_iff.mpr h2
      simp [h2']

theorem resolveReadCred_no_secret (varName : String) (val : Option String) (r : ReadError)
    (h : resolveReadCred varName val = .error r) : r = .unsetEnv varName := by
  unfold resolveReadCred at h
  cases val with
  | none => injection h with h'; exact h'.symm
  | some s =>
    by_cases hs : s.isEmpty = true
    · simp [hs] at h; exact h.symm
    · simp [hs] at h

theorem openReadM_bad_config {m : Type → Type} [Monad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : ReadConfig → String → H)
    (cfg : ReadConfig) (e : ReadError) (h : validateReadConfig cfg = .error e) :
    openReadM getEnv mk cfg = pure (.error e) := by
  simp [openReadM, h]

theorem openReadM_unset_env {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : ReadConfig → String → H) (cfg : ReadConfig)
    (h : validateReadConfig cfg = .ok ()) :
    openReadM (m := m) (fun _ => pure none) mk cfg = pure (.error (.unsetEnv cfg.passwordEnv)) := by
  simp [openReadM, h, resolveReadCred]

theorem decodeRows_of_lines_nil (body : String) (h : (body.splitOn "\n").filter (· != "") = []) :
    decodeRows body = .ok [] := by
  simp [decodeRows, h, decodeRowsGo]

theorem decodeRowsGo_nil (idx : Nat) (acc : List Event) :
    decodeRowsGo idx [] acc = .ok acc.reverse := rfl

theorem decodeRowsGo_bad_json (idx : Nat) (l : String) (rest : List String) (acc : List Event) (err : String)
    (h : Json.parse l = .error err) :
    decodeRowsGo idx (l :: rest) acc = .error (.badRow idx err) := by
  simp [decodeRowsGo, h]

theorem decodeRowsGo_ok_cons (idx : Nat) (l : String) (rest : List String) (acc : List Event)
    (j : Json) (ev : Event) (hj : Json.parse l = .ok j) (hd : TelemetryEvent.decode j = .ok ev) :
    decodeRowsGo idx (l :: rest) acc = decodeRowsGo (idx + 1) rest (ev :: acc) := by
  simp [decodeRowsGo, hj, hd]

theorem readHeaders_eq (cfg : ReadConfig) (password : String) :
    readHeaders cfg password = "X-ClickHouse-User: " ++ cfg.user ++ "\nX-ClickHouse-Key: " ++ password :=
  rfl

theorem Report.ofRecord_eq (r : FlightRecord) :
    Report.ofRecord r =
      { record := r
        «phases» := phasesOf r.events
        gaps := FlightRecord.gaps r
        complete := (FlightRecord.gaps r).isEmpty
        dead := FlightRecord.dead r.events } :=
  rfl

theorem readEventsM_transport {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : ReadConfig) (password tenant run msg : String) :
    readEventsM (m := m) (fun _ _ => pure (.error msg)) cfg password tenant run = pure (.error (.transport msg)) := by
  simp [readEventsM]

theorem readEventsM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : ReadConfig) (password tenant run body : String) :
    readEventsM (m := m) (fun _ _ => pure (.ok body)) cfg password tenant run = pure (decodeRows body) := by
  simp [readEventsM]

theorem reconstructRunM_transport {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : ReadConfig) (password tenant run msg : String) :
    reconstructRunM (m := m) (fun _ _ => pure (.error msg)) cfg password tenant run = pure (.error (.transport msg)) := by
  simp [reconstructRunM, readEventsM]

theorem reconstructRunM_decode_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (get : String → String → m (Except String String))
    (cfg : ReadConfig) (password tenant run : String) (e : ReadError)
    (h : readEventsM get cfg password tenant run = pure (.error e)) :
    reconstructRunM get cfg password tenant run = pure (.error e) := by
  simp [reconstructRunM, h]

theorem reconstructRunM_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : ReadConfig) (password tenant run body : String) (evs : List Event) (r : Refusal)
    (hd : decodeRows body = .ok evs) (hr : reconstruct evs = .error r) :
    reconstructRunM (m := m) (fun _ _ => pure (.ok body)) cfg password tenant run = pure (.error (.refused r)) := by
  simp [reconstructRunM, readEventsM, hd, hr]

theorem inspectM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (get : String → String → m (Except String String))
    (cfg : ReadConfig) (password tenant run : String) (rec : FlightRecord)
    (h : reconstructRunM get cfg password tenant run = pure (.ok rec)) :
    inspectM get cfg password tenant run = pure (.ok (Report.ofRecord rec)) := by
  simp [inspectM, h]

theorem inspectM_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (get : String → String → m (Except String String))
    (cfg : ReadConfig) (password tenant run : String) (e : ReadError)
    (h : reconstructRunM get cfg password tenant run = pure (.error e)) :
    inspectM get cfg password tenant run = pure (.error e) := by
  simp [inspectM, h]

-- Non-vacuity witnesses
private def sampleReadCfg : ReadConfig :=
  { endpoint := "http://127.0.0.1:8123/", database := "lung_tel", user := "lung_reader", passwordEnv := "LUNG_KEY", timeoutMs := 5000 }

#guard (match validateReadConfig sampleReadCfg with | .ok () => true | .error _ => false) == true
#guard (match validateReadConfig { sampleReadCfg with database := "bad-db!" } with | .error (.badConfig "database") => true | _ => false) == true
#guard (match validateReadConfig { sampleReadCfg with passwordEnv := "not_upper!" } with | .error (.badConfig "passwordEnv") => true | _ => false) == true
#guard (queryUrl sampleReadCfg "t0" "r0").startsWith "http://127.0.0.1:8123/?database=lung_tel&param_tenant=t0&param_run=r0&query=SELECT%20" == true
example : resolveReadCred "LUNG_KEY" none = .error (.unsetEnv "LUNG_KEY") := rfl
example : resolveReadCred "LUNG_KEY" (some "") = .error (.unsetEnv "LUNG_KEY") := rfl
example : resolveReadCred "LUNG_KEY" (some "secret") = .ok "secret" := rfl
example : openReadM (m := Id) (fun _ => none) (fun c pw => (c, pw)) sampleReadCfg = .error (.unsetEnv "LUNG_KEY") := rfl
example : openReadM (m := Id) (fun _ => some "pw") (fun c pw => (c, pw)) { sampleReadCfg with endpoint := "" } = .error (.badConfig "endpoint") := rfl
#guard (match decodeRows ((ev 1 100 .enqueued).line ++ "\n") with | .ok [e] => e == ev 1 100 .enqueued | _ => false) == true
#guard (match decodeRows "{not-json}\n" with | .error (.badRow 0 _) => true | _ => false) == true
example : readEventsM (m := Id) (fun _ _ => .error "down") sampleReadCfg "pw" "t0" "r0" = .error (.transport "down") := rfl
#guard (match reconstructRunM (m := Id) (fun _ _ => .ok "") sampleReadCfg "pw" "t0" "r0" with | .error (.refused .noEvents) => true | _ => false) == true
#guard (match inspectM (m := Id) (fun _ _ => .ok "") sampleReadCfg "pw" "t0" "r0" with | .error (.refused .noEvents) => true | _ => false) == true
#guard (match readEventsM (m := Id) (fun _ _ => .ok ((ev 1 100 .enqueued).line ++ "\n")) sampleReadCfg "pw" "t0" "r0" with | .ok [e] => e == ev 1 100 .enqueued | _ => false) == true
#guard (Report.ofRecord ⟨"r0", landedRun⟩).complete == true

end LungSpec.FlightRecord

