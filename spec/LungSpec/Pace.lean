import LungSpec.CauseChange

/-! # Pace: when a steward feeds the queue, plans, or stops feeding

Decision 0053 (duty 5, duty 7 and "Safe"): the rule that keeps the trains moving is CODE over typed facts. On 2026-11-18 the fleet was idle for an hour with a backlog of known work, because the rule lived in a conversation. This module is the rule: typed facts in, one decision out.

Code decides on typed data only. `Facts` are numbers a port reads from the queue, the backlog and the machines: `freeSlots` is the machines' own headroom (how many claims the hosts could take right now), never a number chosen here. `Outcome` rows are the typed kind and blocked flag a worker's outcome record carries (`BlockDigest.Row`, `Requeue`), compared whole; nothing here reads prose. Nothing names a project, a host or a person.

`decide` feeds `min (freeSlots - queued) backlogReady` items when that is positive; plans when there is capacity to spare (`queued < freeSlots`) but the backlog has nothing ready; otherwise is quiet.

`circuit` is the ONE bound this module adds: when the newest two outcomes are both blocked with the same typed kind `k`, it answers `some k`. It protects money and the fleet from feeding the same failure again and again; it is named in `docs/limits.md` with that harm. It is a plain `Option String` the steward reads: this module does not decide what the halt blocks.

Theorems:
* `decide_feed_bounded`: a feed is positive, never above the backlog's ready entries and never above the free capacity not already queued.
* `decide_idle_with_work`: capacity free (more slots than queued) and a ready backlog: it feeds, never quiet and never plans (the rule whose absence left the fleet idle).
* `decide_quiet_when_full`: queued at or above the free slots: never feeds, never plans.
* `decide_plan_only_without_work`: a plan means spare capacity and nothing ready in the backlog.
* `decide_total`: every `Facts` has exactly one decision.
* `decide_monotone`: more backlog never feeds less, more queued never feeds more.
* `circuit_two_same`, `circuit_landing_resets`, `circuit_different_kinds`, `circuit_short`: two blocked of one kind at the head give that kind; a landed outcome at the head gives none; two blocked of different kinds give none; fewer than two outcomes give none.
Each has a witness (`witness_*`) over small literals. -/
namespace LungSpec
namespace Pace

/-- What a port reads: the machines' headroom, the queue, the backlog. -/
structure Facts where
  /-- How many claims the hosts could take right now (the machines' own headroom). -/
  freeSlots : Nat
  /-- Ready items waiting in the queue, not yet claimed. -/
  queued : Nat
  /-- Entries of the backlog that are ready and conflict-free. -/
  backlogReady : Nat
  deriving Repr, DecidableEq

inductive Decision where
  | feed (n : Nat)
  | plan
  | quiet
  deriving Repr, DecidableEq

/-- Feed the smaller of the spare capacity and the ready backlog when that is positive; plan when there is spare capacity but nothing ready; else stay quiet. -/
def decide (f : Facts) : Decision :=
  if 0 < min (f.freeSlots - f.queued) f.backlogReady then .feed (min (f.freeSlots - f.queued) f.backlogReady)
  else if f.queued < f.freeSlots then .plan
  else .quiet

/-- How many items a decision feeds. -/
def Decision.fed : Decision → Nat
  | .feed n => n
  | _ => 0

theorem decide_feed_bounded (f : Facts) (n : Nat) (h : decide f = .feed n) :
    0 < n ∧ n ≤ f.backlogReady ∧ n ≤ f.freeSlots - f.queued := by
  unfold decide at h
  split at h
  · rename_i hp
    cases h
    exact ⟨hp, Nat.min_le_right _ _, Nat.min_le_left _ _⟩
  · split at h <;> cases h

theorem decide_idle_with_work (f : Facts) (hc : f.queued < f.freeSlots) (hb : 0 < f.backlogReady) :
    decide f = .feed (min (f.freeSlots - f.queued) f.backlogReady) := by
  unfold decide
  have : 0 < min (f.freeSlots - f.queued) f.backlogReady := by
    apply Nat.lt_min.mpr
    exact ⟨by omega, hb⟩
  simp [this]

theorem decide_quiet_when_full (f : Facts) (h : f.freeSlots ≤ f.queued) : decide f = .quiet := by
  unfold decide
  have h0 : f.freeSlots - f.queued = 0 := by omega
  have h1 : ¬ f.queued < f.freeSlots := by omega
  simp [h0, h1]

theorem decide_plan_only_without_work (f : Facts) (h : decide f = .plan) :
    f.backlogReady = 0 ∧ f.queued < f.freeSlots := by
  unfold decide at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · rename_i hq
      refine ⟨?_, hq⟩
      have : f.freeSlots - f.queued ≠ 0 := by omega
      by_cases hb : f.backlogReady = 0
      · exact hb
      · exfalso; apply hn; apply Nat.lt_min.mpr; omega
    · cases h

theorem decide_total (f : Facts) : ∃ d, decide f = d ∧ ∀ d', decide f = d' → d' = d := ⟨decide f, rfl, fun _ h => h.symm⟩

theorem decide_monotone :
    (∀ s q b b', b ≤ b' → (decide ⟨s, q, b⟩).fed ≤ (decide ⟨s, q, b'⟩).fed) ∧
    (∀ s q q' b, q ≤ q' → (decide ⟨s, q', b⟩).fed ≤ (decide ⟨s, q, b⟩).fed) := by
  have key : ∀ s q b, (decide ⟨s, q, b⟩).fed = min (s - q) b := by
    intro s q b
    unfold decide
    dsimp only
    split
    · rfl
    · rename_i hn
      have : min (s - q) b = 0 := by omega
      rw [this]
      split <;> rfl
  constructor
  · intro s q b b' h
    rw [key, key]
    omega
  · intro s q q' b h
    rw [key, key]
    omega

/-! ## The circuit -/

/-- One finished item, as its typed outcome record says: the kind, whether it was blocked, and the item's class. -/
structure Outcome where
  kind : String
  blocked : Bool
  cls : String
  deriving Repr, DecidableEq

/-- `recent` is newest first. The kind `k` when the newest two outcomes are both blocked with the same kind `k`, else none. The one bound this adds: it protects money and the fleet from feeding the same failure again and again (`docs/limits.md`). The steward reads it; what it blocks is not decided here. -/
def circuit (recent : List Outcome) : Option String :=
  match recent with
  | a :: b :: _ => if a.blocked && b.blocked && a.kind == b.kind then some a.kind else none
  | _ => none

theorem circuit_two_same (a b : Outcome) (rest : List Outcome) (ha : a.blocked = true) (hb : b.blocked = true)
    (hk : a.kind = b.kind) : circuit (a :: b :: rest) = some a.kind := by
  simp [circuit, ha, hb, hk]

theorem circuit_landing_resets (a : Outcome) (rest : List Outcome) (ha : a.blocked = false) : circuit (a :: rest) = none := by
  cases rest with
  | nil => rfl
  | cons b rs => simp [circuit, ha]

theorem circuit_different_kinds (a b : Outcome) (rest : List Outcome) (hk : a.kind ≠ b.kind) : circuit (a :: b :: rest) = none := by
  simp [circuit, hk]

theorem circuit_short (recent : List Outcome) (h : recent.length < 2) : circuit recent = none := by
  match recent, h with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: t, h => exact absurd h (by simp only [List.length_cons]; omega)

/-! ## Witnesses -/

def oc (kind : String) (blocked : Bool) : Outcome := ⟨kind, blocked, "c"⟩

theorem witness_feed_bounded :
    decide ⟨4, 1, 5⟩ = .feed 3 ∧ decide ⟨4, 1, 2⟩ = .feed 2 := by decide +kernel

theorem witness_idle_with_work : decide ⟨3, 0, 7⟩ = .feed 3 ∧ (0 : Nat) < 3 ∧ (0 : Nat) < 7 := by decide +kernel

theorem witness_quiet_when_full :
    decide ⟨2, 2, 5⟩ = .quiet ∧ decide ⟨2, 3, 0⟩ = .quiet ∧ decide ⟨0, 0, 5⟩ = .quiet := by decide +kernel

theorem witness_plan : decide ⟨3, 1, 0⟩ = .plan := by decide +kernel

theorem witness_total : decide ⟨1, 0, 0⟩ = .plan ∧ decide ⟨1, 1, 1⟩ = .quiet ∧ decide ⟨1, 0, 1⟩ = .feed 1 := by decide +kernel

theorem witness_monotone :
    (decide ⟨5, 1, 2⟩).fed ≤ (decide ⟨5, 1, 3⟩).fed ∧ (decide ⟨5, 2, 3⟩).fed ≤ (decide ⟨5, 1, 3⟩).fed ∧
    (decide ⟨5, 1, 2⟩).fed = 2 ∧ (decide ⟨5, 1, 3⟩).fed = 3 ∧ (decide ⟨5, 2, 3⟩).fed = 3 := by decide +kernel

theorem witness_circuit_two_same : circuit [oc "fuse" true, oc "fuse" true, oc "x" false] = some "fuse" := by decide +kernel

theorem witness_circuit_landing : circuit [oc "fuse" false, oc "fuse" true, oc "fuse" true] = none := by decide +kernel

theorem witness_circuit_different : circuit [oc "fuse" true, oc "runFailed" true] = none := by decide +kernel

theorem witness_circuit_short : circuit [] = none ∧ circuit [oc "fuse" true] = none := by decide +kernel

/-! ## Cause-change-aware feeding circuit (K17) -/

/-- A finished outcome paired with its typed `CauseChange.Obs` (newest first). -/
structure ObservedOutcome where
  outcome : Outcome
  mainSha : Option String := none
  binarySha : Option String := none
  deriving Repr, DecidableEq

/-- Project an `ObservedOutcome` to a `CauseChange.Entry`. -/
def ObservedOutcome.toEntry (o : ObservedOutcome) : CauseChange.Entry :=
  if o.outcome.blocked then
    .blocked ⟨o.outcome.kind, o.mainSha, o.binarySha⟩
  else
    .landed

/-- Feeding circuit with cause-change observation: returns `some k` to halt when
`CauseChange.circuitDecision` returns `.halt k`, and `none` to keep feeding when
it returns `.feed` (including when the newest two outcomes share a kind but `mainSha` or `binarySha` changed). -/
def circuitWithCause (recent : List ObservedOutcome) : Option String :=
  match CauseChange.circuitDecision (recent.map ObservedOutcome.toEntry) with
  | .halt k => some k
  | .feed => none

/-- **Cause-changed circuit reset**: two blocked outcomes of the same kind reset the circuit to `none`
when `causeChanged` holds between the previous and current observations. -/
theorem circuitWithCause_changed_resets (curr prev : ObservedOutcome) (rest : List ObservedOutcome)
    (hcb : curr.outcome.blocked = true) (hpb : prev.outcome.blocked = true)
    (hc : CauseChange.causeChanged ⟨prev.outcome.kind, prev.mainSha, prev.binarySha⟩
            ⟨curr.outcome.kind, curr.mainSha, curr.binarySha⟩ = true) :
    circuitWithCause (curr :: prev :: rest) = none := by
  simp [circuitWithCause, ObservedOutcome.toEntry, hcb, hpb,
        CauseChange.circuit_changed_feeds _ hc]

/-- **Unchanged cause preserves `circuit_two_same`**: two blocked outcomes of the same kind halt
with `some curr.outcome.kind` when `causeChanged` is `false`. -/
theorem circuitWithCause_unchanged_halts (curr prev : ObservedOutcome) (rest : List ObservedOutcome)
    (hcb : curr.outcome.blocked = true) (hpb : prev.outcome.blocked = true)
    (hk : curr.outcome.kind = prev.outcome.kind)
    (hc : CauseChange.causeChanged ⟨prev.outcome.kind, prev.mainSha, prev.binarySha⟩
            ⟨curr.outcome.kind, curr.mainSha, curr.binarySha⟩ = false) :
    circuitWithCause (curr :: prev :: rest) = some curr.outcome.kind := by
  have hd : CauseChange.circuitDecision
      (.blocked ⟨curr.outcome.kind, curr.mainSha, curr.binarySha⟩ ::
       .blocked ⟨prev.outcome.kind, prev.mainSha, prev.binarySha⟩ ::
       rest.map ObservedOutcome.toEntry) = .halt curr.outcome.kind :=
    (CauseChange.circuit_halt_iff _ _ _).mpr ⟨hk, hc⟩
  simp [circuitWithCause, ObservedOutcome.toEntry, hcb, hpb, hd]

/-- A landed outcome at the head resets `circuitWithCause` to `none`. -/
theorem circuitWithCause_landing_resets (curr : ObservedOutcome) (rest : List ObservedOutcome)
    (hl : curr.outcome.blocked = false) :
    circuitWithCause (curr :: rest) = none := by
  simp [circuitWithCause, ObservedOutcome.toEntry, hl, CauseChange.circuit_landing_resets]

/-- Fewer than two outcomes keeps `circuitWithCause` at `none`. -/
theorem circuitWithCause_short (recent : List ObservedOutcome) (h : recent.length < 2) :
    circuitWithCause recent = none := by
  have hlen : (recent.map ObservedOutcome.toEntry).length < 2 := by simpa using h
  simp [circuitWithCause, CauseChange.circuit_short _ hlen]

/-- Non-vacuity witnesses for `circuitWithCause`: two `fuse` blocks halt when `mainSha`/`binarySha`
are unchanged, and reset to `none` when `mainSha` or `binarySha` changes or on a landed outcome. -/
theorem witness_circuitWithCause :
    circuitWithCause [⟨oc "fuse" true, some "a", some "b"⟩, ⟨oc "fuse" true, some "a", some "b"⟩] = some "fuse" ∧
    circuitWithCause [⟨oc "fuse" true, some "a2", some "b"⟩, ⟨oc "fuse" true, some "a", some "b"⟩] = none ∧
    circuitWithCause [⟨oc "fuse" true, some "a", some "b2"⟩, ⟨oc "fuse" true, some "a", some "b"⟩] = none ∧
    circuitWithCause [⟨oc "fuse" false, some "a", some "b"⟩, ⟨oc "fuse" true, some "a", some "b"⟩, ⟨oc "fuse" true, some "a", some "b"⟩] = none ∧
    circuitWithCause [⟨oc "fuse" true, some "a", some "b"⟩] = none := by
  decide +kernel

end Pace
end LungSpec
