/-!
# Consequence-gated autonomy: the risk judgment

A system lets software agents decide for themselves, and reserves a decision for an
accountable human when the risk is too high. This file is the whole of the judgment:
the scales, how the facts about one candidate action combine into ONE risk, and
the predicate that says whether a human must decide.

Nothing here is specific to any product. Every scale is ordinal and finite. Every
function is total and pure.

The rule in one paragraph (the file proves each clause):

* Each consequence the action could have is rated by *likelihood* and *severity*
  (a table), after uncertainty has pushed both up.
* Cost, time, blast radius and partial irreversibility then lift that rating (two
  band-steps lift one level), by at most two levels in all. They are aggravators. They never create a floor.
* Three things are FLOORS, not weights: a reserved class, a consequence that
  cannot be recovered, and spend past the hard money cap. Any one of them makes the
  risk `unbounded`, which is above every threshold.
* The risk of an action is the worst of its consequences. An action with no assessed
  consequence is `unbounded`: not yet rated means a human decides.
* A human decides when the risk is at or above the cut. The cut is never above 3,
  and `unbounded` has rank 4, so a floor is reserved at every cut.
-/

namespace Gate

/-! ## The scales (all ordinal; the rank is the position, worst last) -/

/-- How likely a consequence is. -/
inductive Likelihood where
  | improbable | remote | occasional | probable | frequent
  deriving DecidableEq, Repr

/-- How bad a consequence is if it happens. -/
inductive Severity where
  | negligible | marginal | critical | catastrophic
  deriving DecidableEq, Repr

/-- Whether a consequence can be taken back. `undoable`: a verified way back exists.
`costly`: no clean undo, but the harm can be repaired or absorbed at a bounded price.
`unrecoverable`: harm that cannot be repaired (data destroyed, money gone, something
disclosed, people committed). -/
inductive Irreversibility where
  | undoable | costly | unrecoverable
  deriving DecidableEq, Repr

/-- Money, in bands relative to the accountable human's budget. `overCap` is spend
past the hard cap. -/
inductive Cost where
  | none | notable | heavy | overCap
  deriving DecidableEq, Repr

/-- Time and effort to do the action or to repair it. -/
inductive Time where
  | brief | long | veryLong
  deriving DecidableEq, Repr

/-- Blast radius: who is affected. -/
inductive Reach where
  | self | team | outsiders
  deriving DecidableEq, Repr

/-- How much the assessor trusts its own likelihood and severity estimates. -/
inductive Uncertainty where
  | known | doubtful | unknown
  deriving DecidableEq, Repr

/-- The class of a consequence. A deployment supplies the ids and says which are reserved. -/
abbrev Class := Nat

def Likelihood.rank : Likelihood → Nat
  | .improbable => 0 | .remote => 1 | .occasional => 2 | .probable => 3 | .frequent => 4
def Severity.rank : Severity → Nat
  | .negligible => 0 | .marginal => 1 | .critical => 2 | .catastrophic => 3
def Irreversibility.rank : Irreversibility → Nat
  | .undoable => 0 | .costly => 1 | .unrecoverable => 2
def Cost.rank : Cost → Nat
  | .none => 0 | .notable => 1 | .heavy => 2 | .overCap => 3
def Time.rank : Time → Nat
  | .brief => 0 | .long => 1 | .veryLong => 2
def Reach.rank : Reach → Nat
  | .self => 0 | .team => 1 | .outsiders => 2
def Uncertainty.rank : Uncertainty → Nat
  | .known => 0 | .doubtful => 1 | .unknown => 2

/-- The risk of a consequence or of an action. `unbounded` is above every cut. -/
inductive Risk where
  | low | medium | serious | high | unbounded
  deriving DecidableEq, Repr

def Risk.rank : Risk → Nat
  | .low => 0 | .medium => 1 | .serious => 2 | .high => 3 | .unbounded => 4

/-- A rank read back as a risk. Ranks above 4 read as `unbounded`. -/
def Risk.ofRank : Nat → Risk
  | 0 => .low | 1 => .medium | 2 => .serious | 3 => .high | _ => .unbounded

theorem Risk.rank_ofRank {n : Nat} (h : n ≤ 4) : (Risk.ofRank n).rank = n := by
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

/-- What a decision is. -/
inductive Decision where
  | autonomous | reserve
  deriving DecidableEq, Repr

/-! ## One consequence -/

/-- One thing that could happen if the action is taken. -/
structure Consequence where
  likelihood : Likelihood
  severity : Severity
  irreversibility : Irreversibility
  cost : Cost
  time : Time
  reach : Reach
  unsure : Uncertainty
  classes : List Class
  deriving Repr

/-- What the deployment fixes: the reserved classes, and whether an agent that acts
for the human (a delegate) may answer a decision that is reserved but not floored. -/
structure Policy where
  reserved : Class → Bool
  delegateMayAnswer : Bool

/-- The table of likelihood and severity. `s` and `l` are ranks. The reference table is
`min 3 (s + (l+1)/2 - 1)`: one row of four severities by five likelihoods, worse in each
direction never better. Any table that is monotone in both ranks may replace it. -/
def levelOf (s l : Nat) : Nat := min 3 (s + (l + 1) / 2 - 1)

/-- Uncertainty pushes the likelihood up by its rank, and the severity by half of it
(rounded down), each capped at the top of its scale. -/
def likelihoodUp (c : Consequence) : Nat := min 4 (c.likelihood.rank + c.unsure.rank)
def severityUp (c : Consequence) : Nat := min 3 (c.severity.rank + c.unsure.rank / 2)

/-- The aggravators: cost, time, blast radius and partial irreversibility. Every two
band-steps among them lift the level by one; all together by at most two levels. (Cost
counts up to `heavy`: `overCap` is a floor, not an aggravator.) -/
def aggravation (c : Consequence) : Nat :=
  min 2 ((min 2 c.cost.rank + c.time.rank + c.reach.rank + c.irreversibility.rank) / 2)

/-- The level of a consequence before the floors: 0 low, 1 medium, 2 serious, 3 high. -/
def baseLevel (c : Consequence) : Nat :=
  min 3 (levelOf (severityUp c) (likelihoodUp c) + aggravation c)

/-- A floor: the three things no weight can outvote. -/
def floored (p : Policy) (c : Consequence) : Bool :=
  c.classes.any p.reserved || Decidable.decide (c.irreversibility.rank = 2) || Decidable.decide (c.cost.rank = 3)

/-- The rank of a consequence: `4` (unbounded) when a floor applies. -/
def consequenceRank (p : Policy) (c : Consequence) : Nat :=
  if floored p c then 4 else baseLevel c

/-- The worst rank among a list of consequences (the empty list is 0 here; the
action-level rule below makes the empty list unbounded). -/
def maxRank (p : Policy) : List Consequence → Nat
  | [] => 0
  | c :: cs => max (consequenceRank p c) (maxRank p cs)

/-- An action is rated by its list of assessed consequences. -/
abbrev Action := List Consequence

/-- A floor applies to the action: some consequence is floored, or none was assessed. -/
def floorTouched (p : Policy) (a : Action) : Bool :=
  a.isEmpty || a.any (floored p)

/-- The rank of an action: the worst consequence, and `4` when nothing was assessed. -/
def actionRank (p : Policy) (a : Action) : Nat :=
  if a.isEmpty then 4 else maxRank p a

/-- The risk of an action. -/
def actionRisk (p : Policy) (a : Action) : Risk := Risk.ofRank (actionRank p a)

/-- The reserve predicate. `cut` is the first rank at which a human decides; it is read
as at most 3, so `unbounded` (rank 4) is reserved at every cut. -/
def verdict (cut : Nat) (r : Risk) : Decision :=
  if r.rank < min cut 3 then .autonomous else .reserve

/-- Who answers. `agent`: no one is asked. `delegate`: an agent acting for the human.
`human`: the accountable human only. -/
inductive Route where
  | agent | delegate | human
  deriving DecidableEq, Repr

def route (p : Policy) (cut : Nat) (a : Action) : Route :=
  if verdict cut (actionRisk p a) = .autonomous then .agent
  else if floorTouched p a then .human
  else if p.delegateMayAnswer then .delegate
  else .human

/-- The cut that applies to one decision: no wider than the policy's, the human's own
cap, or what was learned. Narrowing only. -/
def effectiveCut (policy cap learned : Nat) : Nat := min (min policy cap) (min learned 3)

/-! ## Order on consequences: "worse" -/

/-- `c ≤ c'`: `c'` is at least as bad as `c` in every field, and touches every class `c`
touches. -/
def Consequence.le (c c' : Consequence) : Prop :=
  c.likelihood.rank ≤ c'.likelihood.rank ∧ c.severity.rank ≤ c'.severity.rank ∧
  c.irreversibility.rank ≤ c'.irreversibility.rank ∧ c.cost.rank ≤ c'.cost.rank ∧
  c.time.rank ≤ c'.time.rank ∧ c.reach.rank ≤ c'.reach.rank ∧
  c.unsure.rank ≤ c'.unsure.rank ∧ (∀ k, k ∈ c.classes → k ∈ c'.classes)

/-- `a ≤ a'`: every consequence of `a` is covered by a worse or equal one of `a'`. -/
def Action.le (a a' : Action) : Prop :=
  ∀ c, c ∈ a → ∃ c', c' ∈ a' ∧ Consequence.le c c'

/-! ## Theorems -/

theorem Irreversibility.rank_le (x : Irreversibility) : x.rank ≤ 2 := by cases x <;> decide
theorem Cost.rank_le (x : Cost) : x.rank ≤ 3 := by cases x <;> decide

theorem levelOf_mono {s s' l l' : Nat} (hs : s ≤ s') (hl : l ≤ l') :
    levelOf s l ≤ levelOf s' l' := by
  unfold levelOf; omega

theorem levelOf_le_three (s l : Nat) : levelOf s l ≤ 3 := by unfold levelOf; omega

theorem baseLevel_le_three (c : Consequence) : baseLevel c ≤ 3 := by
  unfold baseLevel; omega

theorem consequenceRank_le_four (p : Policy) (c : Consequence) : consequenceRank p c ≤ 4 := by
  unfold consequenceRank; have := baseLevel_le_three c; split <;> omega

theorem consequenceRank_eq_four {p : Policy} {c : Consequence} (h : floored p c = true) :
    consequenceRank p c = 4 := by
  unfold consequenceRank; simp [h]

/-- A floor is monotone: a consequence at least as bad is floored if the lesser one is. -/
theorem floored_mono (p : Policy) {c c' : Consequence} (h : Consequence.le c c')
    (hf : floored p c = true) : floored p c' = true := by
  obtain ⟨_, _, hi, hc, _, _, _, hk⟩ := h
  have b1 := Irreversibility.rank_le c'.irreversibility
  have b2 := Cost.rank_le c'.cost
  unfold floored at *
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hf ⊢
  rcases hf with (⟨k, hk1, hk2⟩ | hi2) | hc2
  · left; left; exact ⟨k, hk k hk1, hk2⟩
  · left; right; omega
  · right; omega

/-- **Monotone (one consequence).** A worse likelihood, severity, irreversibility, cost,
time, reach, uncertainty, or one more class never LOWERS the risk. -/
theorem consequenceRank_mono (p : Policy) {c c' : Consequence} (h : Consequence.le c c') :
    consequenceRank p c ≤ consequenceRank p c' := by
  have hf := floored_mono p h
  obtain ⟨hl, hs, hi, hc, ht, hr, hu, _⟩ := h
  have hb : baseLevel c ≤ baseLevel c' := by
    unfold baseLevel aggravation severityUp likelihoodUp levelOf
    omega
  have b3 := baseLevel_le_three c'
  unfold consequenceRank
  by_cases h1 : floored p c = true
  · have h2 := hf h1; simp [h1, h2]
  · by_cases h2 : floored p c' = true
    · simp only [h1, h2]; simp; omega
    · simp only [h1, h2]; simp; exact hb

/-- **Uncertainty never lowers risk** (a special case of monotone, stated on its own). -/
theorem uncertainty_never_lowers (p : Policy) (c : Consequence) (u : Uncertainty)
    (h : c.unsure.rank ≤ u.rank) :
    consequenceRank p c ≤ consequenceRank p { c with unsure := u } := by
  apply consequenceRank_mono
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, h, fun _ hk => hk⟩

theorem le_maxRank (p : Policy) {c : Consequence} {a : Action} (h : c ∈ a) :
    consequenceRank p c ≤ maxRank p a := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    unfold maxRank
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

theorem maxRank_le (p : Policy) {a : Action} {n : Nat} (h : ∀ c, c ∈ a → consequenceRank p c ≤ n) :
    maxRank p a ≤ n := by
  induction a with
  | nil => unfold maxRank; omega
  | cons x xs ih =>
    unfold maxRank
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    omega

theorem isEmpty_false_of_mem {c : Consequence} {a : Action} (h : c ∈ a) : a.isEmpty = false := by
  cases a with
  | nil => simp at h
  | cons x xs => rfl

theorem isEmpty_false_of_ne {a : Action} (h : a ≠ []) : a.isEmpty = false := by
  cases a with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- **Monotone (action).** Making an assessed action worse, or adding a consequence to
it, never lowers its risk. (For an action with no assessed consequence the risk is
`unbounded`; completing the assessment may lower it, and that is intended.) -/
theorem actionRank_mono (p : Policy) {a a' : Action} (hne : a ≠ []) (h : Action.le a a') :
    actionRank p a ≤ actionRank p a' := by
  have hne' : a' ≠ [] := by
    intro he
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil a hne
    obtain ⟨c', hc', _⟩ := h c hc
    simp [he] at hc'
  have e1 := isEmpty_false_of_ne hne
  have e2 := isEmpty_false_of_ne hne'
  have key : maxRank p a ≤ maxRank p a' := by
    apply maxRank_le
    intro c hc
    obtain ⟨c', hc', hle⟩ := h c hc
    exact Nat.le_trans (consequenceRank_mono p hle) (le_maxRank p hc')
  unfold actionRank
  simp only [e1, e2]
  simpa using key

theorem maxRank_le_four (p : Policy) (b : Action) : maxRank p b ≤ 4 :=
  maxRank_le p (fun c _ => consequenceRank_le_four p c)

/-- Every action rank is at most 4. -/
theorem actionRank_le_four (p : Policy) (a : Action) : actionRank p a ≤ 4 := by
  unfold actionRank
  split
  · omega
  · exact maxRank_le_four p a

/-- The rank of the risk of an action is the rank of the action. -/
theorem actionRisk_rank (p : Policy) (a : Action) : (actionRisk p a).rank = actionRank p a :=
  Risk.rank_ofRank (actionRank_le_four p a)

/-- The verdict is monotone in the risk: a worse risk is never more autonomous. -/
theorem verdict_mono_risk (cut : Nat) {r r' : Risk} (h : r.rank ≤ r'.rank)
    (hr : verdict cut r = .reserve) : verdict cut r' = .reserve := by
  unfold verdict at *
  split at hr
  · simp at hr
  · split
    · omega
    · rfl

/-- **Threshold monotone.** Raising the cut (the autonomy ceiling) never reserves MORE. -/
theorem threshold_mono {cut cut' : Nat} (h : cut ≤ cut') (r : Risk)
    (hr : verdict cut' r = .reserve) : verdict cut r = .reserve := by
  unfold verdict at *
  split at hr
  · simp at hr
  · split
    · omega
    · rfl

/-- **Dominance: a floor is reserved at ANY cut.** `unbounded` is reserved whatever the
cut, even a cut larger than the scale. -/
theorem unbounded_reserved (cut : Nat) : verdict cut .unbounded = .reserve := by
  have h : ¬ (Risk.unbounded.rank < min cut 3) := by simp only [Risk.rank]; omega
  simp only [verdict, h, ite_false]

theorem rank_four_reserved (p : Policy) (a : Action) (h : 4 ≤ actionRank p a) (cut : Nat) :
    verdict cut (actionRisk p a) = .reserve := by
  have h6 := actionRisk_rank p a
  have h8 : ¬ ((actionRisk p a).rank < min cut 3) := by omega
  simp only [verdict, h8, ite_false]

theorem four_of_member (p : Policy) {a : Action} {c : Consequence} (hc : c ∈ a)
    (h4 : consequenceRank p c = 4) : 4 ≤ actionRank p a := by
  have hne := isEmpty_false_of_mem hc
  unfold actionRank; simp only [hne]; simp
  have := le_maxRank p hc; omega

/-- A consequence that touches a reserved class makes the action reserved at any cut. -/
theorem reserved_class_dominates (p : Policy) (a : Action) (c : Consequence) (hc : c ∈ a)
    (k : Class) (hk : k ∈ c.classes) (hp : p.reserved k = true) (cut : Nat) :
    verdict cut (actionRisk p a) = .reserve := by
  have hfl : floored p c = true := by
    unfold floored; simp only [Bool.or_eq_true, List.any_eq_true]
    left; left; exact ⟨k, hk, hp⟩
  exact rank_four_reserved p a (four_of_member p hc (consequenceRank_eq_four hfl)) cut

/-- **Dominance: an unrecoverable consequence is reserved at ANY cut.** -/
theorem unrecoverable_dominates (p : Policy) (a : Action) (c : Consequence) (hc : c ∈ a)
    (hi : c.irreversibility = .unrecoverable) (cut : Nat) :
    verdict cut (actionRisk p a) = .reserve := by
  have hfl : floored p c = true := by
    unfold floored; simp [hi, Irreversibility.rank]
  exact rank_four_reserved p a (four_of_member p hc (consequenceRank_eq_four hfl)) cut

/-- **Dominance: spend past the hard cap is reserved at ANY cut.** The money cap is the one
hard limit; everything else (time, reach) is a judgment, not a cap. -/
theorem over_cap_dominates (p : Policy) (a : Action) (c : Consequence) (hc : c ∈ a)
    (hi : c.cost = .overCap) (cut : Nat) :
    verdict cut (actionRisk p a) = .reserve := by
  have hfl : floored p c = true := by
    unfold floored; simp [hi, Cost.rank]
  exact rank_four_reserved p a (four_of_member p hc (consequenceRank_eq_four hfl)) cut

/-- **Not yet rated means a human decides.** An action with no assessed consequence is
reserved at any cut. -/
theorem unassessed_reserved (p : Policy) (cut : Nat) : verdict cut (actionRisk p []) = .reserve :=
  rank_four_reserved p [] (by simp [actionRank]) cut

/-- Every floor-touched action is reserved at any cut (the three floors and the empty
action together). -/
theorem floor_touched_reserved (p : Policy) (a : Action) (h : floorTouched p a = true) (cut : Nat) :
    verdict cut (actionRisk p a) = .reserve := by
  unfold floorTouched at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with he | ⟨c, hc, hf⟩
  · have : a = [] := by
      cases a with
      | nil => rfl
      | cons x xs => simp at he
    subst this; exact unassessed_reserved p cut
  · exact rank_four_reserved p a (four_of_member p hc (consequenceRank_eq_four hf)) cut

/-- **Totality and determinism.** `verdict` returns exactly one of two answers, and the
answer is autonomous exactly when the rank is under the cut (read as at most 3). -/
theorem verdict_iff (cut : Nat) (r : Risk) :
    verdict cut r = .autonomous ↔ r.rank < min cut 3 := by
  unfold verdict; split <;> simp_all

theorem decision_exclusive (cut : Nat) (r : Risk) :
    (verdict cut r = .autonomous ∨ verdict cut r = .reserve) ∧
    ¬ (verdict cut r = .autonomous ∧ verdict cut r = .reserve) := by
  unfold verdict; split <;> simp_all

/-- The route is total, and `agent` is exactly the autonomous decision. -/
theorem route_agent_iff (p : Policy) (cut : Nat) (a : Action) :
    route p cut a = .agent ↔ verdict cut (actionRisk p a) = .autonomous := by
  unfold route
  split
  · simp_all
  · split <;> (try split) <;> simp_all

/-- **A delegate never answers a floor.** If a floor applies, the route is `human`. -/
theorem floor_never_delegate (p : Policy) (cut : Nat) (a : Action) (h : floorTouched p a = true) :
    route p cut a = .human := by
  have := floor_touched_reserved p a h cut
  unfold route
  simp [this, h]

/-- **Narrowing never widens.** If the effective cut allows a decision to be autonomous,
the policy's cut, the human's cap, and the learned cut each allow it too. -/
theorem effective_cut_narrows (policy cap learned : Nat) (r : Risk)
    (h : verdict (effectiveCut policy cap learned) r = .autonomous) :
    verdict policy r = .autonomous ∧ verdict cap r = .autonomous ∧ verdict learned r = .autonomous := by
  rw [verdict_iff] at h
  rw [verdict_iff, verdict_iff, verdict_iff]
  unfold effectiveCut at h
  omega

/-! ### The same monotone law, field by field -/

theorem likelihood_mono (p : Policy) (c : Consequence) (x : Likelihood)
    (h : c.likelihood.rank ≤ x.rank) :
    consequenceRank p c ≤ consequenceRank p { c with likelihood := x } :=
  consequenceRank_mono p ⟨h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, fun _ hk => hk⟩

theorem severity_mono (p : Policy) (c : Consequence) (x : Severity)
    (h : c.severity.rank ≤ x.rank) :
    consequenceRank p c ≤ consequenceRank p { c with severity := x } :=
  consequenceRank_mono p ⟨Nat.le_refl _, h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, fun _ hk => hk⟩

theorem irreversibility_mono (p : Policy) (c : Consequence) (x : Irreversibility)
    (h : c.irreversibility.rank ≤ x.rank) :
    consequenceRank p c ≤ consequenceRank p { c with irreversibility := x } :=
  consequenceRank_mono p ⟨Nat.le_refl _, Nat.le_refl _, h, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, fun _ hk => hk⟩

theorem cost_mono (p : Policy) (c : Consequence) (x : Cost) (h : c.cost.rank ≤ x.rank) :
    consequenceRank p c ≤ consequenceRank p { c with cost := x } :=
  consequenceRank_mono p ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, h, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, fun _ hk => hk⟩

theorem time_mono (p : Policy) (c : Consequence) (x : Time) (h : c.time.rank ≤ x.rank) :
    consequenceRank p c ≤ consequenceRank p { c with time := x } :=
  consequenceRank_mono p ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, h,
    Nat.le_refl _, Nat.le_refl _, fun _ hk => hk⟩

theorem reach_mono (p : Policy) (c : Consequence) (x : Reach) (h : c.reach.rank ≤ x.rank) :
    consequenceRank p c ≤ consequenceRank p { c with reach := x } :=
  consequenceRank_mono p ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, h, Nat.le_refl _, fun _ hk => hk⟩

/-- One more class never lowers the risk (a reserved class raises it to the top). -/
theorem class_mono (p : Policy) (c : Consequence) (k : Class) :
    consequenceRank p c ≤ consequenceRank p { c with classes := k :: c.classes } :=
  consequenceRank_mono p ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ hk => List.mem_cons_of_mem _ hk⟩

end Gate
