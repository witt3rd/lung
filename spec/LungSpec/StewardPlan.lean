import LungSpec.Backlog
import LungSpec.Pace
import LungSpec.Charter
import LungSpec.Health
import LungSpec.BlockDigest
/-! # LungSpec.StewardPlan: the steward's whole decision as one proved function (decisions 0053 duties 5 and 7 and "Safe", 0055), **unwired**

The rule that keeps the trains moving, safely, is CODE over typed facts; a model judges only what to BUILD. This module is that rule, whole: typed `Inputs` in, a list of typed `Action`s out. A shadow steward, and later the real one,
are an interpreter over it: they read the facts from the queue, the journal and the repository, perform the actions, and decide nothing. Nothing imports it; no `impl/` binds it yet. Generic: no project, host, person or vendor is named; every
number is data (the charter's budget, the machines' free capacity, the stall window).

**Inputs.** The backlog (`Backlog.Backlog`); the live queue: `held` (the file keys of the items in it) and `queued` (their ids); the outcome rows since the last look (`BlockDigest.Row`) with the entry ids that landed or ended blocked in
EARLIER looks (`landedEarlier`, `blockedEarlier`: the steward's own memory; an entry's id is its queue item's id); the charter, the spend rows, `now`; the scorecard (`floors`, `readings`, `history`), the goals with their metric and target
(`Health.Goal`: the charter's goals as a port reads them) and the stall window; and `freeSlots`, the capacity a port supplies.

**The plan, in this order.** (1) A regressed floor (`Health.status`) or an open circuit (`Pace.circuit` over the rows, newest first) stops FEEDING this round: it yields `alert` and `askOwner`, no `submit`. (2) Otherwise no spendable budget
(`Charter.mayFeed` false: none, or used up) yields `askOwner budgetMissing`, no `submit`. (3) Otherwise `Pace.decide` over the facts decides: `feed n` yields a `submit` for each entry of `Backlog.select held n ready`; `plan` yields `plan`;
`quiet` yields `quiet`. (4) After all of it, a goal whose target is reached, whose metric nobody measures, or whose floor has stalled yields `proposeGoalChange`: a PROPOSAL to the owner, never an edit (the action has no charter edit in it).

* `plan_never_submits_over_budget`, `plan_never_submits_when_regressed`, `plan_never_submits_on_open_circuit`: in each case `submitted (plan i) = []`.
* `plan_submits_only_ready`: every submitted entry is in `Backlog.ready`: its dependencies landed, not queued, not blocked.
* `plan_submits_disjoint`: the submitted items pairwise share no file key and none with `held`.
* `plan_submits_bounded`: at most `Pace.decide`'s count: no more than the free capacity not already queued, no more than the ready backlog.
* `plan_idle_with_work_submits`: capacity free, queue empty, an entry ready, budget present, no regression, no circuit: it submits (the rule whose absence left the fleet idle).
* `plan_proposes_not_edits`: a goal change is only the action `proposeGoalChange`, of a goal that has a target; no action of a plan is a charter edit, and a charter edit always needs the owner.
* `plan_deterministic`: a permutation of the backlog (ids distinct) gives the same submitted ids.
* `plan_total`: every `Inputs` has a plan and it is never empty.
Each has a witness (`witness_*`) over small concrete inputs.

Not proved: that the facts are the truth about the queue, the journal or the machines (a port's data); which entries are worth building (a model's judgment). -/
namespace LungSpec.StewardPlan

/-- Why a goal change is proposed. -/
inductive GoalWhy where
  /-- The metric has reached the goal's target. -/
  | targetReached
  /-- Nobody has a reading of the goal's metric. -/
  | metricUnmeasured
  /-- The metric's floor has stopped moving. -/
  | metricStalled
  deriving DecidableEq, Repr

/-- Typed recommendation when a planning worker returns `items = []` instead of a new item wave. -/
inductive RecommendedStatus where
  /-- All initiative deliverables are landed; recommend closing the initiative. -/
  | completed
  /-- Initiative is blocked on an external dependency/decision; recommend parking until resolved. -/
  | waitingExternal
  deriving DecidableEq, Repr

/-- Stable wire string for `RecommendedStatus`. -/
def RecommendedStatus.toCode : RecommendedStatus → String
  | .completed => "completed"
  | .waitingExternal => "waiting_external"

/-- Parse `RecommendedStatus` from its wire string (`"completed"` | `"waiting_external"`). -/
def RecommendedStatus.ofString? : String → Option RecommendedStatus
  | "completed" => some .completed
  | "waiting_external" => some .waitingExternal
  | _ => none

/-- First-class typed outcome of a `plan-*` worker wave. -/
inductive PlannerOutcome (α : Type) where
  /-- Non-empty wave of planned items to import. -/
  | itemsWave (items : List α)
  /-- Empty `items: []` with an explicit `recommended_status` (`completed` | `waiting_external`) and `reason`. -/
  | emptyWithStatus (status : RecommendedStatus) (reason : String)
  /-- Legacy empty `items: []` without `recommended_status`. -/
  | emptyLegacy
  deriving DecidableEq, Repr

/-- Classify raw `(items, recommendedStatus?, reason)` into a typed `PlannerOutcome`. -/
def classifyPlannerOutcome {α : Type} (items : List α)
    (recommendedStatus? : Option RecommendedStatus) (reason : String) : PlannerOutcome α :=
  if items.isEmpty then
    match recommendedStatus? with
    | some st => .emptyWithStatus st reason
    | none => .emptyLegacy
  else
    .itemsWave items

/-- Steward disposition for a `PlannerOutcome`. -/
inductive PlannerDisposition where
  /-- Import the non-empty item wave. -/
  | importItems
  /-- Set `next_step = none` and open one concise Owner Ask (never emit a new plan wave). -/
  | parkAndAsk (status : RecommendedStatus) (reason : String)
  /-- Legacy empty-items completion check. -/
  | legacyEmpty
  deriving DecidableEq, Repr

/-- Map a typed `PlannerOutcome` to its `PlannerDisposition`. -/
def decidePlannerOutcome {α : Type} : PlannerOutcome α → PlannerDisposition
  | .itemsWave _ => .importItems
  | .emptyWithStatus st reason => .parkAndAsk st reason
  | .emptyLegacy => .legacyEmpty

/-- Whether a `PlannerDisposition` allows emitting a new plan wave (`false` for `parkAndAsk`). -/
def PlannerDisposition.allowsNewPlanWave : PlannerDisposition → Bool
  | .importItems => true
  | .parkAndAsk _ _ => false
  | .legacyEmpty => false

/-- Whether a legacy empty plan (`PlannerDisposition.legacyEmpty`) may complete an initiative.
    Used ONLY for legacy empty plans; explicit `RecommendedStatus` behavior is unchanged.
    `checklistAllows` is a typed fact from storage: explicitly empty legacy checklist or all landed/waived. -/
def legacyMayComplete (checklistAllows : Bool) (statuses : List String) : Bool :=
  checklistAllows && !statuses.any (fun s => s == "draft" || s == "ready" || s == "queued" || s == "claimed")

/-- What the steward must ask the owner. -/
inductive Ask where
  /-- There is no budget to feed from (none set, or used up in its window). -/
  | budgetMissing
  /-- The circuit is open: two blocks of this typed kind in a row. -/
  | circuitOpen (kind : String)
  /-- These metrics are below their floors. -/
  | regressed (metrics : List String)
  deriving DecidableEq, Repr

/-- What the steward does: the only ways a plan touches the world. There is no action that edits a charter. -/
inductive Action where
  /-- Send the backlog entry `entry`, touching `files`, to the queue. -/
  | submit (entry : String) (files : List String)
  /-- Propose to the owner that the goal on `metric` change. -/
  | proposeGoalChange (metric : String) (why : GoalWhy)
  /-- Ask the owner. -/
  | askOwner (what : Ask)
  /-- Nothing is ready: the steward's model plans the next items. -/
  | plan
  /-- Tell the alert port: a typed kind. -/
  | alert (kind : String)
  /-- Nothing to do. -/
  | quiet
  deriving DecidableEq, Repr

/-- The typed facts the steward reads. -/
structure Inputs where
  /-- The backlog. -/
  backlog : Backlog.Backlog
  /-- The file keys of the items now in the queue. -/
  held : List String
  /-- The ids of the items now in the queue. -/
  queued : List String
  /-- The outcome rows since the last look. -/
  rows : List BlockDigest.Row
  /-- The entry ids that landed in earlier looks. -/
  landedEarlier : List String
  /-- The entry ids that ended blocked in earlier looks. -/
  blockedEarlier : List String
  /-- The project's charter. -/
  charter : Charter.Charter
  /-- The spend rows. -/
  spend : List Charter.Spend
  /-- The scorecard's floors. -/
  floors : List Health.Floor
  /-- The scorecard's readings. -/
  readings : List Health.Reading
  /-- The floors' history. -/
  history : List Health.Entry
  /-- The goals, each with a metric and a target. -/
  goals : List Health.Goal
  /-- The stall window (the charter's data). -/
  stallWindow : Nat
  /-- The instant, in seconds. -/
  now : Nat
  /-- How many claims the machines could take now (a port supplies it). -/
  freeSlots : Nat

/-! ## The facts the rule reads -/

/-- The entry ids that landed: earlier looks and the rows since. -/
def landedIds (i : Inputs) : List String := i.landedEarlier ++ (i.rows.filter BlockDigest.isLanded).map (·.id)

/-- The entry ids that ended blocked: earlier looks and the rows since. -/
def blockedIds (i : Inputs) : List String := i.blockedEarlier ++ (i.rows.filter BlockDigest.isBlocked).map (·.id)

/-- The readiness facts of the backlog. -/
def facts (i : Inputs) : Backlog.Facts := ⟨landedIds i, i.queued, blockedIds i⟩

/-- The entries that can be sent. -/
def ready (i : Inputs) : List Backlog.Entry := Backlog.ready i.backlog (facts i)

/-- The pace facts: the free slots, the queued items, and the ready entries that are conflict-free (what a full selection takes). -/
def paceFacts (i : Inputs) : Pace.Facts :=
  ⟨i.freeSlots, i.queued.length, (Backlog.select i.held (ready i).length (ready i)).length⟩

/-- A row as the circuit reads it. -/
def toOutcome (r : BlockDigest.Row) : Pace.Outcome := ⟨r.kind, BlockDigest.isBlocked r, ""⟩

/-- The outcomes, newest first. -/
def recent (i : Inputs) : List Pace.Outcome := (BlockDigest.sortRows i.rows).reverse.map toOutcome

/-- Whether the scorecard says a floor regressed: the metrics, or none. -/
def regressionStop (i : Inputs) : List Action :=
  match Health.status (Health.verdicts i.floors i.readings) with
  | .regressed ms => [.alert "regressed", .askOwner (.regressed ms)]
  | _ => []

/-- An open circuit: its kind to the alert port and to the owner, or nothing. -/
def circuitStop (i : Inputs) : List Action :=
  match Pace.circuit (recent i) with
  | some k => [.alert k, .askOwner (.circuitOpen k)]
  | none => []

/-- What stops feeding this round. -/
def stops (i : Inputs) : List Action := regressionStop i ++ circuitStop i

/-- What a decision of the pace rule does to the queue. -/
def feed (i : Inputs) : Pace.Decision → List Action
  | .feed n => (Backlog.select i.held n (ready i)).map fun e => .submit e.id e.files
  | .plan => [.plan]
  | .quiet => [.quiet]

/-- Steps (1) to (3): stop, or ask for a budget, or feed by the pace rule. -/
def feeding (i : Inputs) : List Action :=
  match stops i with
  | a :: r => a :: r
  | [] =>
    if Charter.mayFeed i.charter i.now i.spend then feed i (Pace.decide (paceFacts i))
    else [.askOwner .budgetMissing]

/-- The action proposing a goal change, if the goal's progress calls for one. -/
def goalAction (i : Inputs) (ps : List Health.Progress) (g : Health.Goal) : Option Action :=
  match g.target with
  | none => none
  | some _ =>
    match Health.lookup ps g.metric with
    | none => none
    | some p =>
      if p.reached then some (.proposeGoalChange g.metric .targetReached)
      else if !(i.readings.any (·.metric == g.metric)) then some (.proposeGoalChange g.metric .metricUnmeasured)
      else if p.stalled then some (.proposeGoalChange g.metric .metricStalled)
      else none

/-- Step (4): the proposals to the owner. -/
def proposals (i : Inputs) : List Action :=
  i.goals.filterMap (goalAction i (Health.progressOf i.stallWindow i.goals i.readings i.floors i.history))

/-- **The steward's whole decision.** -/
def plan (i : Inputs) : List Action := feeding i ++ proposals i

/-- The `(entry id, files)` of the `submit` actions, in order. -/
def submits (as : List Action) : List (String × List String) :=
  as.filterMap fun a => match a with
    | .submit e fs => some (e, fs)
    | _ => none

/-- The entry ids of the `submit` actions. -/
def submitted (as : List Action) : List String := (submits as).map (·.1)

/-- The charter act an action stands for, if it is one. -/
def Action.kind : Action → Option Charter.Action
  | .submit _ _ => some .landInProject
  | _ => none

/-! ## What the plan submits -/

/-- The entries sent: those of the selection when nothing stops feeding and the budget allows, else none. -/
def fed (i : Inputs) : List Backlog.Entry :=
  match stops i with
  | _ :: _ => []
  | [] => if Charter.mayFeed i.charter i.now i.spend then Backlog.select i.held (Pace.decide (paceFacts i)).fed (ready i) else []

theorem select_zero (held : List String) (rs : List Backlog.Entry) : Backlog.select held 0 rs = [] := by
  unfold Backlog.select
  generalize Backlog.sortE rs = l
  cases l <;> rfl

theorem submits_feed (i : Inputs) (d : Pace.Decision) :
    submits (feed i d) = (match d with | .feed n => (Backlog.select i.held n (ready i)).map fun e => (e.id, e.files) | _ => []) := by
  cases d with
  | feed n =>
    simp only [feed, submits]
    induction (Backlog.select i.held n (ready i)) with
    | nil => rfl
    | cons e es ih => simp [ih]
  | plan => rfl
  | quiet => rfl

/-- What a goal's action is: a proposal on the goal's metric, and only for a goal with a target. -/
theorem goalAction_some (i : Inputs) (ps : List Health.Progress) (g : Health.Goal) (a : Action)
    (h : goalAction i ps g = some a) : ∃ w, a = .proposeGoalChange g.metric w ∧ g.target ≠ none := by
  cases ht : g.target with
  | none => simp [goalAction, ht] at h
  | some t =>
    simp only [goalAction, ht] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl, by simp⟩
      · split at h
        · cases h; exact ⟨_, rfl, by simp⟩
        · split at h
          · cases h; exact ⟨_, rfl, by simp⟩
          · cases h

theorem proposals_shape (i : Inputs) : ∀ a ∈ proposals i, ∃ g ∈ i.goals, ∃ w, a = .proposeGoalChange g.metric w ∧ g.target ≠ none := by
  intro a ha
  obtain ⟨g, hg, hga⟩ := List.mem_filterMap.1 ha
  obtain ⟨w, hw, ht⟩ := goalAction_some _ _ _ _ hga
  exact ⟨g, hg, w, hw, ht⟩

theorem submits_proposals (i : Inputs) : submits (proposals i) = [] := by
  unfold submits
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  obtain ⟨g, _, w, hw, _⟩ := proposals_shape i a ha
  rw [hw]

/-- What stops feeding says: alerts and questions, nothing else. -/
theorem stops_shape (i : Inputs) : ∀ a ∈ stops i, (∃ k, a = .alert k) ∨ (∃ w, a = .askOwner w) := by
  intro a ha
  unfold stops regressionStop circuitStop at ha
  rcases List.mem_append.1 ha with h | h
  · split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ⟨_, rfl⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr ⟨_, rfl⟩
        · cases h
    · cases h
  · split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ⟨_, rfl⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr ⟨_, rfl⟩
        · cases h
    · cases h

theorem submits_stops (i : Inputs) : submits (stops i) = [] := by
  unfold submits
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  rcases stops_shape i a ha with ⟨k, rfl⟩ | ⟨w, rfl⟩ <;> rfl

theorem submits_plan (i : Inputs) : submits (plan i) = (fed i).map fun e => (e.id, e.files) := by
  unfold plan submits
  rw [List.filterMap_append]
  have h1 := submits_proposals i
  unfold submits at h1
  rw [h1, List.append_nil]
  unfold feeding fed
  have hs := submits_stops i
  unfold submits at hs
  cases hst : stops i with
  | cons a r => rw [hst] at hs; simpa using hs
  | nil =>
    simp only
    split
    · have := submits_feed i (Pace.decide (paceFacts i))
      unfold submits at this
      rw [this]
      cases hd : Pace.decide (paceFacts i) with
      | feed n => simp [Pace.Decision.fed]
      | plan => simp [Pace.Decision.fed, select_zero]
      | quiet => simp [Pace.Decision.fed, select_zero]
    · rfl

theorem submitted_plan (i : Inputs) : submitted (plan i) = (fed i).map (·.id) := by
  unfold submitted
  rw [submits_plan, List.map_map]
  rfl

/-! ## The guarantees -/

/-- **No feeding without a spendable budget.** With no budget, or the window's spend at the amount, no entry is submitted. -/
theorem plan_never_submits_over_budget (i : Inputs) (h : Charter.mayFeed i.charter i.now i.spend = false) :
    submitted (plan i) = [] := by
  rw [submitted_plan]
  unfold fed
  split <;> simp [h]

/-- **A regressed floor stops feeding.** -/
theorem plan_never_submits_when_regressed (i : Inputs) (ms : List String)
    (h : Health.status (Health.verdicts i.floors i.readings) = .regressed ms) : submitted (plan i) = [] := by
  rw [submitted_plan]
  unfold fed stops regressionStop
  rw [h]
  rfl

/-- **An open circuit stops feeding.** -/
theorem plan_never_submits_on_open_circuit (i : Inputs) (k : String) (h : Pace.circuit (recent i) = some k) :
    submitted (plan i) = [] := by
  rw [submitted_plan]
  unfold fed stops circuitStop
  rw [h]
  cases hr : regressionStop i <;> rfl

/-- **Only ready entries are submitted**: each is an entry of the backlog with every dependency landed, not queued, not blocked, not landed. -/
theorem plan_submits_only_ready (i : Inputs) (x : String) (hx : x ∈ submitted (plan i)) :
    ∃ e ∈ ready i, e.id = x ∧ e ∈ i.backlog.entries ∧ (∀ d ∈ e.deps, d ∈ landedIds i) ∧
      x ∉ i.queued ∧ x ∉ blockedIds i ∧ x ∉ landedIds i := by
  rw [submitted_plan] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  have hsel : e ∈ Backlog.select i.held (Pace.decide (paceFacts i)).fed (ready i) := by
    unfold fed at he
    split at he
    · simp at he
    · split at he
      · exact he
      · simp at he
  have hr := Backlog.select_ready _ _ _ e hsel
  obtain ⟨h1, h2, h3, h4, h5⟩ := Backlog.ready_sound hr
  exact ⟨e, hr, rfl, h1, h2, h4, h5, h3⟩

/-- **No two submitted items touch one file**, and none touches a file of an item already in the queue. -/
theorem plan_submits_disjoint (i : Inputs) :
    (∀ p ∈ submits (plan i), ∀ k ∈ p.2, k ∉ i.held) ∧
      (submits (plan i)).Pairwise (fun p q => ∀ k ∈ p.2, k ∉ q.2) := by
  rw [submits_plan]
  have key : ∀ n, (∀ e ∈ Backlog.select i.held n (ready i), ∀ k ∈ e.files, k ∉ i.held) ∧
      (Backlog.select i.held n (ready i)).Pairwise (fun a b => ∀ k ∈ a.files, k ∉ b.files) := by
    intro n
    obtain ⟨a, b⟩ := Backlog.select_disjoint i.held n (ready i)
    exact ⟨a, b.imp fun h => Backlog.disjoint_iff.1 h⟩
  have hf : ∀ (l : List Backlog.Entry), ((∀ e ∈ l, ∀ k ∈ e.files, k ∉ i.held) ∧ l.Pairwise (fun a b => ∀ k ∈ a.files, k ∉ b.files)) →
      (∀ p ∈ l.map (fun e => (e.id, e.files)), ∀ k ∈ p.2, k ∉ i.held) ∧
      (l.map (fun e => (e.id, e.files))).Pairwise (fun p q => ∀ k ∈ p.2, k ∉ q.2) := by
    intro l ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact h1 e he
    · rw [List.pairwise_map]
      exact h2
  unfold fed
  split
  · simp
  · split
    · exact hf _ (key _)
    · simp

/-- **Bounded**: the submissions are at most the pace rule's count, which is never above the free capacity not already queued, nor above the ready backlog. -/
theorem plan_submits_bounded (i : Inputs) :
    (submitted (plan i)).length ≤ (Pace.decide (paceFacts i)).fed ∧
    (submitted (plan i)).length ≤ i.freeSlots - i.queued.length ∧
    (submitted (plan i)).length ≤ (ready i).length := by
  have h1 : (submitted (plan i)).length ≤ (Pace.decide (paceFacts i)).fed := by
    rw [submitted_plan, List.length_map]
    unfold fed
    split
    · simp
    · split
      · exact Backlog.select_bounded _ _ _
      · simp
  have h2 : (Pace.decide (paceFacts i)).fed ≤ i.freeSlots - i.queued.length := by
    cases hd : Pace.decide (paceFacts i) with
    | feed n => exact (Pace.decide_feed_bounded _ _ hd).2.2
    | plan => simp [Pace.Decision.fed]
    | quiet => simp [Pace.Decision.fed]
  have h3 : (Pace.decide (paceFacts i)).fed ≤ (ready i).length := by
    cases hd : Pace.decide (paceFacts i) with
    | feed n =>
      have := (Pace.decide_feed_bounded _ _ hd).2.1
      have h4 := Backlog.select_bounded i.held (ready i).length (ready i)
      exact Nat.le_trans this h4
    | plan => simp [Pace.Decision.fed]
    | quiet => simp [Pace.Decision.fed]
  exact ⟨h1, Nat.le_trans h1 h2, Nat.le_trans h1 h3⟩

/-- A conflict-free ready entry is never passed over for nothing: a selection of any positive size is not empty. -/
theorem select_ne_nil (held : List String) (n : Nat) (rs : List Backlog.Entry) (hn : 0 < n) (e : Backlog.Entry)
    (he : e ∈ rs) (hf : ∀ k ∈ e.files, k ∉ held) : Backlog.select held n rs ≠ [] := by
  intro h0
  by_cases hm : e ∈ Backlog.select held n rs
  · rw [h0] at hm; cases hm
  · rcases Backlog.select_priority held n rs e he hm with h | ⟨k, hk, hh⟩ | ⟨s, hs, _⟩
    · rw [h0] at h; simp at h; omega
    · exact hf k hk hh
    · rw [h0] at hs; cases hs

/-- **Idle with work, it submits.** Capacity free, the queue empty, an entry ready, a spendable budget, no regression and no open circuit: at least one entry is submitted. -/
theorem plan_idle_with_work_submits (i : Inputs) (hq : i.queued = []) (hh : i.held = []) (hfree : 0 < i.freeSlots)
    (e : Backlog.Entry) (he : e ∈ ready i) (hb : Charter.mayFeed i.charter i.now i.spend = true)
    (hr : Health.regressedOf (Health.verdicts i.floors i.readings) = []) (hc : Pace.circuit (recent i) = none) :
    submitted (plan i) ≠ [] := by
  have hstops : stops i = [] := by
    unfold stops regressionStop circuitStop
    have : Health.status (Health.verdicts i.floors i.readings) = .healthy ∨
        ∃ us, Health.status (Health.verdicts i.floors i.readings) = .unmeasured us := by
      unfold Health.status
      rw [hr]
      cases Health.unmeasuredOf (Health.verdicts i.floors i.readings) with
      | nil => exact Or.inl rfl
      | cons u us => exact Or.inr ⟨_, rfl⟩
    rcases this with h | ⟨us, h⟩ <;> rw [h, hc] <;> rfl
  have hne : Backlog.select i.held (ready i).length (ready i) ≠ [] :=
    select_ne_nil _ _ _ (List.length_pos_of_mem he) e he (by rw [hh]; intro k _ hk; cases hk)
  have hpos : 0 < (paceFacts i).backlogReady := by
    show 0 < (Backlog.select i.held (ready i).length (ready i)).length
    exact List.length_pos_iff.2 hne
  have hlt : (paceFacts i).queued < (paceFacts i).freeSlots := by
    show i.queued.length < i.freeSlots
    rw [hq]; exact hfree
  have hd := Pace.decide_idle_with_work (paceFacts i) hlt hpos
  rw [submitted_plan]
  unfold fed
  rw [hstops]
  simp only [hb, ite_true, hd, Pace.Decision.fed]
  have hn : 0 < min ((paceFacts i).freeSlots - (paceFacts i).queued) (paceFacts i).backlogReady :=
    Nat.lt_min.2 ⟨by omega, hpos⟩
  have hsel := select_ne_nil i.held _ (ready i) hn e he (by rw [hh]; intro k _ hk; cases hk)
  intro hmap
  apply hsel
  exact List.map_eq_nil_iff.1 hmap

/-- Nothing but a proposal proposes: the feeding part of a plan has no `proposeGoalChange`. -/
theorem feeding_no_proposal (i : Inputs) : ∀ a ∈ feeding i, ∀ m w, a ≠ .proposeGoalChange m w := by
  intro a ha m w hmw
  subst hmw
  unfold feeding at ha
  split at ha
  · rename_i a' r hst
    have : Action.proposeGoalChange m w ∈ stops i := by rw [hst]; exact ha
    rcases stops_shape i _ this with ⟨k, hk⟩ | ⟨w', hk⟩ <;> cases hk
  · split at ha
    · cases hd : Pace.decide (paceFacts i) with
      | feed n =>
        rw [hd] at ha
        obtain ⟨e, _, he⟩ := List.mem_map.1 ha
        cases he
      | plan => rw [hd] at ha; simp [feed] at ha
      | quiet => rw [hd] at ha; simp [feed] at ha
    · simp at ha

/-- **A plan proposes, never edits.** A goal change in a plan is only the action `proposeGoalChange`, of a goal of the charter's list that has a target; no action of a plan stands for a charter edit; and a charter edit always needs the owner. -/
theorem plan_proposes_not_edits (i : Inputs) :
    (∀ a ∈ plan i, ∀ m w, a = .proposeGoalChange m w → ∃ g ∈ i.goals, g.metric = m ∧ g.target ≠ none) ∧
    (∀ a ∈ plan i, a.kind ≠ some .editCharter) ∧
    (∀ c : Charter.Charter, Charter.needsOwner c .editCharter = true) := by
  refine ⟨?_, ?_, fun c => Charter.needsOwner_always_ask c _ rfl⟩
  · intro a ha m w hmw
    rcases List.mem_append.1 ha with h | h
    · exact absurd hmw (feeding_no_proposal i a h m w)
    · obtain ⟨g, hg, w', hw, ht⟩ := proposals_shape i a h
      rw [hw] at hmw
      cases hmw
      exact ⟨g, hg, rfl, ht⟩
  · intro a _
    cases a <;> simp [Action.kind]

/-- **The plan is never empty**: there is always something to do, even if it is `quiet`. -/
theorem plan_total (i : Inputs) : ∃ a as, plan i = a :: as := by
  have hf : feeding i ≠ [] := by
    unfold feeding
    split
    · simp
    · split
      · cases hd : Pace.decide (paceFacts i) with
        | feed n =>
          obtain ⟨hn, hb, _⟩ := Pace.decide_feed_bounded _ _ hd
          have hpos : 0 < (Backlog.select i.held (ready i).length (ready i)).length := Nat.lt_of_lt_of_le hn hb
          obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
          have hr := Backlog.select_ready _ _ _ e he
          have hfr := (Backlog.select_disjoint i.held (ready i).length (ready i)).1 e he
          have := select_ne_nil i.held n (ready i) hn e hr hfr
          simp only [feed]
          intro h0
          exact this (List.map_eq_nil_iff.1 h0)
        | plan => simp [feed]
        | quiet => simp [feed]
      · simp
  unfold plan
  cases hh : feeding i with
  | nil => exact absurd hh hf
  | cons a as => exact ⟨a, as ++ proposals i, rfl⟩

/-- **The plan depends on the entries, not on the order they were written in** (their ids being distinct, as a decoded backlog's are): a permutation of the backlog gives the same submitted ids. -/
theorem plan_deterministic (i : Inputs) (es : List Backlog.Entry) (hp : es.Perm i.backlog.entries)
    (hnd : (i.backlog.entries.map (·.id)).Nodup) :
    submitted (plan { i with backlog := ⟨es⟩ }) = submitted (plan i) := by
  rw [submitted_plan, submitted_plan]
  have hr : (ready { i with backlog := ⟨es⟩ }).Perm (ready i) := hp.filter _
  have hnd' : ((ready i).map (·.id)).Nodup := (hnd.sublist ((List.filter_sublist).map _))
  have hsel : ∀ n, Backlog.select i.held n (ready { i with backlog := ⟨es⟩ }) = Backlog.select i.held n (ready i) :=
    fun n => Backlog.select_deterministic i.held n hr (hr.map _ |>.nodup_iff.2 hnd')
  have hpf : paceFacts { i with backlog := ⟨es⟩ } = paceFacts i := by
    unfold paceFacts
    rw [hsel, hr.length_eq]
  have hst : stops { i with backlog := ⟨es⟩ } = stops i := rfl
  unfold fed
  rw [hst]
  cases stops i with
  | cons a r => rfl
  | nil =>
    dsimp only
    rw [hpf, hsel]

/-- The selection, from the sort of its input: the shared sort is well-founded, so a witness gives the sorted list and `pick` is run by the kernel. -/
theorem select_of_sorted (held : List String) (n : Nat) (rs l : List Backlog.Entry) (h : Backlog.sortE rs = l) :
    Backlog.select held n rs = Backlog.pick held n l := by
  unfold Backlog.select; rw [h]

/-- The ready list of the witnesses' base inputs is `c, b, a`; its sort is `a, b, c`. -/
theorem select_ready_cba (i : Inputs) (hr : ready i = [Backlog.en "c" ["x"] [] 3, Backlog.en "b" ["y"] [] 2, Backlog.en "a" ["x"] [] 1])
    (held : List String) (n : Nat) :
    Backlog.select held n (ready i) = Backlog.pick held n [Backlog.en "a" ["x"] [] 1, Backlog.en "b" ["y"] [] 2, Backlog.en "c" ["x"] [] 3] :=
  select_of_sorted _ _ _ _ (by rw [hr]; simp [Backlog.sortE, SortCore.sortBy, List.mergeSort, Backlog.before, Backlog.en])

/-- The ready list of one entry sorts to itself. -/
theorem select_ready_c (i : Inputs) (hr : ready i = [Backlog.en "c" ["x"] [] 3]) (held : List String) (n : Nat) :
    Backlog.select held n (ready i) = Backlog.pick held n [Backlog.en "c" ["x"] [] 3] :=
  select_of_sorted _ _ _ _ (by rw [hr]; simp [Backlog.sortE, SortCore.sortBy])

/-- Nothing ready, nothing selected. -/
theorem select_ready_nil (i : Inputs) (hr : ready i = []) (held : List String) (n : Nat) :
    Backlog.select held n (ready i) = [] :=
  by rw [hr]; simp [Backlog.select, Backlog.sortE, SortCore.sortBy, Backlog.pick]

/-! ## Witnesses -/

/-- Runs a witness about `plan`: the selection is rewritten through the sort of the (small, known) ready list, then the kernel decides the rest. -/
macro "plan_witness" : tactic =>
  `(tactic| (simp (disch := decide +kernel) only [plan, feeding, feed, fed, paceFacts, select_ready_cba, select_ready_c, select_ready_nil]
    <;> decide +kernel))

/-- A backlog of three: `a` and `c` share the key `x`, `b` has `y`. -/
def bl : Backlog.Backlog := ⟨[Backlog.en "c" ["x"] [] 3, Backlog.en "b" ["y"] [] 2, Backlog.en "a" ["x"] [] 1]⟩

/-- A charter with a budget of 100 pico-dollars per 10 seconds. -/
def chB : Charter.Charter := Charter.budgeted

/-- A finished item, for the witnesses. -/
def row (m : Nat) (id outcome kind : String) : BlockDigest.Row := ⟨m, id, "h", outcome, kind, "", 1, 1, 0, m * 1000000⟩

/-- The base inputs: three entries, nothing queued, a budget, a healthy empty scorecard, two free slots. -/
def base : Inputs :=
  ⟨bl, [], [], [], [], [], chB, [], [], [], [], [], 2, 100, 2⟩

/-- Feeding: `a` first (priority), then `b`; `c` clashes with `a` on `x`. -/
theorem witness_feed : plan base = [.submit "a" ["x"], .submit "b" ["y"]] := by plan_witness

theorem witness_over_budget :
    Charter.mayFeed base.charter base.now base.spend = true ∧
    (plan { base with charter := Charter.mk "p" 1 } = [.askOwner .budgetMissing]) ∧
    (plan { base with spend := [⟨95, "p", 100⟩] } = [.askOwner .budgetMissing]) ∧
    Charter.mayFeed (Charter.mk "p" 1) 100 [] = false ∧ Charter.mayFeed chB 100 [⟨95, "p", 100⟩] = false := by
  decide +kernel

theorem witness_over_budget_theorem : submitted (plan { base with charter := Charter.mk "p" 1 }) = [] :=
  plan_never_submits_over_budget _ (by decide +kernel)

/-- A floor of 80 with a reading of 70. -/
def regressedI : Inputs := { base with floors := [⟨"cover", .higher, 80⟩], readings := [⟨"cover", 70⟩] }

theorem witness_regressed :
    plan regressedI = [.alert "regressed", .askOwner (.regressed ["cover"])] ∧
    plan { regressedI with readings := [⟨"cover", 80⟩] } = [.submit "a" ["x"], .submit "b" ["y"]] := by
  plan_witness

theorem witness_regressed_theorem : submitted (plan regressedI) = [] :=
  plan_never_submits_when_regressed _ ["cover"] (by decide +kernel)

/-- Two blocks of one typed kind in a row. -/
def circuitI : Inputs := { base with rows := [row 1 "z" "blocked" "gate", row 2 "y" "blocked" "gate"] }

theorem witness_circuit :
    plan circuitI = [.alert "gate", .askOwner (.circuitOpen "gate")] ∧
    plan { base with rows := [row 1 "z" "blocked" "gate", row 2 "y" "blocked" "fuse"] } =
      [.submit "a" ["x"], .submit "b" ["y"]] := by
  plan_witness

theorem witness_circuit_theorem : submitted (plan circuitI) = [] :=
  plan_never_submits_on_open_circuit _ "gate" (by decide +kernel)

/-- Only ready entries: `a` landed (earlier), `b` queued, `c` blocked: nothing but nothing else is ready. -/
theorem witness_only_ready :
    (ready { base with landedEarlier := ["a"], queued := ["b"], blockedEarlier := ["c"] }).map (·.id) = [] ∧
    (ready base).map (·.id) = ["c", "b", "a"] ∧
    submitted (plan { base with landedEarlier := ["a"], queued := ["b"], held := ["y"], blockedEarlier := [] }) = ["c"] := by
  plan_witness

theorem witness_only_ready_theorem : ∃ e ∈ ready base, e.id = "a" ∧ e ∈ base.backlog.entries ∧
    (∀ d ∈ e.deps, d ∈ landedIds base) ∧ "a" ∉ base.queued ∧ "a" ∉ blockedIds base ∧ "a" ∉ landedIds base :=
  plan_submits_only_ready base "a" (by rw [witness_feed]; decide +kernel)

/-- Disjoint: two items were submitted and share no key; with `x` held, `a` and `c` wait. -/
theorem witness_disjoint :
    submits (plan base) = [("a", ["x"]), ("b", ["y"])] ∧
    submitted (plan { base with held := ["x"], queued := ["q"], freeSlots := 3 }) = ["b"] := by
  plan_witness

theorem witness_disjoint_theorem : (∀ p ∈ submits (plan base), ∀ k ∈ p.2, k ∉ base.held) ∧
    (submits (plan base)).Pairwise (fun p q => ∀ k ∈ p.2, k ∉ q.2) :=
  plan_submits_disjoint base

/-- Bounded: three ready, two free slots: two sent; one already queued: one sent. -/
theorem witness_bounded :
    (submitted (plan base)).length = 2 ∧ (Pace.decide (paceFacts base)).fed = 2 ∧
    (submitted (plan { base with queued := ["q"] })).length = 1 ∧
    (submitted (plan { base with freeSlots := 9 })).length = 2 := by
  plan_witness

theorem witness_bounded_theorem : (submitted (plan base)).length ≤ (Pace.decide (paceFacts base)).fed ∧
    (submitted (plan base)).length ≤ base.freeSlots - base.queued.length ∧
    (submitted (plan base)).length ≤ (ready base).length :=
  plan_submits_bounded base

/-- Idle with work: the hypotheses hold of `base` and the plan submits. -/
theorem witness_idle_with_work : submitted (plan base) ≠ [] :=
  plan_idle_with_work_submits base rfl rfl (by decide) (Backlog.en "a" ["x"] [] 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A goal on `cover` to 80, floor 80, reading 90: the target is reached. -/
def goalI : Inputs :=
  { base with goals := [⟨"g", "cover", 1, some 80⟩], floors := [⟨"cover", .higher, 80⟩], readings := [⟨"cover", 90⟩] }

/-- A goal change is a proposal, after the feeding; the same goal with a reading short of its target proposes nothing. -/
theorem witness_proposes :
    plan goalI = [.submit "a" ["x"], .submit "b" ["y"], .proposeGoalChange "cover" .targetReached] ∧
    plan { goalI with readings := [⟨"cover", 85⟩], goals := [⟨"g", "cover", 1, some 99⟩] } =
      [.submit "a" ["x"], .submit "b" ["y"]] ∧
    plan { goalI with readings := [] } =
      [.submit "a" ["x"], .submit "b" ["y"], .proposeGoalChange "cover" .metricUnmeasured] := by
  plan_witness

theorem witness_proposes_theorem :
    (∀ a ∈ plan goalI, ∀ m w, a = .proposeGoalChange m w → ∃ g ∈ goalI.goals, g.metric = m ∧ g.target ≠ none) ∧
    (∀ a ∈ plan goalI, a.kind ≠ some .editCharter) ∧
    (∀ c : Charter.Charter, Charter.needsOwner c .editCharter = true) :=
  plan_proposes_not_edits goalI

/-- The history of a floor that stopped moving. -/
def stallH : List Health.Entry := [⟨"cover", 1, 80, 80⟩, ⟨"cover", 2, 80, 80⟩]

/-- A stalled floor is proposed too. -/
theorem witness_stalled :
    plan { goalI with goals := [⟨"g", "cover", 1, some 99⟩], readings := [⟨"cover", 85⟩], history := stallH } =
      [.submit "a" ["x"], .submit "b" ["y"], .proposeGoalChange "cover" .metricStalled] := by
  plan_witness

/-- Deterministic: the reversed backlog gives the same ids; the hypotheses hold. -/
theorem witness_deterministic :
    submitted (plan { base with backlog := ⟨base.backlog.entries.reverse⟩ }) = submitted (plan base) :=
  plan_deterministic base _ (List.reverse_perm _ |>.symm.symm) (by decide +kernel)

/-- Total: every plan has a first action; quiet when nothing moves; plan when nothing is ready. -/
theorem witness_total :
    (∃ a as, plan base = a :: as) ∧ plan { base with freeSlots := 0 } = [.quiet] ∧
    plan { base with backlog := ⟨[]⟩ } = [.plan] :=
  ⟨plan_total base, by decide +kernel⟩

/-- Empty `items` with a `RecommendedStatus` always classifies as `.emptyWithStatus`, maps to `.parkAndAsk`,
    and never allows emitting a new plan wave (`allowsNewPlanWave = false`). -/
theorem empty_with_recommended_status_never_emits_plan_wave {α : Type}
    (st : RecommendedStatus) (reason : String) :
    let out : PlannerOutcome α := classifyPlannerOutcome [] (some st) reason
    let disp := decidePlannerOutcome out
    out = .emptyWithStatus st reason ∧
    disp = .parkAndAsk st reason ∧
    disp.allowsNewPlanWave = false := by
  simp [classifyPlannerOutcome, decidePlannerOutcome, PlannerDisposition.allowsNewPlanWave]

/-- Non-vacuity witness for `empty_with_recommended_status_never_emits_plan_wave`:
    both `"completed"` and `"waiting_external"` with empty items decode cleanly, classify as `.emptyWithStatus`,
    and forbid emitting a new plan wave. -/
theorem witness_empty_with_recommended_status_never_emits_plan_wave :
    RecommendedStatus.ofString? "completed" = some .completed ∧
    RecommendedStatus.ofString? "waiting_external" = some .waitingExternal ∧
    RecommendedStatus.ofString? "unknown" = none ∧
    (decidePlannerOutcome (classifyPlannerOutcome ([] : List Nat) (some .completed) "all done")).allowsNewPlanWave = false ∧
    (decidePlannerOutcome (classifyPlannerOutcome ([] : List Nat) (some .waitingExternal) "blocked on API")).allowsNewPlanWave = false ∧
    (decidePlannerOutcome (classifyPlannerOutcome [1] (some .completed) "")).allowsNewPlanWave = true := by
  decide +kernel

/-- Exact characterization of `legacyMayComplete` for arbitrary inputs:
    true iff `checklistAllows = true` and no item status is `"draft"`, `"ready"`, `"queued"`, or `"claimed"`. -/
theorem legacyMayComplete_iff (checklistAllows : Bool) (statuses : List String) :
    legacyMayComplete checklistAllows statuses = true ↔
      checklistAllows = true ∧
        ∀ s ∈ statuses, s ≠ "draft" ∧ s ≠ "ready" ∧ s ≠ "queued" ∧ s ≠ "claimed" := by
  simp [legacyMayComplete, Bool.and_eq_true, List.any_eq_false, forall_and, and_assoc]

/-- Concrete non-vacuity witnesses for `legacyMayComplete`:
    - a `"draft"` item blocks completion even when `checklistAllows = true`;
    - an unmet checklist (`checklistAllows = false`) blocks completion even when all items are landed;
    - a successful legacy empty plan (`checklistAllows = true`, no active/draft statuses) may complete. -/
theorem witness_legacyMayComplete :
    legacyMayComplete true ["landed", "draft"] = false ∧
    legacyMayComplete false ["landed", "waived"] = false ∧
    legacyMayComplete true ["landed", "waived"] = true ∧
    legacyMayComplete true [] = true := by
  decide +kernel

/-! ## Additional Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `goalAction_some`: a reached goal on `goalI` yields `some (.proposeGoalChange "cover" .targetReached)`. -/
example :
    goalAction goalI (Health.progressOf goalI.stallWindow goalI.goals goalI.readings goalI.floors goalI.history)
      ⟨"g", "cover", 1, some 80⟩ = some (.proposeGoalChange "cover" .targetReached) := by
  decide +kernel

/-- Non-vacuity witness for `select_ne_nil`: selecting 1 item from `ready base` with empty `held` is non-empty. -/
example :
    Backlog.select [] 1 (ready base) ≠ [] := by
  rw [select_ready_cba base (by decide +kernel)]
  decide +kernel

/-- Non-vacuity witness for `select_of_sorted`: sorting `ready base` gives `[a, b, c]` and `select` matches `pick`. -/
example :
    Backlog.select [] 2 (ready base) =
      Backlog.pick [] 2 [Backlog.en "a" ["x"] [] 1, Backlog.en "b" ["y"] [] 2, Backlog.en "c" ["x"] [] 3] :=
  select_ready_cba base (by decide +kernel) [] 2

/-- Non-vacuity witness for `select_ready_c`: a single-entry ready list sorts to itself. -/
example :
    let i := { base with backlog := ⟨[Backlog.en "c" ["x"] [] 3]⟩ }
    ready i = [Backlog.en "c" ["x"] [] 3] ∧
    Backlog.select [] 1 (ready i) = [Backlog.en "c" ["x"] [] 3] := by
  refine ⟨by decide +kernel, ?_⟩
  rw [select_ready_c { base with backlog := ⟨[Backlog.en "c" ["x"] [] 3]⟩ } (by decide +kernel)]
  decide +kernel

/-- Non-vacuity witness for `select_ready_nil`: an empty ready list selects nothing. -/
example :
    let i := { base with backlog := ⟨[]⟩ }
    ready i = [] ∧ Backlog.select [] 1 (ready i) = [] := by
  refine ⟨by decide +kernel, ?_⟩
  exact select_ready_nil { base with backlog := ⟨[]⟩ } (by decide +kernel) [] 1

/-- Story 2.2.2: an independent mark may complete an active initiative
    without a planner's empty submission, but only when every obligation
    has current evidence or a waiver, and no work or owner decision remains.
    The store checks these facts under the initiative lock. -/
def acceptedCompletion (active waiting verifiedHere : Bool)
    (closedEntries terminalItems : List Bool) : Bool :=
  active && !waiting && verifiedHere && !closedEntries.isEmpty &&
    closedEntries.all id && terminalItems.all id

theorem acceptedCompletion_exact (a w v : Bool) (ds items : List Bool) :
    acceptedCompletion a w v ds items = true ↔
    a = true ∧ w = false ∧ v = true ∧ ds ≠ [] ∧ (∀ d ∈ ds, d = true) ∧ (∀ i ∈ items, i = true) := by
  simp [acceptedCompletion, List.all_eq_true, and_assoc]

example : acceptedCompletion true false true [true] [true] = true ∧
    acceptedCompletion true false true [true, false] [] = false ∧
    acceptedCompletion true false true [true] [false] = false ∧
    acceptedCompletion true false false [true] [] = false := by decide

end LungSpec.StewardPlan
