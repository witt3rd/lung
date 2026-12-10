module

/-! # LungSpec.ScheduleScore: finish-first + breadth-first round-robin scheduling across initiatives

Pure, deterministic priority-key assignment for `Backlog.select` so the steward schedules across
goals and initiatives with two proved properties:

1. **Finish-first (`closingBoost`):** an active initiative with `≤ closingThreshold` (`2`) remaining
   open items gets tier `0` (before normal tier `1`), draining near-complete initiatives and closing
   goals instead of leaving half-finished work everywhere.
2. **Breadth-first round-robin (`rankInIni`):** within the same closing tier, the 1st item of every
   initiative (`rank = 0`) is ordered ahead of the 2nd item of any initiative (`rank = 1`), and so
   on. Spreading concurrent workers across distinct initiatives naturally avoids rebase/merge
   conflicts and maximizes `land-direct` area-validation reuse.

Within the same `(closingTier, rankInIni)`, initiatives break ties by `(goalPriority,
initiativePriority)`, and items within an initiative break ties by `(itemPriority, id)`.

Every key is encoded as a single `Nat` via a strictly monotone mixed-radix packing so `Backlog.select`
(which sorts by `(entry.priority, entry.id)`) inherits all its existing soundness, disjointness,
determinism, and boundedness theorems unchanged.
-/

@[expose] public section

namespace LungSpec.ScheduleScore

/-- Remaining open-item count at or below which an initiative gets the finish-first closing tier. -/
def closingThreshold : Nat := 2

/-- Minimal typed item view required to compute a scheduling key. -/
structure SchedItem where
  id : String
  initiativeId : String
  goalPriority : Nat
  initiativePriority : Nat
  itemPriority : Nat
  deriving DecidableEq, Repr

/-- Count how many items in `xs` belong to `iniId`. -/
def countForIni (xs : List SchedItem) (iniId : String) : Nat :=
  (xs.filter fun x => x.initiativeId == iniId).length

/-- Closing tier: `0` when the initiative has `1 .. closingThreshold` remaining open items, else `1`. -/
def closingTier (openInIni : Nat) : Nat :=
  if 0 < openInIni && openInIni ≤ closingThreshold then 0 else 1

/-- Strict total order on items within the same initiative: `(itemPriority, id)`. -/
def itemLt (a b : SchedItem) : Bool :=
  a.itemPriority < b.itemPriority || (a.itemPriority == b.itemPriority && a.id.toList < b.id.toList)

/-- Rank (`0, 1, 2, ...`) of `item` among the candidate items of its own initiative:
    the number of other candidate items in the same initiative strictly before `item` by `(itemPriority, id)`. -/
def rankInInitiative (candidates : List SchedItem) (item : SchedItem) : Nat :=
  (candidates.filter fun other => other.initiativeId == item.initiativeId && itemLt other item).length

/-- Mixed-radix packing of `(closingTier, rankInIni, goalPriority, initiativePriority, itemPriority)`
    into a single `Nat` key for `Backlog.Entry.priority`.

    Clamping each secondary field to `[0, 999]` keeps the encoding bounded and strictly
    lexicographic for all realistic priorities (`0..999`):
    - `closingTier ∈ {0, 1}`
    - `rankInIni` (breadth round-robin wave `0, 1, 2, ...`)
    - `min goalPriority 999`
    - `min initiativePriority 999`
    - `min itemPriority 999` -/
def packKey (cTier rank gPrio iPrio itPrio : Nat) : Nat :=
  cTier * 1000000000000 + rank * 1000000000 + min gPrio 999 * 1000000 + min iPrio 999 * 1000 + min itPrio 999

/-- Compute the effective scheduling priority for `item` given:
    - `openInIni`: count of remaining open (`ready`/`queued`/`claimed`/`draft`) items in `item.initiativeId`
    - `candidates`: the set of ready candidate items being scheduled this wake. -/
def effectivePriority (openInIni : Nat) (candidates : List SchedItem) (item : SchedItem) : Nat :=
  packKey (closingTier openInIni) (rankInInitiative candidates item)
    item.goalPriority item.initiativePriority item.itemPriority

/-! ## Proved properties -/

/-- Finish-first theorem: a closing initiative (`closingTier = 0`) with `rank < 1000`
    always receives a strictly smaller key than a non-closing initiative (`closingTier = 1`),
    regardless of goal/initiative/item priority. -/
theorem closing_beats_nonclosing (r1 r2 g1 g2 i1 i2 it1 it2 : Nat) (hr : r1 < 1000) :
    packKey 0 r1 g1 i1 it1 < packKey 1 r2 g2 i2 it2 := by
  unfold packKey
  omega

/-- Breadth-first round-robin theorem: within the same closing tier, the 1st item of any initiative
    (`rank = 0`) always receives a strictly smaller key than the 2nd item of any initiative
    (`rank = 1`), regardless of goal/initiative/item priority. -/
theorem breadth_first_beats_second_in_same_tier (cTier g1 g2 i1 i2 it1 it2 : Nat) :
    packKey cTier 0 g1 i1 it1 < packKey cTier 1 g2 i2 it2 := by
  unfold packKey
  omega

/-- General round-robin monotonicity: within the same closing tier, smaller `rank` always wins. -/
theorem breadth_monotone (cTier r1 r2 g1 g2 i1 i2 it1 it2 : Nat) (hr : r1 < r2) :
    packKey cTier r1 g1 i1 it1 < packKey cTier r2 g2 i2 it2 := by
  unfold packKey
  omega

/-- Goal priority tie-break: within the same closing tier and round-robin wave, a higher-priority
    (smaller `goalPriority < 1000`) goal always wins. -/
theorem goal_priority_tiebreak (cTier r g1 g2 i1 i2 it1 it2 : Nat) (hg : g1 < g2) (hb : g2 ≤ 999) :
    packKey cTier r g1 i1 it1 < packKey cTier r g2 i2 it2 := by
  unfold packKey
  omega

/-- Non-vacuity witness: closing initiative (2 items left, goal prio 3) beats non-closing (goal prio 0),
    and breadth-first wave 0 of goal prio 2 beats wave 1 of goal prio 0. -/
theorem witness_closing_and_breadth :
    let a : SchedItem := ⟨"a1", "ini-A", 0, 0, 0⟩
    let a2 : SchedItem := ⟨"a2", "ini-A", 0, 0, 1⟩
    let b : SchedItem := ⟨"b1", "ini-B", 2, 5, 0⟩
    let c : SchedItem := ⟨"c1", "ini-C", 3, 9, 0⟩
    let cands := [a, a2, b, c]
    -- c has 1 open item (closing), a has 10 open items, b has 10 open items:
    effectivePriority 1 cands c < effectivePriority 10 cands a ∧
    effectivePriority 10 cands b < effectivePriority 10 cands a2 := by
  decide

end LungSpec.ScheduleScore

end
