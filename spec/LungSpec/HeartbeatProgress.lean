import LungSpec.Heartbeat
import LungSpec.AgentProgress
/-! # HeartbeatProgress: liveness by `deadAfter`, stall alarm by `AgentProgress`

Caps audit, slice 10 (C12: `Heartbeat.stallAfter` 600 s and `LUNG_STALL_MS`): replaces the fixed
600 s `stallAfter` bound with `AgentProgress`'s typed progress verdict (`ProcProgress.Verdict`),
while keeping `deadAfter` (30 s, 3 beat periods) as the liveness protocol bound (decision 0010, K15).

* **Liveness bound (`Bounds`)**: keeps `deadAfter : Nat := 30000` only; `stallAfter` is removed.
* **View (`View`)**: `beat`, `lockHeld`, `now`, `owner`, and `verdict : ProcProgress.Verdict := .wait`
  (from `AgentProgress.choose` / `AgentProgress.table`).
* **State (`state`)**:
  - **alive**: fresh beat (`deadAfter`), lock held, and (no open work OR `verdict = .wait`);
  - **stalled**: fresh beat, lock held, open work, and `verdict = .stuck` (an alarm);
  - **dead**: lock not held, or beat not fresh;
  - **unknown**: no beat at all.
* **Fail-closed on unavailable judge**: `AgentProgress.choose` maps `.failed`, `.unsettled`, and `.yes`
  to `.wait`, so an unreachable or unsettled judge never triggers a false `.stalled` alarm
  (`unavailable_not_stalled`, `wait_not_stalled`).

Pure: no I/O, no clock, no float, no word list. Unwired (`impl/` does not import it yet); wiring
`lung-agent ls` and deleting `Heartbeat.stallAfter` / `LUNG_STALL_MS` follow in the wiring step. -/
namespace LungSpec.HeartbeatProgress

/-- The observer's liveness bound in milliseconds: a beat is stale after `deadAfter` (3 periods of 10 s).
`stallAfter` (600 s) is replaced by `AgentProgress`'s typed progress verdict. -/
structure Bounds where
  deadAfter : Nat := 30000
  deriving DecidableEq, Repr

/-- Everything an observer reads of one member, plus the `AgentProgress` verdict (defaults to `.wait`). -/
structure View where
  beat     : Option Heartbeat.Beat
  lockHeld : Bool
  now      : Nat
  owner    : Bool := false
  verdict  : ProcProgress.Verdict := .wait
  deriving DecidableEq, Repr

/-- Fresh: within `deadAfter` of the observer's clock, on either side (skew cannot fake life). -/
def fresh (b : Bounds) (now : Nat) (x : Heartbeat.Beat) : Bool :=
  decide (now < x.time + b.deadAfter) && decide (x.time < now + b.deadAfter)

/-- Derive the `AgentProgress` verdict from `Judge` thresholds and judgments. -/
def verdictOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : ProcProgress.Verdict :=
  AgentProgress.choose t js

/-- Total state function: `deadAfter` governs liveness; `AgentProgress` verdict governs `.stalled`. -/
def state (b : Bounds) (v : View) : Heartbeat.State :=
  match v.beat with
  | none => .unknown
  | some x =>
    if v.lockHeld && fresh b v.now x then
      (if x.openWork && decide (v.verdict = .stuck) then .stalled else .alive)
    else .dead

/-- Idle: alive, with a fresh beat, and no open work. -/
def idle (b : Bounds) (v : View) : Bool :=
  match v.beat with
  | none => false
  | some x => decide (state b v = .alive) && !x.openWork

/-- Retired: the owner said so, or the member ended cleanly and let go of the lock. -/
def retired (v : View) : Bool :=
  v.owner || (match v.beat with | some x => x.ended && !v.lockHeld | none => false)

def alarm (b : Bounds) (v : View) : Bool :=
  !retired v && decide (state b v ≠ .alive)

/-! ### The theorems -/

/-- No beat: unknown, never idle. -/
theorem no_beat_unknown (b : Bounds) (v : View) (h : v.beat = none) :
    state b v = .unknown ∧ idle b v = false := by
  simp [state, idle, h]

/-- **Idle needs a fresh beat** (and the lock held, and no open work). -/
theorem idle_needs_fresh_beat (b : Bounds) (v : View) (h : idle b v = true) :
    ∃ x, v.beat = some x ∧ fresh b v.now x = true ∧ v.lockHeld = true ∧ x.openWork = false := by
  unfold idle at h
  cases hb : v.beat with
  | none => simp [hb] at h
  | some x =>
    simp only [hb] at h
    have hs : state b v = .alive := by simpa using (Bool.and_eq_true_iff.mp h).1
    have ho : x.openWork = false := by simpa using (Bool.and_eq_true_iff.mp h).2
    refine ⟨x, rfl, ?_, ?_, ho⟩
    all_goals
      revert hs
      simp only [state, hb]
      split <;> simp_all
    all_goals simp_all

/-- **Never idle when dead** (unknown counts as dead). -/
theorem never_idle_when_dead (b : Bounds) (v : View) (h : Heartbeat.Down (state b v)) :
    idle b v = false := by
  unfold idle
  cases v.beat with
  | none => rfl
  | some x => rcases h with h | h <;> simp [h]

theorem stalled_never_idle (b : Bounds) (v : View) (h : state b v = .stalled) :
    idle b v = false := by
  unfold idle
  cases v.beat with
  | none => rfl
  | some x => simp [h]

/-- A member whose lock is not held is never alive, whatever its last beat said. -/
theorem no_lock_not_alive (b : Bounds) (v : View) (h : v.lockHeld = false) :
    state b v ≠ .alive := by
  unfold state
  cases v.beat with
  | none => simp
  | some x => simp [h]

/-- A stale beat is never alive, whatever the lock says. -/
theorem stale_not_alive (b : Bounds) (v : View) (x : Heartbeat.Beat)
    (hb : v.beat = some x) (h : fresh b v.now x = false) : state b v ≠ .alive := by
  simp [state, hb, h]

/-- A member with no beat alarms unless the owner retired it: not seen is never ok. -/
theorem unknown_alarms (b : Bounds) (v : View) (h : v.beat = none) (ho : v.owner = false) :
    alarm b v = true := by
  simp [alarm, retired, state, h, ho]

/-- Only an alive member is quiet, unless it is retired. -/
theorem quiet_means_alive_or_retired (b : Bounds) (v : View) (h : alarm b v = false) :
    state b v = .alive ∨ retired v = true := by
  unfold alarm at h
  by_cases hr : retired v = true
  · exact Or.inr hr
  · left; simpa [hr] using h

/-- **`ls` exits 0 only if every member is alive or retired**. -/
theorem ls_exit_zero_all_alive_or_retired (b : Bounds) (vs : List View)
    (h : Heartbeat.lsExit (vs.map (alarm b)) = 0) :
    ∀ v ∈ vs, state b v = .alive ∨ retired v = true := by
  intro v hv
  rw [Heartbeat.lsExit_zero_iff] at h
  exact quiet_means_alive_or_retired b v (h _ (List.mem_map_of_mem hv))

/-- A beat is written fresh when `0 < b.deadAfter`. -/
theorem mkBeat_fresh (b : Bounds) (seq now count lastCount lastProg : Nat) (ended : Bool) (head : String)
    (h : 0 < b.deadAfter) :
    fresh b now (Heartbeat.mkBeat seq now count lastCount lastProg ended head) = true := by
  simp [fresh, Heartbeat.mkBeat, h]

/-! ### `AgentProgress` verdict replaces `stallAfter` -/

/-- **Exact characterization of `.stalled`**: fresh beat, lock held, open work, and `AgentProgress` verdict is `.stuck`. -/
theorem stalled_iff (b : Bounds) (v : View) :
    state b v = .stalled ↔
      ∃ x, v.beat = some x ∧ v.lockHeld = true ∧ fresh b v.now x = true ∧
        x.openWork = true ∧ v.verdict = .stuck := by
  unfold state
  cases hb : v.beat with
  | none => simp
  | some x =>
    by_cases hl : v.lockHeld = true
    · by_cases hf : fresh b v.now x = true
      · by_cases ho : x.openWork = true
        · cases hv : v.verdict <;> simp [hl, hf, ho]
        · simp [hl, hf, ho]
      · simp [hl, hf]
    · simp [hl]

/-- **`.wait` never stalls**: when `AgentProgress` says `.wait`, the member is never `.stalled`. -/
theorem wait_not_stalled (b : Bounds) (v : View) (h : v.verdict = .wait) :
    state b v ≠ .stalled := by
  intro hs
  obtain ⟨_, _, _, _, _, hstuck⟩ := (stalled_iff b v).mp hs
  rw [h] at hstuck
  cases hstuck

/-- **Unavailable or failed judge never stalls**: if `AgentProgress` fails to judge, `verdictOf` is `.wait` and `state` is never `.stalled`. -/
theorem unavailable_not_stalled (b : Bounds) (beat : Option Heartbeat.Beat) (lockHeld : Bool)
    (now : Nat) (owner : Bool) (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (hf : OrchJudge.judgmentOf js AgentProgress.key = .failed) :
    state b { beat, lockHeld, now, owner, verdict := verdictOf t js } ≠ .stalled := by
  apply wait_not_stalled
  exact AgentProgress.choose_failed t js hf

/-- **No open work never stalls**, even if `verdict = .stuck`. -/
theorem no_openWork_not_stalled (b : Bounds) (v : View) (x : Heartbeat.Beat)
    (hb : v.beat = some x) (ho : x.openWork = false) : state b v ≠ .stalled := by
  intro hs
  obtain ⟨y, hy, _, _, hyo, _⟩ := (stalled_iff b v).mp hs
  rw [hb] at hy
  cases hy
  rw [ho] at hyo
  cases hyo

/-- **Stuck with open work stalls and alarms** (when not owner-retired, lock held, fresh beat). -/
theorem stuck_open_stalls (b : Bounds) (v : View) (x : Heartbeat.Beat)
    (hb : v.beat = some x) (hl : v.lockHeld = true) (hf : fresh b v.now x = true)
    (ho : x.openWork = true) (hv : v.verdict = .stuck) (hown : v.owner = false) :
    state b v = .stalled ∧ alarm b v = true := by
  have hs : state b v = .stalled := (stalled_iff b v).mpr ⟨x, hb, hl, hf, ho, hv⟩
  refine ⟨hs, ?_⟩
  simp [alarm, retired, hown, hb, hl, hs]

/-! ### Report formatting -/

/-- One line of `ls`: id, lock, state, beat age and progress age (seconds), journal; `ALARM` when it alarms, `retired` when exempt. -/
def row (b : Bounds) (id journal : String) (v : View) : String :=
  let age := match v.beat with | some x => s!"{(v.now - x.time) / 1000}s" | none => "no-beat"
  let prog := match v.beat with | some x => s!"{(v.now - x.progressAt) / 1000}s" | none => "-"
  let tag := if retired v then "retired" else if alarm b v then "ALARM" else if idle b v then "idle" else "ok"
  s!"{id}\t{if v.lockHeld then "running" else "stopped"}\t{(state b v).name}\t{age}\t{prog}\t{tag}\t{journal}"

/-- The whole `ls` report: one row per member `(id, journal, view)`, and the exit code. -/
def report (b : Bounds) (items : List (String × String × View)) : List String × Nat :=
  (items.map fun (id, j, v) => row b id j v, Heartbeat.lsExit (items.map fun (_, _, v) => alarm b v))

theorem report_exit_zero (b : Bounds) (items : List (String × String × View)) (h : (report b items).2 = 0) :
    ∀ it ∈ items, state b it.2.2 = .alive ∨ retired it.2.2 = true := by
  intro it hit
  have h' : Heartbeat.lsExit (items.map fun (_, _, v) => alarm b v) = 0 := h
  rw [Heartbeat.lsExit_zero_iff] at h'
  exact quiet_means_alive_or_retired b it.2.2 (h' _ (List.mem_map.mpr ⟨it, hit, rfl⟩))

/-! ### Non-vacuity witnesses -/

private def sampleBeatOpen : Heartbeat.Beat :=
  Heartbeat.mkBeat 1 100000 5 4 90000 false "abc"

private def sampleBeatIdle : Heartbeat.Beat :=
  Heartbeat.mkBeat 2 100000 5 5 100000 true "abc"

example : state {} { beat := none, lockHeld := false, now := 100000 } = .unknown := by decide
example : idle {} { beat := some sampleBeatIdle, lockHeld := true, now := 105000 } = true := by decide
example : state {} { beat := some sampleBeatOpen, lockHeld := true, now := 105000, verdict := .wait } = .alive := by decide
example : state {} { beat := some sampleBeatOpen, lockHeld := true, now := 105000, verdict := .stuck } = .stalled := by decide
example : alarm {} { beat := some sampleBeatOpen, lockHeld := true, now := 105000, verdict := .stuck } = true := by decide
example : state {} { beat := some sampleBeatIdle, lockHeld := true, now := 105000, verdict := .stuck } = .alive := by decide
example : state {} { beat := some sampleBeatOpen, lockHeld := false, now := 105000, verdict := .wait } = .dead := by decide
example : state {} { beat := some sampleBeatOpen, lockHeld := true, now := 200000, verdict := .wait } = .dead := by decide
example : state {} { beat := some sampleBeatOpen, lockHeld := true, now := 105000, verdict := verdictOf Judge.Thresholds.default [(AgentProgress.key, .failed)] } = .alive := by decide +kernel
example : state {} { beat := some sampleBeatOpen, lockHeld := true, now := 105000, verdict := verdictOf Judge.Thresholds.default [(AgentProgress.key, .answer 50)] } = .stalled := by decide +kernel
example : (report {} [("w1", "j1", { beat := some sampleBeatIdle, lockHeld := true, now := 105000 })]).2 = 0 := by decide

end LungSpec.HeartbeatProgress
