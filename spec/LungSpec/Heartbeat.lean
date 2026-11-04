import LungSpec.Basic
import Std.Data.String.ToNat
/-! # Liveness by heartbeat (decision 0010)

On 2026-11-03 every remote fleet worker was dead for hours; the supervisor printed `endpoint: dead` and read it as idle. Here "not seen" is
never "idle" and never "ok". What an observer can read of a member is a `View`: its last beat (if any), whether the journal's writer lock is
held, and the observer's clock. `state` is a total function of it:

* **alive**: a fresh beat AND the lock held AND (no open work, or progress within the bound);
* **stalled**: fresh beat, lock held, open work, no journal progress for the bound (alive but not working: an alarm);
* **dead**: the lock is not held, or the beat is not fresh;
* **unknown**: no beat at all (or an unreadable one). Unknown is dead: it alarms, and is never idle.

Only a member that ended cleanly (its final beat says so, and the lock is released) or that the owner retired is exempt, and a member with no
beat can only be exempt by the owner's act. `ls` exits non-zero exactly when some member alarms (`lsExit_zero_iff`). -/
namespace LungSpec.Heartbeat

/-- What a member's sidecar writes every period. `time` is wall milliseconds; `progressAt` is when the journal's record count last moved;
`openWork` says a commission is open; `ended` is written once, by a clean exit only (a killed process cannot write it). -/
structure Beat where
  seq        : Nat
  time       : Nat
  count      : Nat
  progressAt : Nat
  openWork   : Bool
  ended      : Bool
  head       : String
  deriving DecidableEq, Repr

inductive State where
  | alive | stalled | dead | unknown
  deriving DecidableEq, Repr

/-- The observer's bounds in milliseconds: a beat is stale after `deadAfter` (3 periods of 10 s), a commission stalls after `stallAfter`. -/
structure Bounds where
  deadAfter  : Nat := 30000
  stallAfter : Nat := 600000

/-- Everything an observer reads of one member. `owner` is the owner's explicit retirement. -/
structure View where
  beat     : Option Beat
  lockHeld : Bool
  now      : Nat
  owner    : Bool := false

/-- Fresh: within `deadAfter` of the observer's clock, on either side (a beat dated far in the future is not fresh, so skew cannot fake life). -/
def fresh (b : Bounds) (now : Nat) (x : Beat) : Bool := decide (now < x.time + b.deadAfter) && decide (x.time < now + b.deadAfter)

def state (b : Bounds) (v : View) : State :=
  match v.beat with
  | none => .unknown
  | some x =>
    if v.lockHeld && fresh b v.now x then
      (if x.openWork && decide (x.progressAt + b.stallAfter ≤ v.now) then .stalled else .alive)
    else .dead

/-- Idle: alive, with a fresh beat, and no open work. The only state in which a supervisor may say a member is idle. -/
def idle (b : Bounds) (v : View) : Bool :=
  match v.beat with
  | none => false
  | some x => decide (state b v = .alive) && !x.openWork

/-- Retired: the owner said so, or the member ended cleanly and let go of the lock. A member with no beat is never retired by itself. -/
def retired (v : View) : Bool :=
  v.owner || (match v.beat with | some x => x.ended && !v.lockHeld | none => false)

def alarm (b : Bounds) (v : View) : Bool := !retired v && decide (state b v ≠ .alive)

/-- `ls` exits 1 when any member alarms, else 0. -/
def lsExit (alarms : List Bool) : Nat := if alarms.any id then 1 else 0

/-! ### The theorems -/

/-- No beat: unknown, never idle. -/
theorem no_beat_unknown (b : Bounds) (v : View) (h : v.beat = none) : state b v = .unknown ∧ idle b v = false := by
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

/-- Dead and unknown are one thing to the supervisor: down. -/
def Down (s : State) : Prop := s = .dead ∨ s = .unknown

/-- **Never idle when dead** (unknown counts as dead). -/
theorem never_idle_when_dead (b : Bounds) (v : View) (h : Down (state b v)) : idle b v = false := by
  unfold idle
  cases v.beat with
  | none => rfl
  | some x => rcases h with h | h <;> simp [h]

theorem stalled_never_idle (b : Bounds) (v : View) (h : state b v = .stalled) : idle b v = false := by
  unfold idle
  cases v.beat with
  | none => rfl
  | some x => simp [h]

/-- A member whose lock is not held is never alive, whatever its last beat said. -/
theorem no_lock_not_alive (b : Bounds) (v : View) (h : v.lockHeld = false) : state b v ≠ .alive := by
  unfold state
  cases v.beat with
  | none => simp
  | some x => simp [h]

/-- A stale beat is never alive, whatever the lock says. -/
theorem stale_not_alive (b : Bounds) (v : View) (x : Beat) (hb : v.beat = some x) (h : fresh b v.now x = false) : state b v ≠ .alive := by
  simp [state, hb, h]

/-- A member with no beat alarms unless the owner retired it: not seen is never ok. -/
theorem unknown_alarms (b : Bounds) (v : View) (h : v.beat = none) (ho : v.owner = false) : alarm b v = true := by
  simp [alarm, retired, state, h, ho]

/-- Only an alive member is quiet, unless it is retired. -/
theorem quiet_means_alive_or_retired (b : Bounds) (v : View) (h : alarm b v = false) : state b v = .alive ∨ retired v = true := by
  unfold alarm at h
  by_cases hr : retired v = true
  · exact Or.inr hr
  · left; simpa [hr] using h

theorem lsExit_zero_iff (l : List Bool) : lsExit l = 0 ↔ ∀ a ∈ l, a = false := by
  by_cases h : l.any id = true
  · have hex := List.any_eq_true.mp h
    obtain ⟨a, ha, hid⟩ := hex
    simp only [lsExit, h, ite_true]
    constructor
    · intro e; omega
    · intro hall; have := hall a ha; simp_all
  · have hn : ∀ a ∈ l, a = false := by
      intro a ha
      cases a
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨true, ha, rfl⟩) h
    unfold lsExit
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh h)]
    exact ⟨fun _ a ha => hn a ha, fun _ => rfl⟩

/-- **`ls` exits 0 only if every member is alive or retired**: a dead, stalled or unknown member that is not retired can never be a quiet exit. -/
theorem ls_exit_zero_all_alive_or_retired (b : Bounds) (vs : List View) (h : lsExit (vs.map (alarm b)) = 0) :
    ∀ v ∈ vs, state b v = .alive ∨ retired v = true := by
  intro v hv
  rw [lsExit_zero_iff] at h
  exact quiet_means_alive_or_retired b v (h _ (List.mem_map_of_mem hv))

/-- The beat a sidecar writes: `lastCount`/`lastProg` are the journal count and time seen at the previous beat; progress is stamped only when the
count moved, so a beat proves life but never fakes progress. `ended` is the final beat of a clean exit. -/
def mkBeat (seq now count lastCount lastProg : Nat) (ended : Bool) (head : String) : Beat :=
  { seq, time := now, count, progressAt := if count != lastCount then now else lastProg, openWork := !ended, ended, head := if head.isEmpty then "-" else head }

theorem mkBeat_progress_only_when_moved (seq now count lastCount lastProg : Nat) (ended : Bool) (head : String) (h : count = lastCount) :
    (mkBeat seq now count lastCount lastProg ended head).progressAt = lastProg := by
  simp [mkBeat, h]

theorem mkBeat_progress_when_moved (seq now count lastCount lastProg : Nat) (ended : Bool) (head : String) (h : count ≠ lastCount) :
    (mkBeat seq now count lastCount lastProg ended head).progressAt = now := by
  simp [mkBeat, h]

/-- A beat is written fresh: it is dated by the clock that wrote it (so a stale file is never mistaken for a new beat). -/
theorem mkBeat_fresh (b : Bounds) (seq now count lastCount lastProg : Nat) (ended : Bool) (head : String) (h : 0 < b.deadAfter) :
    fresh b now (mkBeat seq now count lastCount lastProg ended head) = true := by
  simp [fresh, mkBeat, h]

/-- The beat that ends a run says there is no open work; every other beat says there is. -/
theorem mkBeat_open (seq now count lastCount lastProg : Nat) (ended : Bool) (head : String) :
    (mkBeat seq now count lastCount lastProg ended head).openWork = !ended := rfl

/-! ### The record and the report (text, so a reader that cannot parse a beat sees no beat: unknown) -/

def Beat.fields (x : Beat) : List String :=
  [toString x.seq, toString x.time, toString x.count, toString x.progressAt, toString (if x.openWork then 1 else 0 : Nat), toString (if x.ended then 1 else 0 : Nat), x.head]

/-- Parse the seven fields of a beat, else none (an unreadable beat is no beat). -/
def Beat.ofFields : List String → Option Beat
  | [a, t, c, p, o, e, h] => do
    some { seq := ← a.toNat?, time := ← t.toNat?, count := ← c.toNat?, progressAt := ← p.toNat?, openWork := (← o.toNat?) != 0, ended := (← e.toNat?) != 0, head := h }
  | _ => none

def Beat.render (x : Beat) : String := " ".intercalate x.fields
def Beat.parse (s : String) : Option Beat := Beat.ofFields (s.trimAscii.toString.splitOn " ")

/-- The record round-trips (at the fields; the head is a hex digest, never containing a space: the writer and the reader are tested on the file). -/
theorem Beat.ofFields_fields (x : Beat) : Beat.ofFields x.fields = some x := by
  have hn : ∀ n : Nat, (toString n).toNat? = some n := fun n => Nat.toNat?_repr n
  cases x with
  | mk seq time count progressAt openWork ended head =>
    cases openWork <;> cases ended <;> simp only [Beat.fields, Beat.ofFields, hn] <;> simp

/-- Anything but seven fields is no beat. -/
theorem Beat.ofFields_short (l : List String) (h : l.length < 7) : Beat.ofFields l = none := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl

def State.name : State → String
  | .alive => "alive" | .stalled => "stalled" | .dead => "dead" | .unknown => "unknown"

/-- One line of `ls`: id, lock, state, beat age and progress age (seconds), journal; `ALARM` when it alarms, `retired` when exempt. -/
def row (b : Bounds) (id journal : String) (v : View) : String :=
  let age := match v.beat with | some x => s!"{(v.now - x.time) / 1000}s" | none => "no-beat"
  let prog := match v.beat with | some x => s!"{(v.now - x.progressAt) / 1000}s" | none => "-"
  let tag := if retired v then "retired" else if alarm b v then "ALARM" else if idle b v then "idle" else "ok"
  s!"{id}\t{if v.lockHeld then "running" else "stopped"}\t{(state b v).name}\t{age}\t{prog}\t{tag}\t{journal}"

/-- The whole `ls` report: one row per member `(id, journal, view)`, and the exit code. -/
def report (b : Bounds) (items : List (String × String × View)) : List String × Nat :=
  (items.map fun (id, j, v) => row b id j v, lsExit (items.map fun (_, _, v) => alarm b v))

theorem report_exit_zero (b : Bounds) (items : List (String × String × View)) (h : (report b items).2 = 0) :
    ∀ it ∈ items, state b it.2.2 = .alive ∨ retired it.2.2 = true := by
  intro it hit
  have h' : lsExit (items.map fun (_, _, v) => alarm b v) = 0 := h
  rw [lsExit_zero_iff] at h'
  exact quiet_means_alive_or_retired b it.2.2 (h' _ (List.mem_map.mpr ⟨it, hit, rfl⟩))

end LungSpec.Heartbeat
