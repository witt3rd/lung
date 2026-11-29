import LungSpec.ServeTick
import LungSpec.DispatchHostRead
import LungSpec.DispatchRunWorld
import LungSpec.JsonBridge

/-! # LungSpec.ServeReattach: the re-attach of `lung-serve` as a plan the interpreter performs (decision 0043, slice 5; decision 0047)

`Lung.ServeMain.reattach` and `stopWorker` used to decide inside the interpreter: when the queue must be read, what each run record gets, which worker is stopped, how long the grace lasts, whether to KILL. All of it is here, as total functions of typed data:

* **What the interpreter read** (`Facts`, made by `factsOf` from the texts of the record's files): the record, the process's stat, the lease the claim names. `procPathOf` names the stat file to read, `leaseOfText` reads `claimed.json`.
* **The plan** (`plan`): one `Entry` per record, in order, a function of (profile, the queue's held leases, the facts) only: the line to say, the directory whose worker is stopped first, the reap to run after, and what the record counts as for the host's reserve. `wantsHeld` says whether the queue need be read at all. The interpreter says, then stops, then runs the call, for each entry in turn (observed at the process boundary by `scripts/test_serve.sh`).
* **The stop of an orphan's worker** (`StopPlan`, `stopPlanOf`): the TERM, the file whose stat tells whether the group is gone, the grace and the poll, the KILL; `StopPlan.next` is the loop's one step (sleep again, or end) over the grace of `DispatchRunWorld.graceLook`, `StopPlan.hard` the KILL after it.

**The scope** (2026-11-19): a worker runs in its own systemd scope (decision 0051) and `lake` and `lean` start processes in sessions of their own, which the group stop never reaches (MEASURED: 13 GB per orphan for up to five hours). The starter records the scope's unit name (`ServePlan.scopeUnitOf`, the file `scope` of the run record); `Facts.scope` reads it, and `Entry.stopScope` is the unit to stop, AFTER the group's TERM, grace and KILL and BEFORE the reap, for an orphan and for a dead worker whose scope may remain (`scopeStopOf`). `claimedScopes` is what the records own: the sweep (`ScopeSweep`) leaves those alone.

Proved (each beside a non-vacuity witness): `stepOf_stopScope_iff` (the scope is stopped exactly for a recorded scope of an orphan or a dead worker, once), `stepOf_orphan_scope`, `stepOf_held_scope_untouched` (a held worker is never touched), `stepOf_no_scope` (no recorded scope: today's behaviour), `claimedScopes_mem`, `plan_length` (one entry per record), `stepOf_dead` (a dead worker's record gets exactly the reap, no stop), `stepOf_orphan` (an orphan is said, stopped, then reaped by that one call), `stepOf_live_untouched` (a live worker's record is never touched), `stepOf_skip_nothing`, `stepOf_held_irrelevant` (a record that does not need the queue is planned the same whatever the snapshot), `wantsHeld_iff`, `runningOf_le`, `stopPlanOf_signals`, `stopPlanOf_witness`, `StopPlan.next_gone`, `StopPlan.next_expired`, `StopPlan.next_wait`, `StopPlan.next_progress` (each step moves the wait forward and stays inside the grace), `StopPlan.hard_gone`, `StopPlan.hard_live`.

Not proved: that the interpreter performs an entry in the order it is given (say, stop, call); that `kill` and `/proc` do what their names say. -/
namespace LungSpec.ServeReattach
open Lean

/-! ## What the interpreter read of one run record -/

/-- A run record's directory as read: the directory and the id it names, the record, the process the pid names (its stat) and the lease the claim names. -/
structure Facts where
  dir : String
  id : String
  record : Reattach.Record
  proc : Option Reattach.Proc
  lease : Option Reattach.Lease
  /-- The systemd scope the starter recorded for the worker (`scope` file of the record): `none` for a record made before scopes were recorded, or on a host with no `scope_slice`. -/
  scope : Option String := none
  deriving Repr, DecidableEq

/-- The stat file to read for a pid file's text (none when it names no pid). -/
def procPathOf (pidText : Option String) : Option String := (ServeRun.natOfFile pidText).map ServeRun.procStatPath

/-- The lease a `claimed.json` text names (none: no file, not JSON, or no message and delivery numbers). -/
def leaseOfText (claimed : Option String) : Option Reattach.Lease := (claimed.bind ServeTick.parseJson).bind (fun j => ServeRun.leaseOfJson (JsonBridge.ofLean j))

/-- The facts of a record from the texts of its files and its age. -/
def factsOf (dir id : String) (pidText startText : Option String) (age : Nat) (stat claimed : Option String) (scopeText : Option String := none)
    (slice : Option String := none) (cgroupText : Option String := none) : Facts :=
  { dir, id, record := ServeRun.recordOf pidText startText age, proc := stat.bind Reattach.statOf, lease := leaseOfText claimed, scope := ServeRun.scopeFor slice scopeText cgroupText }

/-- The scope a record owns is the one the starter recorded, else the one the worker's own cgroup shows under the pool's slice (a worker whose starter did not name its scope: `run-p<pid>-i<n>.scope`). -/
theorem factsOf_scope (d i : String) (p s : Option String) (a : Nat) (st c : Option String) (r : Option String) (sl : Option String) (cg : Option String) :
    (factsOf d i p s a st c r sl cg).scope = ServeRun.scopeFor sl r cg := rfl

theorem factsOf_scope_witness :
    (factsOf "/d" "i" none none 0 none none none (some "lung-pool.slice") (some "0::/u/lung-pool.slice/run-p42-i7.scope\n")).scope = some "run-p42-i7.scope" ∧
    (factsOf "/d" "i" none none 0 none none none none (some "0::/u/lung-pool.slice/run-p42-i7.scope\n")).scope = none := by
  decide +kernel

example : procPathOf (some "42\n") = some "/proc/42/stat" := by decide +kernel
example : procPathOf none = none ∧ procPathOf (some "x") = none := by decide +kernel
example : leaseOfText none = none := rfl

/-! ## The plan -/

/-- What to do with one record, in this order: say the line, stop the worker of the directory (its process group), stop the worker's SCOPE (every process systemd holds in it: what `lake` and `lean` started in sessions of their own), run the call. `counts` is what the record counts as for the host's reserve; `claim` is the scope the record owns (the sweep leaves it alone). -/
structure Entry where
  say : Option String
  stop : Option String
  stopScope : Option String
  call : Option ServeRun.ReapCall
  counts : Reattach.Verdict
  claim : Option String
  deriving Repr, DecidableEq

/-- Is the queue's snapshot needed at all: when some record is a live worker that names a lease (`some ()`). -/
def wantsHeld (fs : List Facts) : Option Unit :=
  if fs.any (fun f => Reattach.needsHeld f.record f.proc f.lease) then some () else none

/-- The scope to stop for a decision: the record's recorded scope, when the worker is an orphan (`stop`) or dead (`reap`: its leftovers may outlive it); never for a worker left alone or a record being made. -/
def scopeStopOf : Reattach.Decision → Option String → Option String
  | .stop, u => u
  | .reap, u => u
  | .skip, _ => none
  | .leave, _ => none

/-- **One record's entry**: `Reattach.step` decides, `ServeRun.decisionAction` says what it means; an orphan is stopped (its directory), its scope stopped, and then reaped. -/
def stepOf (profilePath : String) (held : Option (List Reattach.Lease)) (f : Facts) : Entry :=
  let d := Reattach.step held f.lease f.record f.proc
  let a := ServeRun.decisionAction f.id profilePath f.record.pid d
  { say := ServeTick.sayOf a, stop := (ServeTick.afterStopOf a).map (fun _ => f.dir), stopScope := scopeStopOf d f.scope,
    call := ServeTick.callOf a <|> ServeTick.afterStopOf a, counts := Reattach.countAs d, claim := f.scope }

/-- **The plan**: one entry per record, in order. -/
def plan (profilePath : String) (held : Option (List Reattach.Lease)) (fs : List Facts) : List Entry := fs.map (stepOf profilePath held)

/-- The items live on this host after the plan: the entries that are not dead (`DispatchHostRead.liveCount`). -/
def runningOf (es : List Entry) : Nat := DispatchHostRead.liveCount (es.map (·.counts))

theorem plan_length (pp : String) (held : Option (List Reattach.Lease)) (fs : List Facts) : (plan pp held fs).length = fs.length := by
  simp [plan]

/-- A sample record: a live worker (pid 7, start 99) of the claim `(9, 1)`. -/
def liveFacts : Facts := { dir := "/h/runs/i9", id := "i9", record := ⟨some 7, some 99, 0⟩, proc := some ⟨'S', 99⟩, lease := some (9, 1) }
def deadFacts : Facts := { liveFacts with proc := none }
def youngFacts : Facts := { dir := "/h/runs/y", id := "y", record := ⟨none, none, 3⟩, proc := none, lease := none }

/-- A record whose worker is dead gets exactly the reap, and no stop, whatever the queue says. -/
theorem stepOf_dead (pp : String) (held : Option (List Reattach.Lease)) (f : Facts) (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.reap) :
    stepOf pp held f = { say := some (ServeRun.reapLine f.id), stop := none, stopScope := f.scope, call := some (ServeRun.reapCall f.id pp), counts := Reattach.Verdict.reap, claim := f.scope } := by
  have hd : Reattach.step held f.lease f.record f.proc = Reattach.Decision.reap := ((Reattach.reattach_total held f.lease f.record f.proc).2.2.1).2 hv
  simp [stepOf, hd, ServeRun.decisionAction, ServeRun.actionOf, ServeTick.sayOf, ServeTick.callOf, ServeTick.afterStopOf, Reattach.countAs, scopeStopOf]

theorem stepOf_dead_witness : stepOf "/p" none deadFacts = { say := some (ServeRun.reapLine "i9"), stop := none, stopScope := none, call := some (ServeRun.reapCall "i9" "/p"), counts := Reattach.Verdict.reap, claim := none } :=
  stepOf_dead _ _ _ rfl

/-- **An orphan is said, stopped, then reaped by that one call**: a live worker whose lease the queue does not show as held is stopped (its directory), and the entry's one call is the reap of its leftovers, run after the stop; it counts as dead. -/
theorem stepOf_orphan (pp : String) (held : Option (List Reattach.Lease)) (f : Facts)
    (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.leave) (ho : Reattach.orphan held f.lease = true) :
    stepOf pp held f = { say := some (ServeRun.orphanLine f.id), stop := some f.dir, stopScope := f.scope, call := some (ServeRun.reapCall f.id pp), counts := Reattach.Verdict.reap, claim := f.scope } := by
  have hd : Reattach.step held f.lease f.record f.proc = Reattach.Decision.stop := (Reattach.reattach_stop_iff held f.lease f.record f.proc).2 ⟨hv, ho⟩
  simp [stepOf, hd, ServeRun.decisionAction, ServeTick.sayOf, ServeTick.callOf, ServeTick.afterStopOf, Reattach.countAs, scopeStopOf]

theorem stepOf_orphan_witness : (stepOf "/p" (some []) liveFacts).stop = some "/h/runs/i9" ∧ (stepOf "/p" (some []) liveFacts).call = some (ServeRun.reapCall "i9" "/p") :=
  ⟨by rw [stepOf_orphan _ _ _ rfl (by decide)]; rfl, by rw [stepOf_orphan _ _ _ rfl (by decide)]; rfl⟩

/-- **A live worker's record is never touched**: a worker that is alive and not an orphan is said to be left alone, never stopped and never reaped, and it counts as live. -/
theorem stepOf_live_untouched (pp : String) (held : Option (List Reattach.Lease)) (f : Facts)
    (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.leave) (ho : Reattach.orphan held f.lease = false) :
    stepOf pp held f = { say := some (ServeRun.leaveLine f.id f.record.pid), stop := none, stopScope := none, call := none, counts := Reattach.Verdict.leave, claim := f.scope } := by
  have hd : Reattach.step held f.lease f.record f.proc = Reattach.Decision.leave := by
    unfold Reattach.step; simp [hv, ho]
  simp [stepOf, hd, ServeRun.decisionAction, ServeRun.actionOf, ServeTick.sayOf, ServeTick.callOf, ServeTick.afterStopOf, Reattach.countAs, scopeStopOf]

theorem stepOf_live_witness : stepOf "/p" (some [(9, 1)]) liveFacts = { say := some (ServeRun.leaveLine "i9" (some 7)), stop := none, stopScope := none, call := none, counts := Reattach.Verdict.leave, claim := none } :=
  stepOf_live_untouched _ _ _ rfl (by decide)

/-- **The scope is stopped exactly for an orphan or a dead worker that has a recorded scope, once**: the entry's `stopScope` is the record's scope when the decision is `stop` or `reap`, and nothing otherwise, so a worker the queue shows as held (left alone) and a record being made are never touched, and a record with no scope is planned as it was (the group stop and the reap, no scope). -/
theorem stepOf_stopScope_iff (pp : String) (held : Option (List Reattach.Lease)) (f : Facts) (u : String) :
    (stepOf pp held f).stopScope = some u ↔
      f.scope = some u ∧ (Reattach.step held f.lease f.record f.proc = Reattach.Decision.stop ∨ Reattach.step held f.lease f.record f.proc = Reattach.Decision.reap) := by
  unfold stepOf
  cases hd : Reattach.step held f.lease f.record f.proc <;> simp [scopeStopOf]

/-- An orphan with a recorded scope gets exactly that one stop, after its group's stop and before the reap (the entry's order: say, stop, stop scope, call). -/
theorem stepOf_orphan_scope (pp : String) (held : Option (List Reattach.Lease)) (f : Facts) (u : String) (hs : f.scope = some u)
    (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.leave) (ho : Reattach.orphan held f.lease = true) :
    (stepOf pp held f).stop = some f.dir ∧ (stepOf pp held f).stopScope = some u := by
  rw [stepOf_orphan pp held f hv ho]; exact ⟨rfl, hs⟩

/-- A worker the queue shows as held is never touched, scope or not. -/
theorem stepOf_held_scope_untouched (pp : String) (held : Option (List Reattach.Lease)) (f : Facts)
    (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.leave) (ho : Reattach.orphan held f.lease = false) :
    (stepOf pp held f).stopScope = none ∧ (stepOf pp held f).stop = none := by
  rw [stepOf_live_untouched pp held f hv ho]; exact ⟨rfl, rfl⟩

/-- A record with no recorded scope falls back to the existing behaviour: no scope stop, whatever the decision. -/
theorem stepOf_no_scope (pp : String) (held : Option (List Reattach.Lease)) (f : Facts) (h : f.scope = none) : (stepOf pp held f).stopScope = none := by
  unfold stepOf; cases Reattach.step held f.lease f.record f.proc <;> simp [scopeStopOf, h]

/-- The non-vacuity witnesses: an orphan with a scope, a worker with a scope the queue holds, an orphan and a dead worker with none, a dead worker with one (an orphan of an orphan: its pid is gone, its scope remains). -/
theorem stepOf_scope_witness :
    (stepOf "/p" (some []) { liveFacts with scope := some "lung-i9-9-1.scope" }).stopScope = some "lung-i9-9-1.scope" ∧
    (stepOf "/p" (some [(9, 1)]) { liveFacts with scope := some "lung-i9-9-1.scope" }).stopScope = none ∧
    (stepOf "/p" (some []) liveFacts).stopScope = none ∧ (stepOf "/p" (some []) liveFacts).stop = some "/h/runs/i9" ∧
    (stepOf "/p" none { deadFacts with scope := some "lung-i9-9-1.scope" }).stopScope = some "lung-i9-9-1.scope" ∧
    (stepOf "/p" none { youngFacts with scope := some "lung-y-1-1.scope" }).stopScope = none := by
  decide +kernel

/-- **A record another worker is making right now is left entirely alone**: nothing said, stopped or run. -/
theorem stepOf_skip_nothing (pp : String) (held : Option (List Reattach.Lease)) (f : Facts)
    (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.skip) :
    stepOf pp held f = { say := none, stop := none, stopScope := none, call := none, counts := Reattach.Verdict.skip, claim := f.scope } := by
  have hd : Reattach.step held f.lease f.record f.proc = Reattach.Decision.skip := ((Reattach.reattach_total held f.lease f.record f.proc).2.1).2 hv
  simp [stepOf, hd, ServeRun.decisionAction, ServeRun.actionOf, ServeTick.sayOf, ServeTick.callOf, ServeTick.afterStopOf, Reattach.countAs, scopeStopOf]

theorem stepOf_skip_witness : stepOf "/p" none youngFacts = { say := none, stop := none, stopScope := none, call := none, counts := Reattach.Verdict.skip, claim := none } :=
  stepOf_skip_nothing _ _ _ rfl

/-- **The queue is read only when it can matter**: a record that does not need the snapshot is planned the same whatever the snapshot says. -/
theorem stepOf_held_irrelevant (pp : String) (h1 h2 : Option (List Reattach.Lease)) (f : Facts)
    (hn : Reattach.needsHeld f.record f.proc f.lease = false) : stepOf pp h1 f = stepOf pp h2 f := by
  have key : Reattach.step h1 f.lease f.record f.proc = Reattach.step h2 f.lease f.record f.proc := by
    unfold Reattach.step
    cases hv : Reattach.verdict f.record f.proc with
    | skip => rfl
    | reap => rfl
    | leave =>
      cases hl : f.lease with
      | none => cases h1 <;> cases h2 <;> simp [Reattach.orphan]
      | some l => simp [Reattach.needsHeld, hv, hl] at hn
  unfold stepOf; rw [key]

theorem stepOf_held_irrelevant_witness : stepOf "/p" none deadFacts = stepOf "/p" (some []) deadFacts :=
  stepOf_held_irrelevant _ _ _ _ rfl

/-- The snapshot is wanted exactly when some record needs it. -/
theorem wantsHeld_iff (fs : List Facts) : wantsHeld fs = some () ↔ ∃ f ∈ fs, Reattach.needsHeld f.record f.proc f.lease = true := by
  unfold wantsHeld
  by_cases h : fs.any (fun f => Reattach.needsHeld f.record f.proc f.lease) = true
  · simp only [h, ite_true, true_iff]
    simpa [List.any_eq_true] using h
  · simp only [h]
    simp [List.any_eq_true] at h ⊢
    exact h

theorem wantsHeld_witness : wantsHeld [liveFacts] = some () ∧ wantsHeld [deadFacts, youngFacts] = none ∧ wantsHeld [] = none := by decide

/-- The scopes the records own (the sweep leaves them alone): every recorded scope, whatever its worker's state. -/
def claimedScopes (fs : List Facts) : List String := fs.filterMap (·.scope)

theorem claimedScopes_mem (fs : List Facts) (u : String) : u ∈ claimedScopes fs ↔ ∃ f ∈ fs, f.scope = some u := by
  simp [claimedScopes, List.mem_filterMap]

theorem claimedScopes_witness : claimedScopes [{ liveFacts with scope := some "u1" }, deadFacts, { youngFacts with scope := some "u2" }] = ["u1", "u2"] := by decide +kernel

/-- The reserve's count is never more than the records. -/
theorem runningOf_le (es : List Entry) : runningOf es ≤ es.length := by
  unfold runningOf DispatchHostRead.liveCount
  calc ((es.map (·.counts)).filter (· != Reattach.Verdict.reap)).length ≤ (es.map (·.counts)).length := List.length_filter_le _ _
    _ = es.length := by simp

theorem runningOf_witness : runningOf (plan "/p" (some []) [liveFacts, deadFacts, youngFacts]) = 1 := by decide +kernel

/-- **A dead worker's whole scope is in the plan's stop list; a live worker's never is**: a record the verdict calls dead (the worker's pid is gone or reused), or an orphan, has its recorded scope stopped by NAME; a worker the verdict leaves alone and the queue holds has none. (The cause of 2026-11-21: the scope was not NAMED in the record, so the dead worker's `lung-work run`, `lake` and `lean` were in no list. `factsOf` now also reads the name from the worker's cgroup.) -/
def stopScopes (es : List Entry) : List String := es.filterMap (·.stopScope)

theorem stopScopes_mem (pp : String) (held : Option (List Reattach.Lease)) (fs : List Facts) (u : String) :
    u ∈ stopScopes (plan pp held fs) ↔ ∃ f ∈ fs, f.scope = some u ∧
      (Reattach.step held f.lease f.record f.proc = Reattach.Decision.stop ∨ Reattach.step held f.lease f.record f.proc = Reattach.Decision.reap) := by
  simp only [stopScopes, plan, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨e, ⟨f, hf, rfl⟩, he⟩; exact ⟨f, hf, (stepOf_stopScope_iff pp held f u).1 he⟩
  · rintro ⟨f, hf, h⟩; exact ⟨stepOf pp held f, ⟨f, hf, rfl⟩, (stepOf_stopScope_iff pp held f u).2 h⟩

/-- A dead worker with a scope: the scope is in the stop list. -/
theorem stopScopes_dead (pp : String) (held : Option (List Reattach.Lease)) (fs : List Facts) (f : Facts) (u : String) (hf : f ∈ fs)
    (hs : f.scope = some u) (hv : Reattach.verdict f.record f.proc = Reattach.Verdict.reap) : u ∈ stopScopes (plan pp held fs) :=
  (stopScopes_mem pp held fs u).2 ⟨f, hf, hs, Or.inr (((Reattach.reattach_total held f.lease f.record f.proc).2.2.1).2 hv)⟩

/-- A live worker the queue holds: its scope is in no stop list (when no other record names it). -/
theorem stopScopes_live (pp : String) (held : Option (List Reattach.Lease)) (fs : List Facts) (u : String)
    (h : ∀ f ∈ fs, f.scope = some u → Reattach.verdict f.record f.proc = Reattach.Verdict.leave ∧ Reattach.orphan held f.lease = false) : u ∉ stopScopes (plan pp held fs) := by
  intro hm
  obtain ⟨f, hf, hs, hd⟩ := (stopScopes_mem pp held fs u).1 hm
  obtain ⟨hv, ho⟩ := h f hf hs
  have : Reattach.step held f.lease f.record f.proc = Reattach.Decision.leave := by unfold Reattach.step; simp [hv, ho]
  rcases hd with hd | hd <;> rw [this] at hd <;> cases hd

theorem stopScopes_witness :
    stopScopes (plan "/p" none [{ deadFacts with scope := some "lung-i9-9-1.scope" }]) = ["lung-i9-9-1.scope"] ∧
    stopScopes (plan "/p" (some [(9, 1)]) [{ liveFacts with scope := some "lung-i9-9-1.scope" }]) = [] := by
  decide +kernel

/-! ## The build lock's holder

The scopes of the records that are not dead (`liveScopes`: the verdict is not reap, no orphan) are the only scopes allowed to hold the host's build lock. `lockPlan` reads the holder the interpreter found (`ServeRun.lockHolderOf`, from `/proc/locks` and the holder's cgroup) and says `build lock held by UNIT for N seconds`; a holder outside every live scope is stopped (a dead worker cannot keep the lock), by name; a holder in a live scope is left alone. There is no timeout of ours: the lander's own step timeout is the operator's data. -/

/-- The scopes of the entries that are not dead. -/
def liveScopes (es : List Entry) : List String := es.filterMap fun e => if e.counts == Reattach.Verdict.reap then none else e.claim

/-- What the tick does about the lock: say who holds it and for how long, write the holder record, stop a holder no live record owns. -/
structure LockPlan where
  say : Option String
  record : Option (String × Nat)
  stop : Option String
  deriving Repr, DecidableEq

def lockPlan (holder : Option String) (prev : Option (String × Nat)) (now : Nat) (live : List String) : LockPlan :=
  match holder with
  | none => { say := none, record := none, stop := none }
  | some u =>
    let r := ServeRun.lockRecordOf (some u) prev now
    { say := some (ServeRun.lockLine u now (ServeRun.holderSince prev u now)), record := r, stop := if live.contains u then none else some u }

/-- **A holder is stopped exactly when no live record owns its scope**. -/
theorem lockPlan_stop_iff (holder : Option String) (prev : Option (String × Nat)) (now : Nat) (live : List String) (u : String) :
    (lockPlan holder prev now live).stop = some u ↔ holder = some u ∧ u ∉ live := by
  cases holder with
  | none => simp [lockPlan]
  | some h =>
    by_cases hl : h ∈ live
    · simp [lockPlan, hl]
      intro hh; subst hh; exact hl
    · have hc : live.contains h = false := by simpa using hl
      simp only [lockPlan, hc]
      simp
      intro h2; subst h2; exact hl

/-- A live record's scope keeps the lock. -/
theorem lockPlan_live_kept (u : String) (prev : Option (String × Nat)) (now : Nat) (live : List String) (h : u ∈ live) :
    (lockPlan (some u) prev now live).stop = none := by
  simp [lockPlan, h]

/-- **A dead worker's scope cannot keep the lock**: the scope of a record the verdict calls dead is not live (when no live record names it), a holder in that scope is stopped (the witness: `lockPlan_witness`). -/
theorem lockPlan_dead_stopped (pp : String) (held : Option (List Reattach.Lease)) (fs : List Facts) (u : String) (prev : Option (String × Nat)) (now : Nat)
    (hall : ∀ g ∈ fs, g.scope = some u → Reattach.verdict g.record g.proc = Reattach.Verdict.reap) :
    (lockPlan (some u) prev now (liveScopes (plan pp held fs))).stop = some u := by
  rw [lockPlan_stop_iff]
  refine ⟨rfl, ?_⟩
  intro hm
  simp only [liveScopes, plan, List.mem_filterMap, List.mem_map] at hm
  obtain ⟨e, ⟨g, hg, rfl⟩, he⟩ := hm
  have hgs : g.scope = some u := by
    by_cases hc : (stepOf pp held g).counts == Reattach.Verdict.reap
    · simp [hc] at he
    · simp only [hc] at he; simpa [stepOf] using he
  have hgv := hall g hg hgs
  have hd : Reattach.step held g.lease g.record g.proc = Reattach.Decision.reap := ((Reattach.reattach_total held g.lease g.record g.proc).2.2.1).2 hgv
  have : (stepOf pp held g).counts = Reattach.Verdict.reap := by simp [stepOf, hd, Reattach.countAs]
  simp [this] at he

theorem lockPlan_witness :
    lockPlan none none 5 [] = { say := none, record := none, stop := none } ∧
    lockPlan (some "run-p1-i2.scope") (some ("run-p1-i2.scope", 40)) 100 [] =
      { say := some "build lock held by run-p1-i2.scope for 60 seconds", record := some ("run-p1-i2.scope", 40), stop := some "run-p1-i2.scope" } ∧
    (lockPlan (some "lung-a-1-1.scope") none 100 ["lung-a-1-1.scope"]).stop = none ∧
    liveScopes (plan "/p" (some []) [{ liveFacts with scope := some "u1" }, { deadFacts with scope := some "u2" }, { youngFacts with scope := some "u3" }]) = ["u3"] ∧
    liveScopes (plan "/p" (some [(9, 1)]) [{ liveFacts with scope := some "u1" }]) = ["u1"] := by
  decide +kernel

/-! ## The stop of an orphan's worker -/

/-- What stopping a worker takes: the TERM's `kill` arguments, the stat file that says whether its group is gone, the KILL's arguments, the grace and the poll (milliseconds). -/
structure StopPlan where
  term : Option (Array String)
  look : Option String
  kill : Option (Array String)
  graceMs : Nat
  pollMs : Nat

/-- The plan of a stop, from the worker's pid file text: the supervisor's own signals, grace and poll. -/
def stopPlanOf (pidText : Option String) : StopPlan :=
  { term := ServeRun.stopTerm pidText, look := (ServeRun.stopPid pidText).map ServeRun.procStatPath, kill := ServeRun.stopKill pidText,
    graceMs := ServeRun.stopGraceMs, pollMs := ServeRun.stopPollMs }

theorem stopPlanOf_signals (t : Option String) : (stopPlanOf t).term = ServeRun.stopTerm t ∧ (stopPlanOf t).kill = ServeRun.stopKill t := ⟨rfl, rfl⟩

/-- The witness, in two parts the kernel can compute (`trimAscii` of a text is not among them): the pid read from a file's text names the stat file, and a pid names the signals' arguments. -/
theorem stopPlanOf_witness : (stopPlanOf (some "42\n")).look = some "/proc/42/stat" ∧ (stopPlanOf none).look = none ∧
    DispatchRunRead.termArgs "42" = some #["-TERM", "--", "-42"] ∧ DispatchRunRead.killNowArgs "42" = some #["-KILL", "--", "-42"] := by
  decide +kernel

/-- **One step of the wait**: while the grace has not passed and the group is not gone, sleep and look again, with the time waited after the poll; otherwise the wait is over. -/
def StopPlan.next (p : StopPlan) (waited : Nat) (gone : Bool) : Option Nat :=
  match DispatchRunWorld.graceLook p.graceMs waited with
  | none => none
  | some _ => if gone then none else some (DispatchRunWorld.graceNext waited p.pollMs)

/-- **The KILL after the wait**: only when the group is still there. -/
def StopPlan.hard (p : StopPlan) (gone : Bool) : Option (Array String) := (DispatchRunWorld.hardStop gone).bind (fun _ => p.kill)

/-- A group seen gone ends the wait. -/
theorem StopPlan.next_gone (p : StopPlan) (w : Nat) : p.next w true = none := by
  unfold StopPlan.next; cases DispatchRunWorld.graceLook p.graceMs w <;> simp

/-- The grace passed ends the wait. -/
theorem StopPlan.next_expired (p : StopPlan) (w : Nat) (g : Bool) (h : p.graceMs ≤ w) : p.next w g = none := by
  unfold StopPlan.next DispatchRunWorld.graceLook; simp [Nat.not_lt.2 h]

/-- Inside the grace, with the group still there, the wait goes on by one poll. -/
theorem StopPlan.next_wait (p : StopPlan) (w : Nat) (h : w < p.graceMs) : p.next w false = some (w + p.pollMs) := by
  unfold StopPlan.next DispatchRunWorld.graceLook DispatchRunWorld.graceNext; simp [h]

/-- Every step moves the wait forward (a poll of at least one millisecond) and starts inside the grace: the wait ends. -/
theorem StopPlan.next_progress (p : StopPlan) (w w' : Nat) (g : Bool) (hp : 1 ≤ p.pollMs) (h : p.next w g = some w') : w < w' ∧ w < p.graceMs := by
  unfold StopPlan.next DispatchRunWorld.graceLook DispatchRunWorld.graceNext at h
  by_cases hw : w < p.graceMs
  · cases g <;> simp [hw] at h <;> omega
  · simp [hw] at h

theorem StopPlan.next_witness : (stopPlanOf (some "42\n")).next 0 false = some 500 ∧ (stopPlanOf (some "42\n")).next 0 true = none ∧ (stopPlanOf (some "42\n")).next 20000 false = none := by
  decide +kernel

/-- A group gone is not killed. -/
theorem StopPlan.hard_gone (p : StopPlan) : p.hard true = none := rfl

/-- A group still there after the wait is killed (with the plan's KILL). -/
theorem StopPlan.hard_live (p : StopPlan) : p.hard false = p.kill := by
  unfold StopPlan.hard DispatchRunWorld.hardStop; simp

theorem StopPlan.hard_witness : (stopPlanOf (some "42\n")).hard false = (stopPlanOf (some "42\n")).kill ∧ (stopPlanOf (some "42\n")).hard true = none :=
  ⟨StopPlan.hard_live _, StopPlan.hard_gone _⟩

end LungSpec.ServeReattach
