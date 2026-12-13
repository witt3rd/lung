module

import all Init.Data.String.Basic
import all Init.Data.Nat.ToString

/-! # Reattach: when a worker's run record means the worker is dead (decision 0043, slice 5)

TODAY `pool/claim` re-attaches in shell (grep `re-attach` and `alive()`): for each run record directory of this host it is SKIPPED when it has no `pid` file and is younger than 30 seconds
(another worker is making it right now), the worker is LEFT ALONE when it has a pid file and `alive PID START` holds, and otherwise the worker is dead and its leftovers are REAPED.
`alive pid start` reads `/proc/<pid>/stat`: the file exists, the state letter (the first field after the `)` that closes the command name) is not `Z`, and the 20th field after that `)`
(the process's start time, field 22 of the stat) equals the `start` the claim recorded from its own stat. This module STATES that decision as pure functions: `statOf` reads the TEXT
of a stat file (a format WE read, so parsing it is code), `verdict` decides skip, leave or reap from a run record and what `statOf` found (`none` when the stat file is missing).
The boundary check that compares it with the real `/proc` and a bash replica of `alive` is `Lung.ReattachCheck`.

The command name sits between the FIRST `(` and the LAST `)` and may itself contain spaces and parentheses, so `statOf` splits at the last `)`, never the first.

Proved (each with a concrete witness beside it): `verdict_young_skip` (no pid and younger than `youngSeconds` is skip); `verdict_alive_leave` (a pid whose process is not a zombie and has the
recorded start is leave); `verdict_zombie_reap`; `verdict_start_mismatch_reap` (the same pid number reused by another process is reap: the point of the start field); `verdict_no_proc_reap`;
`statOf_name_with_parens` (names holding spaces and `)` still give the right state and start, on a family of concrete stat texts); `verdict_total` (the verdict is exactly one of the three, and
`verdict_skip_iff` and `verdict_leave_iff` say when).

**The orphan** (the queue is the truth about a lease): a worker that `verdict` leaves alone is still not doing anyone's work when the queue does not show its item, at its delivery, as held by THIS host (the item has an outcome, another host or nobody holds it, or
this host holds a later delivery). `step` is `verdict` plus that case: the fourth answer `stop`. Proved: `reattach_orphan_stops` (a live worker whose lease is not in the held set is stopped), `reattach_held_left_alone` (one whose lease is held is left alone, as `verdict`
has it), `reattach_unreadable_never_stops` (a snapshot that could not be read, or a record that names no lease, never stops a worker: an unreachable queue is not evidence of an orphan), `reattach_stop_iff`, `reattach_stop_live` (only a live worker is ever stopped),
`reattach_total` (the step is exactly one of four and agrees with `verdict` except that a live worker may be stopped) and `needsHeld_false_not_stop` (the snapshot need be read only when `needsHeld`). Not proved: that the kernel writes the stat format `statOf` reads (the suite reads the real `/proc`). -/
@[expose] public section

namespace LungSpec.Reattach

/-- What the stat file says about a process: its state letter and its start time (field 22 of the file, in clock ticks since boot). -/
structure Proc where
  /-- The process state letter (`R`, `S`, `D`, `Z`, ...). -/
  state : Char
  /-- The start time. -/
  start : Nat
  deriving Repr, DecidableEq

/-- A run record directory as the claim sees it: the pid and the start it recorded (each absent when its file is absent) and how old the directory is. -/
structure Record where
  /-- The `pid` file's number, when the file exists. -/
  pid : Option Nat
  /-- The `start` file's number, when the file exists. -/
  start : Option Nat
  /-- Seconds since the directory was last modified. -/
  ageSeconds : Nat
  deriving Repr, DecidableEq

/-- What to do with a run record. -/
inductive Verdict
  /-- Another worker is making it right now: not dead, not yet running. -/
  | skip
  /-- The worker is running here: left alone. -/
  | leave
  /-- The worker is dead: reap its leftovers. -/
  | reap
  deriving Repr, DecidableEq

/-- The age under which a record with no pid file is left alone. It only covers the instant between a worker's directory being made and its pid file being written (a race on this host), never a model or a task. -/
def youngSeconds : Nat := 30

/-- The words of a character list, split on whitespace, in order. -/
def words : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | c :: cs, cur =>
    if c.isWhitespace then (if cur.isEmpty then words cs [] else cur.reverse :: words cs [])
    else words cs (c :: cur)

/-- A decimal number, with at least one digit and nothing else. -/
def natOf (l : List Char) : Option Nat :=
  if l.isEmpty then none
  else l.foldl (fun acc c => acc.bind (fun n => if '0' ≤ c ∧ c ≤ '9' then some (n * 10 + (c.toNat - 48)) else none)) (some 0)

/-- The stat text as characters: everything after the LAST `)` is read as fields, the first being the state and the 20th the start time. The text before it must hold a `(`. -/
def statOfChars (l : List Char) : Option Proc :=
  let rev := l.reverse
  let tailRev := rev.takeWhile (fun c => c != ')')
  match rev.drop tailRev.length with
  | [] => none
  | _ :: before =>
    if before.contains '(' then
      let fields := words tailRev.reverse []
      match fields[0]?, fields[19]? with
      | some st, some sv =>
        match st, natOf sv with
        | [c], some n => some { state := c, start := n }
        | _, _ => none
      | _, _ => none
    else none

/-- **The state and start time `/proc/<pid>/stat` says**, from its text; `none` when the text is not a stat line. -/
def statOf (text : String) : Option Proc := statOfChars text.toList

/-- Is the worker alive: the process exists, is not a zombie, and started when the record says. -/
def alive (start : Option Nat) (proc : Option Proc) : Bool :=
  match start, proc with
  | some s, some p => (p.state != 'Z') && p.start == s
  | _, _ => false

/-- **The decision**: a record with no pid file is `skip` while it is younger than `youngSeconds` and `reap` after; a record with a pid is `leave` exactly when `alive`, else `reap`. -/
def verdict (r : Record) (proc : Option Proc) : Verdict :=
  match r.pid with
  | none => if r.ageSeconds < youngSeconds then Verdict.skip else Verdict.reap
  | some _ => if alive r.start proc then Verdict.leave else Verdict.reap

/-- **A record with no pid younger than `youngSeconds` is skipped**, whatever the process table says. -/
theorem verdict_young_skip (r : Record) (proc : Option Proc) (h : r.pid = none) (ha : r.ageSeconds < youngSeconds) :
    verdict r proc = Verdict.skip := by
  unfold verdict; rw [h]; simp [ha]

/-- `verdict_young_skip`'s hypothesis can hold: a record with no pid, five seconds old, is skipped. -/
theorem verdict_young_skip_witness : verdict ⟨none, none, 5⟩ none = Verdict.skip := verdict_young_skip _ _ rfl (by decide)

/-- **A record with no pid that is not young is reaped** (the converse side of the threshold). -/
theorem verdict_old_reap (r : Record) (proc : Option Proc) (h : r.pid = none) (ha : youngSeconds ≤ r.ageSeconds) :
    verdict r proc = Verdict.reap := by
  unfold verdict; rw [h]; simp [Nat.not_lt.2 ha]

/-- `verdict_old_reap`'s hypothesis can hold: no pid, exactly thirty seconds old. -/
theorem verdict_old_reap_witness : verdict ⟨none, none, 30⟩ none = Verdict.reap := verdict_old_reap _ _ rfl (by decide)

/-- **A recorded pid whose process is not a zombie and has the recorded start is left alone**, at any age. -/
theorem verdict_alive_leave (r : Record) (n : Nat) (p : Proc) (hp : r.pid = some n) (hs : r.start = some p.start) (hz : p.state ≠ 'Z') :
    verdict r (some p) = Verdict.leave := by
  unfold verdict alive; rw [hp, hs]; simp [hz]

/-- `verdict_alive_leave`'s hypothesis can hold: a sleeping process of the recorded start is left alone. -/
theorem verdict_alive_leave_witness : verdict ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Verdict.leave :=
  verdict_alive_leave _ 7 ⟨'S', 99⟩ rfl rfl (by decide)

/-- **A zombie is dead**, whatever its start time. -/
theorem verdict_zombie_reap (r : Record) (n : Nat) (p : Proc) (hp : r.pid = some n) (hz : p.state = 'Z') :
    verdict r (some p) = Verdict.reap := by
  unfold verdict alive; rw [hp]; cases r.start <;> simp [hz]

/-- `verdict_zombie_reap`'s hypothesis can hold: a zombie with the recorded start is reaped. -/
theorem verdict_zombie_reap_witness : verdict ⟨some 7, some 99, 400⟩ (some ⟨'Z', 99⟩) = Verdict.reap :=
  verdict_zombie_reap _ 7 ⟨'Z', 99⟩ rfl rfl

/-- **A pid number reused by another process is dead**: the process there did not start when the record says (or the record has no start). -/
theorem verdict_start_mismatch_reap (r : Record) (n : Nat) (p : Proc) (hp : r.pid = some n) (hs : r.start ≠ some p.start) :
    verdict r (some p) = Verdict.reap := by
  unfold verdict alive; rw [hp]
  cases hst : r.start with
  | none => simp
  | some s =>
    have hne : p.start ≠ s := fun h => hs (by rw [hst, h])
    simp [hne]

/-- `verdict_start_mismatch_reap`'s hypothesis can hold: a live sleeping process with another start time is reaped. -/
theorem verdict_start_mismatch_reap_witness : verdict ⟨some 7, some 99, 0⟩ (some ⟨'S', 100⟩) = Verdict.reap :=
  verdict_start_mismatch_reap _ 7 ⟨'S', 100⟩ rfl (by decide)

/-- **A recorded pid with no stat file is dead.** -/
theorem verdict_no_proc_reap (r : Record) (n : Nat) (hp : r.pid = some n) : verdict r none = Verdict.reap := by
  unfold verdict alive; rw [hp]; cases r.start <;> simp

/-- `verdict_no_proc_reap`'s hypothesis can hold: a pid and a start but no process. -/
theorem verdict_no_proc_reap_witness : verdict ⟨some 7, some 99, 0⟩ none = Verdict.reap := verdict_no_proc_reap _ 7 rfl

/-- **The verdict is exactly one of the three.** -/
theorem verdict_total (r : Record) (proc : Option Proc) :
    (verdict r proc = Verdict.skip ∨ verdict r proc = Verdict.leave ∨ verdict r proc = Verdict.reap) ∧
    (verdict r proc = Verdict.skip → verdict r proc ≠ Verdict.leave ∧ verdict r proc ≠ Verdict.reap) ∧
    (verdict r proc = Verdict.leave → verdict r proc ≠ Verdict.reap) := by
  cases h : verdict r proc <;> simp

/-- **Skip means no pid and young.** -/
theorem verdict_skip_iff (r : Record) (proc : Option Proc) :
    verdict r proc = Verdict.skip ↔ r.pid = none ∧ r.ageSeconds < youngSeconds := by
  unfold verdict
  cases hp : r.pid with
  | none => by_cases h : r.ageSeconds < youngSeconds <;> simp [h]
  | some n => by_cases h : alive r.start proc = true <;> simp [h]

/-- **Leave means a pid and `alive`.** -/
theorem verdict_leave_iff (r : Record) (proc : Option Proc) :
    verdict r proc = Verdict.leave ↔ r.pid ≠ none ∧ alive r.start proc = true := by
  unfold verdict
  cases hp : r.pid with
  | none => by_cases h : r.ageSeconds < youngSeconds <;> simp [h]
  | some n => by_cases h : alive r.start proc = true <;> simp [h]

/-- `verdict_total`'s three cases are all met: one record of each kind. -/
theorem verdict_total_witness :
    verdict ⟨none, none, 1⟩ none = Verdict.skip ∧ verdict ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩) = Verdict.leave ∧
      verdict ⟨some 1, some 2, 1⟩ none = Verdict.reap := ⟨rfl, rfl, rfl⟩

/-- A stat line as the kernel writes it: the pid, the command name in parentheses, the state, eighteen more fields, the start time (field 22) and the rest. -/
def statText (name : String) (state : Char) (start : Nat) : String :=
  "4242 (" ++ name ++ ") " ++ String.singleton state ++ " 1 4242 4242 0 -1 4194304 100 0 0 0 1 2 0 0 20 0 1 0 " ++ toString start ++ " 1000 200 18446744073709551615\n"

/-- **A command name with spaces and `)` gives the right state and start**: every name of the family, including ones that look like the rest of a stat line, reads as the state and start put in. -/
theorem statOf_name_with_parens :
    ∀ name ∈ ["sleep", "a b", "x)y", "(((", ") (", "a) S 1 2 3", "w ) Z (q) 1 2", "(a (b) c)", "  ", ")"],
      statOf (statText name 'S' 12345) = some ⟨'S', 12345⟩ ∧ statOf (statText name 'Z' 7) = some ⟨'Z', 7⟩ := by
  decide

/-- `statOf_name_with_parens` reads a text that is not a stat line as nothing: the family is not vacuous. -/
theorem statOf_witness : statOf "no parens here" = none ∧ statOf "1 (a) S 1" = none ∧ statOf (statText "x" 'R' 1) ≠ none := by
  decide

/-! ## The orphan: a live worker whose lease the queue does not show as this host's -/

/-- A lease: the message id and the delivery number a claim won (what `claimed.json` of a run record says). -/
abbrev Lease := Nat × Nat

/-- What to do with a run record once the queue is consulted: the verdict's three, and `stop` (a live worker whose lease is not held by this host: TERM its process group, KILL after the grace, then clean up as for `reap`). -/
inductive Decision
  | skip
  | leave
  | reap
  | stop
  deriving Repr, DecidableEq

/-- Is the worker an orphan: the queue was READ (`held` is the leases this host holds, `some`) and the record's lease (`some`) is not among them. A snapshot that could not be read (`none`) or a record that names no lease is never evidence of an orphan. -/
def orphan (held : Option (List Lease)) (lease : Option Lease) : Bool :=
  match held, lease with
  | some hs, some l => !hs.contains l
  | _, _ => false

/-- **The decision**: `verdict`, except that a live worker (`leave`) that is an `orphan` is `stop`. -/
def step (held : Option (List Lease)) (lease : Option Lease) (r : Record) (proc : Option Proc) : Decision :=
  match verdict r proc with
  | Verdict.skip => Decision.skip
  | Verdict.reap => Decision.reap
  | Verdict.leave => if orphan held lease then Decision.stop else Decision.leave

/-- Does the decision need the queue at all: only for a live worker whose record names a lease (so a tick with nothing live reads nothing more). -/
def needsHeld (r : Record) (proc : Option Proc) (lease : Option Lease) : Bool :=
  verdict r proc == Verdict.leave && lease.isSome

/-- **An orphan is stopped**: a live worker whose lease is not among the leases this host holds. -/
theorem reattach_orphan_stops (r : Record) (proc : Option Proc) (hs : List Lease) (l : Lease)
    (hv : verdict r proc = Verdict.leave) (hl : l ∉ hs) : step (some hs) (some l) r proc = Decision.stop := by
  have ho : orphan (some hs) (some l) = true := by simp [orphan, hl]
  simp [step, hv, ho]

/-- `reattach_orphan_stops`'s hypothesis can hold: the item has an outcome (no lease held), another delivery is held, or another message is. -/
theorem reattach_orphan_stops_witness :
    step (some []) (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.stop ∧
    step (some [(9, 2)]) (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.stop ∧
    step (some [(8, 1)]) (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.stop :=
  ⟨reattach_orphan_stops _ _ _ _ rfl (by decide), reattach_orphan_stops _ _ _ _ rfl (by decide), reattach_orphan_stops _ _ _ _ rfl (by decide)⟩

/-- **A live worker whose lease this host holds is left alone**, exactly as `verdict` has it. -/
theorem reattach_held_left_alone (r : Record) (proc : Option Proc) (hs : List Lease) (l : Lease)
    (hv : verdict r proc = Verdict.leave) (hl : l ∈ hs) : step (some hs) (some l) r proc = Decision.leave := by
  have ho : orphan (some hs) (some l) = false := by simp [orphan, hl]
  simp [step, hv, ho]

/-- `reattach_held_left_alone`'s hypothesis can hold: the lease is among those held. -/
theorem reattach_held_left_alone_witness :
    step (some [(8, 3), (9, 1)]) (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.leave :=
  reattach_held_left_alone _ _ _ _ rfl (by decide)

/-- **An unreadable queue stops nothing**: with no snapshot (`none`), or a record that names no lease, no worker is stopped, whatever the process table says. -/
theorem reattach_unreadable_never_stops (lease : Option Lease) (r : Record) (proc : Option Proc) :
    step none lease r proc ≠ Decision.stop := by
  unfold step orphan
  cases verdict r proc <;> simp

theorem reattach_no_lease_never_stops (held : Option (List Lease)) (r : Record) (proc : Option Proc) :
    step held none r proc ≠ Decision.stop := by
  unfold step orphan
  cases verdict r proc <;> cases held <;> simp

/-- `reattach_unreadable_never_stops`'s hypotheses can hold: a live worker whose lease would be an orphan's, with the queue unread, is left alone. -/
theorem reattach_unreadable_witness :
    step none (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.leave ∧
    step (some []) none ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.leave := ⟨rfl, rfl⟩

/-- **Stop means a live worker and an orphan**, and the converse. -/
theorem reattach_stop_iff (held : Option (List Lease)) (lease : Option Lease) (r : Record) (proc : Option Proc) :
    step held lease r proc = Decision.stop ↔ verdict r proc = Verdict.leave ∧ orphan held lease = true := by
  unfold step
  cases hv : verdict r proc <;> by_cases h : orphan held lease = true <;> simp [h]

/-- **Only a live worker is stopped**: a skipped record and a dead worker are never `stop`. -/
theorem reattach_stop_live (held : Option (List Lease)) (lease : Option Lease) (r : Record) (proc : Option Proc)
    (h : step held lease r proc = Decision.stop) : verdict r proc = Verdict.leave :=
  ((reattach_stop_iff held lease r proc).1 h).1

/-- `reattach_stop_live`'s hypothesis can hold: a stopped record is a live worker (`Verdict.leave`). -/
theorem reattach_stop_live_witness :
    step (some []) (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Decision.stop ∧
    verdict ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) = Verdict.leave :=
  ⟨rfl, reattach_stop_live (some []) (some (9, 1)) ⟨some 7, some 99, 0⟩ (some ⟨'S', 99⟩) rfl⟩

/-- **The decision is exactly one of four**, and agrees with `verdict` except that a live worker may be stopped. -/
theorem reattach_total (held : Option (List Lease)) (lease : Option Lease) (r : Record) (proc : Option Proc) :
    (step held lease r proc = Decision.skip ∨ step held lease r proc = Decision.leave ∨ step held lease r proc = Decision.reap ∨ step held lease r proc = Decision.stop) ∧
    (step held lease r proc = Decision.skip ↔ verdict r proc = Verdict.skip) ∧
    (step held lease r proc = Decision.reap ↔ verdict r proc = Verdict.reap) ∧
    ((step held lease r proc = Decision.leave ∨ step held lease r proc = Decision.stop) ↔ verdict r proc = Verdict.leave) := by
  unfold step
  cases hv : verdict r proc <;> by_cases h : orphan held lease = true <;> simp [h]

/-- `reattach_total`'s four cases are all met: one record of each. -/
theorem reattach_total_witness :
    step (some []) (some (9, 1)) ⟨none, none, 1⟩ none = Decision.skip ∧
    step (some [(9, 1)]) (some (9, 1)) ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩) = Decision.leave ∧
    step (some []) (some (9, 1)) ⟨some 1, some 2, 1⟩ none = Decision.reap ∧
    step (some []) (some (9, 1)) ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩) = Decision.stop := ⟨rfl, rfl, rfl, rfl⟩

/-- **The queue is read only when it can matter**: when `needsHeld` is false, no snapshot makes the decision `stop`. -/
theorem needsHeld_false_not_stop (r : Record) (proc : Option Proc) (lease : Option Lease) (h : needsHeld r proc lease = false)
    (held : Option (List Lease)) : step held lease r proc ≠ Decision.stop := by
  intro hs
  have hv := reattach_stop_live held lease r proc hs
  have ho := ((reattach_stop_iff held lease r proc).1 hs).2
  cases lease with
  | none => cases held <;> simp [orphan] at ho
  | some l => simp [needsHeld, hv] at h

/-- `needsHeld_false_not_stop`'s hypothesis can hold (a dead worker), and a live worker with a lease does need the queue. -/
theorem needsHeld_witness :
    needsHeld ⟨some 1, some 2, 1⟩ none (some (9, 1)) = false ∧ needsHeld ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩) (some (9, 1)) = true := ⟨rfl, rfl⟩

/-- What the decision counts as for the host's reserve (`DispatchHostRead.liveCount`): a stopped worker is gone, so it counts as dead. -/
def countAs : Decision → Verdict
  | .skip => Verdict.skip
  | .leave => Verdict.leave
  | .reap => Verdict.reap
  | .stop => Verdict.reap

theorem countAs_stop : countAs Decision.stop = Verdict.reap := rfl

/-- Without an orphan the decision counts as its verdict. -/
theorem countAs_step_of_not_stop (held : Option (List Lease)) (lease : Option Lease) (r : Record) (proc : Option Proc)
    (h : step held lease r proc ≠ Decision.stop) : countAs (step held lease r proc) = verdict r proc := by
  unfold step at h ⊢
  cases hv : verdict r proc <;> simp_all [countAs]

/-- `countAs_step_of_not_stop`'s hypothesis can hold: for `skip`, `leave`, and `reap`, `countAs` matches `verdict`. -/
theorem countAs_step_of_not_stop_witness :
    (step (some []) (some (9, 1)) ⟨none, none, 1⟩ none ≠ Decision.stop ∧
      countAs (step (some []) (some (9, 1)) ⟨none, none, 1⟩ none) = verdict ⟨none, none, 1⟩ none) ∧
    (step (some [(9, 1)]) (some (9, 1)) ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩) ≠ Decision.stop ∧
      countAs (step (some [(9, 1)]) (some (9, 1)) ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩)) =
        verdict ⟨some 1, some 2, 1⟩ (some ⟨'R', 2⟩)) ∧
    (step (some []) (some (9, 1)) ⟨some 1, some 2, 1⟩ none ≠ Decision.stop ∧
      countAs (step (some []) (some (9, 1)) ⟨some 1, some 2, 1⟩ none) = verdict ⟨some 1, some 2, 1⟩ none) :=
  ⟨⟨by decide, countAs_step_of_not_stop _ _ _ _ (by decide)⟩,
   ⟨by decide, countAs_step_of_not_stop _ _ _ _ (by decide)⟩,
   ⟨by decide, countAs_step_of_not_stop _ _ _ _ (by decide)⟩⟩

end LungSpec.Reattach

end
