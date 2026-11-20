import LungSpec.Reattach
import LungSpec.ServePlan
/-! # LungSpec.ScopeSweep: the scopes of the pool slice that no run record claims (decision 0051, amended 2026-11-19)

A worker runs in its own systemd scope under the pool slice (`scope_slice`), named by its starter (`ServePlan.scopeUnitOf`) and recorded in its run directory (`scope`). Reaping a worker's PROCESS GROUP leaves what `lake` and `lean` started in sessions of their own
(MEASURED 2026-11-19: three or four `lean` of 4 GB each, for 30 to 300 minutes, after the worker was reported stopped), so the reaper stops the SCOPE (`ServeReattach.Entry.stopScope`). This module is the second half: the SWEEP, for an orphan whose run directory was already cleaned.

* **What systemd says** (`parseShow`): the text of `systemctl --user show '*.scope' --timestamp=unix -p Id -p Slice -p ActiveState -p ActiveEnterTimestamp`, a format systemd defines (`Key=value` lines, a blank line between units, a timestamp as `@SECONDS`); read as a grammar, never as prose. A unit that lacks a field, or whose time is not `@N`, has no age and is never swept.
* **The plan** (`plan`): from the host profile's `scope_slice` and `orphan_scope_grace_s` (DATA: no default number of ours), the clock, the units the run records claim and the units listed. Without the grace the sweep is OFF and says so (`refusal`); without a slice there are no scopes to sweep and it says nothing. With both, it stops exactly the active scopes of that slice, named by this program (`ours`), older than the grace and claimed by no run record.
* **Doing it** (`stopArgs`, `stopOk`, `listArgs`, `listText`): `systemctl --user stop UNIT`; exit 5 (the unit is not loaded) is success, so a stop is idempotent; a listing that failed is read as empty (fail closed: nothing is stopped on a listing that could not be read).

Proved, each beside a non-vacuity witness: `plan_stops_iff` (a unit is stopped exactly when a listed scope is active, in the slice, ours, claimed by no record and older than the grace), `entries_stops`, `entries_off_no_stop`, `plan_never_claimed` (a claimed scope is never stopped), `plan_young_kept`, `plan_other_slice_kept`, `plan_unaged_kept`, `plan_foreign_kept`, `plan_off_without_grace` (the typed refusal, no stop), `plan_off_without_slice`, `plan_nodup` (each unit once), `wantsList_iff` (the listing is read only when the sweep can act), `stopOk_not_loaded`, `listText_failed`, `stopSay_witness`, `parseShow_witness` (a real listing of three units).

Not proved: that `systemctl` prints this format and stops a unit (the process-boundary test `scripts/test_serve.sh` runs a fake one; the first real roll-out reads the real one). -/
namespace LungSpec.ScopeSweep

/-- One scope as systemd lists it: its name, its slice, whether it is active and when it became so (seconds since the epoch; `none` when systemd gave no readable time). -/
structure Scope where
  unit : String
  slice : String
  active : Bool
  since : Option Nat
  deriving Repr, DecidableEq

/-- The properties asked for, in the order `listArgs` names them. -/
structure Partial where
  id : Option String := none
  slice : Option String := none
  state : Option String := none
  since : Option Nat := none

/-- The lines of a text (the last may be empty), as characters. -/
def linesOf : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: cs, cur => if c == '\n' then cur.reverse :: linesOf cs [] else linesOf cs (c :: cur)

/-- A line split at its first `=`. -/
def splitEq : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | c :: cs, acc => if c == '=' then some (acc.reverse, cs) else splitEq cs (c :: acc)

/-- The time of `ActiveEnterTimestamp` under `--timestamp=unix`: `@` and the seconds. -/
def sinceOf (v : List Char) : Option Nat :=
  match v with
  | '@' :: ds => Reattach.natOf ds
  | _ => none

/-- A property line read into the partial unit. -/
def Partial.set (p : Partial) (k v : List Char) : Partial :=
  if k == "Id".toList then { p with id := some (String.ofList v) }
  else if k == "Slice".toList then { p with slice := some (String.ofList v) }
  else if k == "ActiveState".toList then { p with state := some (String.ofList v) }
  else if k == "ActiveEnterTimestamp".toList then { p with since := sinceOf v }
  else p

/-- A unit that has a name, a slice and a state. -/
def Partial.done (p : Partial) : List Scope :=
  match p.id, p.slice, p.state with
  | some i, some s, some st => [{ unit := i, slice := s, active := st == "active", since := p.since }]
  | _, _, _ => []

/-- The units of the lines: a blank line ends one. -/
def parseLines : List (List Char) → Partial → List Scope
  | [], p => p.done
  | l :: ls, p =>
    if l.isEmpty then p.done ++ parseLines ls {}
    else match splitEq l [] with
      | some (k, v) => parseLines ls (p.set k v)
      | none => parseLines ls p

/-- **The scopes systemd lists**, from the text of `systemctl show`. -/
def parseShow (text : String) : List Scope := parseLines (linesOf text.toList []) {}

/-- The `systemctl` arguments that list the scopes with what the sweep needs. -/
def listArgs : Array String := #["--user", "show", "*.scope", "--timestamp=unix", "-p", "Id", "-p", "Slice", "-p", "ActiveState", "-p", "ActiveEnterTimestamp"]

/-- The text to parse: the listing's output when `systemctl` succeeded, nothing when it failed (no stop on a listing that could not be read). -/
def listText (code : UInt32) (out : String) : String := if code == 0 then out else ""

theorem listText_failed (code : UInt32) (out : String) (h : code ≠ 0) : parseShow (listText code out) = [] := by
  have : (code == 0) = false := by simpa using h
  simp [listText, this, parseShow, linesOf, parseLines, Partial.done]

theorem listText_failed_witness : parseShow (listText 1 "Id=lung-a-1-1.scope\nSlice=s\nActiveState=active\nActiveEnterTimestamp=@5\n") = [] := listText_failed _ _ (by decide)

/-- A scope this program started: `lung-` and `.scope` around the name `ServePlan.scopeUnitOf` gives. (A worker started before scopes were named is not ours to sweep: its name is systemd's own and its run record cannot claim it.) -/
def ours (u : String) : Bool := "lung-".toList.isPrefixOf u.toList && ".scope".toList.isSuffixOf u.toList

/-- Is the scope to be stopped: active, in the slice, ours, claimed by no run record, and active for longer than the grace. -/
def eligible (slice : String) (grace now : Nat) (claimed : List String) (s : Scope) : Bool :=
  s.active && s.slice == slice && ours s.unit && !claimed.contains s.unit &&
    (match s.since with | some t => decide (grace < now - t) | none => false)

/-- The sweep: off (with the line saying why, when there is something to say) or the units to stop. -/
inductive Sweep
  | off (why : Option String)
  | stop (units : List String)
  deriving Repr, DecidableEq

/-- The line said when the slice is named but the grace is not: no number is a default. -/
def refusal : String := "sweep of unclaimed scopes is off: the host profile has no `orphan_scope_grace_s`"

/-- Is the listing needed at all: only when both the slice and the grace are named (`some ()`). -/
def wantsList (slice : Option String) (grace : Option Nat) : Option Unit := if slice.isSome && grace.isSome then some () else none

/-- **The sweep's plan**. -/
def plan (slice : Option String) (grace : Option Nat) (now : Nat) (claimed : List String) (scopes : List Scope) : Sweep :=
  match slice, grace with
  | some s, some g => .stop ((scopes.filter (eligible s g now claimed)).map (·.unit))
  | some _, none => .off (some refusal)
  | none, _ => .off none

theorem wantsList_iff (slice : Option String) (grace : Option Nat) : wantsList slice grace = some () ↔ slice.isSome ∧ grace.isSome := by
  unfold wantsList
  by_cases h : (slice.isSome && grace.isSome) = true <;> simp_all

theorem wantsList_witness : wantsList (some "s") (some 1) = some () ∧ wantsList (some "s") none = none ∧ wantsList none (some 1) = none := by decide

/-- **A unit is stopped exactly when** a listed scope of that name is active, in the slice, ours, claimed by no run record and older than the grace. -/
theorem plan_stops_iff (s : String) (g now : Nat) (claimed : List String) (scopes : List Scope) (u : String) :
    u ∈ (match plan (some s) (some g) now claimed scopes with | .stop us => us | .off _ => []) ↔
      ∃ x ∈ scopes, x.unit = u ∧ eligible s g now claimed x = true := by
  simp [plan, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, he⟩, rfl⟩; exact ⟨x, hx, rfl, he⟩
  · rintro ⟨x, hx, rfl, he⟩; exact ⟨x, ⟨hx, he⟩, rfl⟩

/-- Sample scopes: an old one, a young one, one of another slice, one with no readable time, one not ours. -/
def oldScope : Scope := { unit := "lung-a-1-1.scope", slice := "p.slice", active := true, since := some 100 }
def youngScope : Scope := { oldScope with unit := "lung-b-2-1.scope", since := some 990 }
def otherScope : Scope := { oldScope with unit := "lung-c-3-1.scope", slice := "other.slice" }
def unagedScope : Scope := { oldScope with unit := "lung-d-4-1.scope", since := none }
def foreignScope : Scope := { oldScope with unit := "run-u1.scope" }

/-- **A claimed scope is never stopped**, whatever its age. -/
theorem plan_never_claimed (s : String) (g now : Nat) (claimed : List String) (scopes : List Scope) (u : String) (h : u ∈ claimed) :
    u ∉ (match plan (some s) (some g) now claimed scopes with | .stop us => us | .off _ => []) := by
  intro hm
  obtain ⟨x, _, hx, he⟩ := (plan_stops_iff s g now claimed scopes u).1 hm
  simp [eligible, hx, h] at he

theorem plan_claimed_witness : plan (some "p.slice") (some 60) 1000 ["lung-a-1-1.scope"] [oldScope] = .stop [] ∧ plan (some "p.slice") (some 60) 1000 [] [oldScope] = .stop ["lung-a-1-1.scope"] := by decide

/-- **A young scope is kept**: one active for no longer than the grace is not stopped. -/
theorem plan_young_kept (s : String) (g now : Nat) (claimed : List String) (x : Scope) (t : Nat) (h : x.since = some t) (hy : now - t ≤ g) :
    eligible s g now claimed x = false := by
  simp [eligible, h, Nat.not_lt.2 hy]

theorem plan_young_witness : plan (some "p.slice") (some 60) 1000 [] [youngScope] = .stop [] := by decide

/-- **A scope of another slice is kept.** -/
theorem plan_other_slice_kept (s : String) (g now : Nat) (claimed : List String) (x : Scope) (h : x.slice ≠ s) :
    eligible s g now claimed x = false := by
  simp [eligible, h]

theorem plan_other_slice_witness : plan (some "p.slice") (some 60) 1000 [] [otherScope] = .stop [] := by decide

/-- **A scope with no readable time has no age and is kept.** -/
theorem plan_unaged_kept (s : String) (g now : Nat) (claimed : List String) (x : Scope) (h : x.since = none) :
    eligible s g now claimed x = false := by
  simp [eligible, h]

theorem plan_unaged_witness : plan (some "p.slice") (some 60) 1000 [] [unagedScope] = .stop [] := by decide

/-- **A scope this program did not name is kept** (`foreignScope`: systemd's own name, never claimable by a record). -/
theorem plan_foreign_kept (s : String) (g now : Nat) (claimed : List String) (x : Scope) (h : ours x.unit = false) :
    eligible s g now claimed x = false := by
  simp [eligible, h]

theorem plan_foreign_witness : plan (some "p.slice") (some 60) 1000 [] [foreignScope] = .stop [] := by decide

/-- **Without `orphan_scope_grace_s` the sweep is off and says so**: the typed refusal, and no stop, whatever is listed. -/
theorem plan_off_without_grace (s : String) (now : Nat) (claimed : List String) (scopes : List Scope) :
    plan (some s) none now claimed scopes = .off (some refusal) := rfl

/-- **Without a slice there is nothing to sweep**: off, and silent. -/
theorem plan_off_without_slice (g : Option Nat) (now : Nat) (claimed : List String) (scopes : List Scope) :
    plan none g now claimed scopes = .off none := rfl

theorem plan_off_witness : plan (some "p.slice") none 1000 [] [oldScope] = .off (some refusal) ∧ plan none (some 60) 1000 [] [oldScope] = .off none := ⟨rfl, rfl⟩

/-- **Each unit is stopped once**, when the listing names each unit once. -/
theorem plan_nodup (s : String) (g now : Nat) (claimed : List String) (scopes : List Scope) (h : (scopes.map (·.unit)).Nodup) :
    (match plan (some s) (some g) now claimed scopes with | .stop us => us | .off _ => []).Nodup := by
  simp only [plan]
  exact (h.sublist ((List.filter_sublist).map _))

theorem plan_nodup_witness : plan (some "p.slice") (some 60) 1000 [] [oldScope, { oldScope with unit := "lung-e-5-1.scope" }] = .stop ["lung-a-1-1.scope", "lung-e-5-1.scope"] := by decide

/-- The `systemctl` arguments that stop a unit. -/
def stopArgs (u : String) : Array String := #["--user", "stop", u]

/-- Is the stop done: the exit code is 0, or 5 (systemd's "unit not loaded": it is gone already, so the stop is idempotent). -/
def stopOk (code : UInt32) : Bool := code == 0 || code == 5

theorem stopOk_not_loaded : stopOk 5 = true ∧ stopOk 0 = true ∧ stopOk 1 = false := by decide

/-- The line said when a stop did not end well (the tick goes on: the next tick stops it again). -/
def stopFailedLine (u : String) (code : UInt32) : String := s!"systemctl stop {u} failed ({code})"

/-- The line said before the sweep stops a scope. -/
def sweepLine (u : String) : String := s!"sweep: scope {u} is claimed by no run record here and has outlived the grace: stopping it"

/-- One thing the sweep does, in this order: say a line, stop a scope. -/
structure Entry where
  say : Option String
  stop : Option String
  deriving Repr, DecidableEq

/-- **What the interpreter performs**: the plan as entries (the refusal said once when the sweep is off, each stop said then done). `scopes` is the listing (`none`: it was not asked for). -/
def entries (slice : Option String) (grace : Option Nat) (now : Nat) (claimed : List String) (scopes : Option (List Scope)) : List Entry :=
  match plan slice grace now claimed (scopes.getD []) with
  | .off why => why.toList.map fun w => { say := some w, stop := none }
  | .stop us => us.map fun u => { say := some (sweepLine u), stop := some u }

/-- The units the entries stop are the plan's. -/
theorem entries_stops (s : String) (g now : Nat) (claimed : List String) (scopes : List Scope) :
    (entries (some s) (some g) now claimed (some scopes)).filterMap (·.stop) = (scopes.filter (eligible s g now claimed)).map (·.unit) := by
  simp [entries, plan, List.filterMap_map, Function.comp_def]

theorem entries_witness :
    entries (some "p.slice") (some 60) 1000 [] (some [oldScope, youngScope]) = [{ say := some (sweepLine "lung-a-1-1.scope"), stop := some "lung-a-1-1.scope" }] ∧
    entries (some "p.slice") none 1000 [] none = [{ say := some refusal, stop := none }] ∧ entries none none 1000 [] none = [] := by decide

/-- **A sweep that is off stops nothing.** -/
theorem entries_off_no_stop (slice : Option String) (now : Nat) (claimed : List String) (scopes : Option (List Scope)) (e : Entry)
    (h : e ∈ entries slice none now claimed scopes) : e.stop = none := by
  cases slice <;> simp [entries, plan] at h <;> (try subst h) <;> rfl

/-- What a stop says: nothing when it is done, the failure otherwise. -/
def stopSay (u : String) (code : UInt32) : Option String := if stopOk code then none else some (stopFailedLine u code)

theorem stopSay_witness : stopSay "u" 5 = none ∧ stopSay "u" 0 = none ∧ stopSay "u" 1 = some "systemctl stop u failed (1)" := by decide +kernel

/-- A real listing, as `systemctl show` prints it for three units. -/
def sampleListing : String :=
  "Id=lung-a-1-1.scope\nSlice=p.slice\nActiveState=active\nActiveEnterTimestamp=@100\n\nId=run-u1.scope\nSlice=app.slice\nActiveState=active\nActiveEnterTimestamp=@5\n\nId=lung-b-2-1.scope\nSlice=p.slice\nActiveState=inactive\nActiveEnterTimestamp=\n"

theorem parseShow_witness : parseShow sampleListing =
    [{ unit := "lung-a-1-1.scope", slice := "p.slice", active := true, since := some 100 },
     { unit := "run-u1.scope", slice := "app.slice", active := true, since := some 5 },
     { unit := "lung-b-2-1.scope", slice := "p.slice", active := false, since := none }] := by decide +kernel

end LungSpec.ScopeSweep
