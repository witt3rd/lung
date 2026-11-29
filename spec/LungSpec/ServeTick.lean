import LeanJson.Compat
import LungSpec.ServeRun
/-! # LungSpec.ServeTick: what the tick of `lung-serve` decides, as small pure functions (decision 0043, slice 5, second pass)

`Lung.ServeMain.reattach` and `Lung.ServeMain.serve` are interpreters: they read files, call the tick and the supervisor, write files. What was still decided inside them is here, as total functions of typed data, so that
each interpreter step is an effect whose next move this module computes (and which the interpreter reads as an `Option`, never by branching on a spec type):

* **Reading JSON** (`parseJson`): a text that is not JSON is `none`, never `null` and never an empty object (the interpreter's two refusals, the profile and the claim line, each say their own line).
* **What a re-attach does** (`sayOf`, `callOf`, `stepsOf`): the `Action` of one run record as the line to say and the call to run, each an `Option`: `nothing` does neither, `leave` says and runs nothing, `reap` says and runs its call.
* **The record gate** (`alreadySay`): the line to say when the claimed id has a record here already (then the tick ends, exit 0), `none` when the run goes on.

Proved, each beside a non-vacuity witness: `parseJson_none_of_not_json` (a text that is not JSON is `none`), `parseJson_some_of_json`, `sayOf_nothing`, `sayOf_leave`, `sayOf_reap`, `callOf_leave_none`, `callOf_some_iff` (a call is made exactly when the action is a reap, and it is the reap's own call),
`stepsOf_reap_ids` (a reap of `reattachAction` names the id and the profile), `alreadySay_some_iff` (a line exactly when a record exists, and it is the `alreadyLine` of the id).

Not moved: the `if`s that only sequence effects (a directory that is absent, an entry that is not a directory); they decide nothing about the data. -/
namespace LungSpec.ServeTick
open LeanJson.Compat
open LungSpec.ServeRun

/-! ## Reading JSON -/

/-- A text as JSON; `none` when it is not (the caller says which file it was). -/
def parseJson (s : String) : Option Json := (Json.parse s).toOption

theorem parseJson_none_of_not_json (s : String) (e : String) (h : Json.parse s = .error e) : parseJson s = none := by
  simp [parseJson, h, Except.toOption]

theorem parseJson_some_of_json (s : String) (j : Json) (h : Json.parse s = .ok j) : parseJson s = some j := by
  simp [parseJson, h, Except.toOption]

/-- Non-vacuity (`Json.parse` is a compiled parser the kernel does not unfold, so the witnesses are on the reading itself): an error is `none`, a value is `some`. -/
example : (Except.error "x" : Except String Json).toOption = none := rfl
example : (Except.ok Json.null : Except String Json).toOption = some Json.null := rfl

/-! ## What a re-attach does -/

/-- The line an action says (none for an action that stays silent). -/
def sayOf : Action → Option String
  | .nothing => none
  | .leave msg => some msg
  | .reap msg _ => some msg
  | .stop msg _ => some msg

/-- The call an action runs (only a reap runs one). -/
def callOf : Action → Option ReapCall
  | .reap _ call => some call
  | _ => none

/-- The call an orphan's stop is followed by (the same reap of its leftovers, once the worker's group is gone); no other action stops anything. -/
def afterStopOf : Action → Option ReapCall
  | .stop _ call => some call
  | _ => none

theorem sayOf_stop (m : String) (c : ReapCall) : sayOf (.stop m c) = some m := rfl

theorem callOf_stop_none (m : String) (c : ReapCall) : callOf (.stop m c) = none := rfl

theorem afterStopOf_iff (a : Action) (c : ReapCall) : afterStopOf a = some c ↔ ∃ m, a = .stop m c := by
  cases a <;> simp [afterStopOf]

theorem afterStopOf_reap_none (m : String) (c : ReapCall) : afterStopOf (.reap m c) = none := rfl

/-- Both at once: what to say, what to run. -/
def stepsOf (a : Action) : Option String × Option ReapCall := (sayOf a, callOf a)

theorem sayOf_nothing : sayOf .nothing = none := rfl

theorem sayOf_leave (m : String) : sayOf (.leave m) = some m := rfl

theorem sayOf_reap (m : String) (c : ReapCall) : sayOf (.reap m c) = some m := rfl

theorem callOf_leave_none (m : String) : callOf (.leave m) = none := rfl

theorem callOf_some_iff (a : Action) (c : ReapCall) : callOf a = some c ↔ ∃ m, a = .reap m c := by
  cases a <;> simp [callOf]

/-- A reap of a record names the id it reaps and the profile it was handed, and is the one thing that runs a call. -/
theorem stepsOf_reap_ids (id pp : String) (pid : Option Nat) (c : ReapCall) (m : Option String)
    (h : stepsOf (actionOf id pp pid .reap) = (m, some c)) : c = reapCall id pp := by
  simp [stepsOf, actionOf, callOf, sayOf] at h
  exact h.2.symm

example : stepsOf .nothing = (none, none) := rfl
example : stepsOf (.leave "x") = (some "x", none) := rfl
example : stepsOf (actionOf "d1" "/p.json" none .reap) = (some (reapLine "d1"), some (reapCall "d1" "/p.json")) := rfl
example : callOf (actionOf "l1" "/p.json" (some 5) .leave) = none := rfl

/-! ## The record gate -/

/-- The line said when the claimed id has a record here already (the tick then ends); `none` when the run goes on. -/
def alreadySay (id : String) (recordExists : Bool) : Option String :=
  match gateRecord recordExists with
  | .already => some (alreadyLine id)
  | .run => none

theorem alreadySay_some_iff (id : String) (b : Bool) (l : String) : alreadySay id b = some l ↔ b = true ∧ l = alreadyLine id := by
  cases b <;> simp [alreadySay, gateRecord]
  exact eq_comm

example : alreadySay "i9" true = some "i9 has a run record here already; its lease will lapse" := rfl
example : alreadySay "i9" false = none := rfl

end LungSpec.ServeTick
