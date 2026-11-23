/-! # The guard in front of a verb call (decision 0007: the arguments and the guard leave the handler)

A model calls a verb by name with a JSON object. `Chief.call` and `Fleet.call` each decided, in I/O code, what that meant: which JSON values count
as a number, whether the call is a repeat of a read-only call, which verbs refuse a missing subject, which names are verbs at all. This module is
the part they share, generic in the **verb table** (`VerbSpec`): the list of verbs a role has, each with the description and arguments the model is
shown. One table drives both the tool schema the model reads and the guard that admits its calls, so they cannot drift apart:

* **The table is the schema** (`guard_unknown`, `guard_known`): a name that is in the table is admitted to its verb, and every other name is refused as
  unknown; the handler builds the model's tool list from the same table.
* **A subject is required where the schema says so** (`guard_needs_subject`, `guard_subject_ok`): a verb whose `required` list names the subject
  argument (`issue` for the chief, `task` for the steward) is refused, naming the argument, exactly when the call lacks it. Before, a name pattern
  (`endsWith "_ask"`, ...) decided this, so a verb added to the schema without the right suffix silently skipped the check.
* **The doom-loop guard** (`repeated`, `guard_repeated`, `guard_repeat_only_read_only`): a read-only call is refused when the same key was already
  answered and no state-changing call has been admitted since (`repeated`), never a verb that changes state; no numeric limit.
* **Arguments** (`natOf`, `strOf`): a number is a JSON number or a string of digits (models send either), a text is a JSON string, anything else reads
  as absent (`natOf_none`, `strOf_other`).

What is **not** proved: that the JSON the handler turned into an `ArgVal` is what the model wrote (the handler reads the value's shape and nothing else);
that a description tells the model the truth. `impl/Lung/ChiefCallsCheck.lean` pins the table byte for byte against the tool list the handler built before. -/

namespace LungSpec.Refusal

/-- A verb called without an argument it needs. -/
def needsArg (verb arg : String) : String := "[tool error: " ++ verb ++ " needs `" ++ arg ++ "`]"
/-- The doom-loop guard's refusal (the same read-only call already ran and nothing changed since). -/
def repeatRefused : String := "[refused: that exact call already ran and nothing has changed since; wait for a change, or answer]"
/-- Arguments that are not JSON. -/
def badArgs : String := "[tool error: the arguments are not valid JSON]"
/-- A verb name the handler does not have. -/
def unknownVerb (name : String) : String := "[tool error: unknown verb " ++ name ++ "]"

end LungSpec.Refusal

namespace LungSpec.CallGuard
open LungSpec

/-- One verb of a role's table: its name, the description and arguments the model is shown, the arguments the schema requires, and whether it
only reads (listing and showing are guarded against being repeated; a verb that changes something is not). -/
structure VerbSpec where
  name     : String
  desc     : String
  props    : List (String × String) := []
  required : List String := []
  readOnly : Bool := false

/-- What the handler saw of one argument's JSON value. -/
inductive ArgVal
  | num (text : String)   -- a JSON number, as Lean prints it
  | str (text : String)
  | other                 -- an array, an object, a boolean, null
  | missing

/-- The arguments of a call: the value of each key. -/
abbrev Args := String → ArgVal

/-- A number, given as a number or as a string of digits (models send either). -/
def natOf : ArgVal → Option Nat
  | .num t => t.toNat?
  | .str t => t.trimAscii.toString.toNat?
  | .other | .missing => none

/-- A text argument: the string, or `""` when it is absent or not a string. -/
def strOf : ArgVal → String
  | .str t => t
  | .num _ | .other | .missing => ""

theorem natOf_none (v : ArgVal) (h : natOf v = none) : (∀ t, v = .num t → t.toNat? = none) ∧ (∀ t, v = .str t → t.trimAscii.toString.toNat? = none) := by
  cases v <;> simp_all [natOf]

theorem strOf_other (v : ArgVal) (h : ∀ t, v ≠ .str t) : strOf v = "" := by
  cases v <;> simp_all [strOf]

/-- The key of a call in the history of calls. -/
def key (name args : String) : String := name ++ "|" ++ args

/-- **The doom-loop predicate (`repeated`)**: a read-only call is repeated iff the same key was already answered
(`seen` holds it since the last state-changing call: a state-changing call resets the read-only history to `[]`).
No numeric limit: code decides from typed history alone. -/
def repeated (seen : List String) (name args : String) : Bool := seen.contains (key name args)

/-- Recording a read-only call makes it `repeated`. -/
theorem repeated_record (seen : List String) (name args : String) :
    repeated (key name args :: seen) name args = true := by
  simp [repeated]

/-- Recording another call leaves `repeated` unchanged. -/
theorem repeated_record_other (seen : List String) (name args n2 a2 : String) (h : key n2 a2 ≠ key name args) :
    repeated (key n2 a2 :: seen) name args = repeated seen name args := by
  simp [repeated, h.symm]

/-- A state-changing call resets the read-only history, so no call is `repeated` after it. -/
theorem repeated_after_change (name args : String) : repeated [] name args = false := rfl

/-- Non-vacuity witness: a read-only call answered once is `repeated` until a state-changing call clears `seen`. -/
example : repeated [key "list_tasks" "{}"] "list_tasks" "{}" = true ∧ repeated [] "list_tasks" "{}" = false := by decide

/-- Why a call is not admitted. -/
inductive Refused
  | badArgs
  | repeated
  | needsArg (verb arg : String)
  | unknown (name : String)

/-- The words the model reads for a refusal. -/
def Refused.text : Refused → String
  | .badArgs => Refusal.badArgs
  | .repeated => Refusal.repeatRefused
  | .needsArg v a => Refusal.needsArg v a
  | .unknown n => Refusal.unknownVerb n

/-- Does the table name this verb? -/
def lookup (table : List VerbSpec) (name : String) : Option VerbSpec := table.find? (·.name == name)

/-- **The guard.** `args` is `none` when the arguments are not a JSON object; `subject` is the argument that names what a verb is about; `rep` is whether this exact call was already answered since the last state-changing call (`repeated`). -/
def guard (table : List VerbSpec) (subject : String) (name : String) (args : Option Args) (rep : Bool) : Option Refused :=
  match args with
  | none => some .badArgs
  | some a =>
    match lookup table name with
    | none => some (.unknown name)
    | some v =>
      if v.readOnly && rep then some .repeated
      else if v.required.contains subject && (natOf (a subject)).isNone then some (.needsArg name subject)
      else none

theorem guard_bad_args (table : List VerbSpec) (subject name : String) (rep : Bool) : guard table subject name none rep = some .badArgs := rfl

/-- **A name the table does not have is refused as unknown** (whatever else is true of the call). -/
theorem guard_unknown (table : List VerbSpec) (subject name : String) (a : Args) (rep : Bool) (h : lookup table name = none) :
    guard table subject name (some a) rep = some (.unknown name) := by
  simp [guard, h]

/-- **A name the table has is never refused as unknown**: the table is the set of verbs the guard admits. -/
theorem guard_known (table : List VerbSpec) (subject name : String) (a : Args) (rep : Bool) (v : VerbSpec) (h : lookup table name = some v)
    (r : Refused) (hr : guard table subject name (some a) rep = some r) : ∀ n, r ≠ .unknown n := by
  intro n hn
  subst hn
  simp only [guard, h] at hr
  split at hr <;> try split at hr
  all_goals simp at hr

/-- **A verb whose schema requires the subject is refused, naming it, when the call lacks it** (unless it is the doom-loop's to refuse first). -/
theorem guard_needs_subject (table : List VerbSpec) (subject name : String) (a : Args) (rep : Bool) (v : VerbSpec) (h : lookup table name = some v)
    (hreq : v.required.contains subject = true) (hmiss : natOf (a subject) = none) (hnr : ¬ (v.readOnly = true ∧ rep = true)) :
    guard table subject name (some a) rep = some (.needsArg name subject) := by
  simp only [guard, h, hmiss, hreq]
  have : (v.readOnly && rep) = false := by
    cases hr : v.readOnly <;> cases hrep : rep <;> simp_all
  simp [this]

/-- …and the guard asks for the subject of no other verb, and for nothing else about it. -/
theorem guard_subject_ok (table : List VerbSpec) (subject name : String) (a : Args) (rep : Bool) (v : VerbSpec) (h : lookup table name = some v)
    (hok : v.required.contains subject = false ∨ (natOf (a subject)).isSome = true) (hnr : ¬ (v.readOnly = true ∧ rep = true)) :
    guard table subject name (some a) rep = none := by
  have : (v.readOnly && rep) = false := by
    cases hr : v.readOnly <;> cases hrep : rep <;> simp_all
  simp only [guard, h, this]
  cases hn : natOf (a subject) <;> simp_all

/-- **The doom-loop guard refuses only a read-only call that was already answered with no state change since.** A verb that changes state is never refused as a repeat. -/
theorem guard_repeat_only_read_only (table : List VerbSpec) (subject name : String) (a : Args) (rep : Bool) (v : VerbSpec) (h : lookup table name = some v)
    (hw : v.readOnly = false) : guard table subject name (some a) rep ≠ some .repeated := by
  simp [guard, h, hw]

theorem guard_repeated (table : List VerbSpec) (subject name : String) (a : Args) (rep : Bool) (v : VerbSpec) (h : lookup table name = some v)
    (hr : v.readOnly = true) (ht : rep = true) : guard table subject name (some a) rep = some .repeated := by
  simp [guard, h, hr, ht]

/-- Non-vacuity witnesses for `guard_repeated` and `guard_repeat_only_read_only`. -/
example :
    guard [{ name := "r", desc := "", readOnly := true }, { name := "w", desc := "", readOnly := false }] "id" "r" (some fun _ => .missing) true = some .repeated ∧
    guard [{ name := "r", desc := "", readOnly := true }, { name := "w", desc := "", readOnly := false }] "id" "w" (some fun _ => .missing) true = none := by
  constructor
  · exact guard_repeated _ "id" "r" _ true { name := "r", desc := "", readOnly := true } (by simp [lookup]) rfl rfl
  · simp [guard, lookup]

set_option maxRecDepth 20000 in
/-- A refusal is a bracketed statement the model can tell from content. -/
theorem refused_bracketed (r : Refused) : ∃ body : String, r.text = "[" ++ body ++ "]" := by
  cases r with
  | badArgs => exact ⟨"tool error: the arguments are not valid JSON", by decide⟩
  | repeated => exact ⟨"refused: that exact call already ran and nothing has changed since; wait for a change, or answer", by decide⟩
  | needsArg v a =>
    refine ⟨"tool error: " ++ v ++ " needs `" ++ a ++ "`", ?_⟩
    have e : "[tool error: " = "[" ++ "tool error: " := by decide
    have e2 : "`]" = "`" ++ "]" := by decide
    simp only [Refused.text, Refusal.needsArg, e, e2, String.append_assoc]
  | unknown n =>
    refine ⟨"tool error: unknown verb " ++ n, ?_⟩
    have e : "[tool error: unknown verb " = "[" ++ "tool error: unknown verb " := by decide
    simp only [Refused.text, Refusal.unknownVerb, e, String.append_assoc]

end LungSpec.CallGuard
