import Lean.Data.Json
import LungSpec.Steward
import LungSpec.Refusal
import LungSpec.Turn
/-! # The steward's tool calls: a verb table, a parser, a schema (decision 0007: the arguments leave the handler)

The model calls the steward through nine tools. `Fleet.call` used to decide, in I/O code, what a call *means*: whether the arguments were JSON,
whether a read-only call was repeated, whether a task verb named a task, which of the nine verbs it was, and how its arguments become the brief or
the instruction. And `Fleet.tools` listed the same nine verbs and their arguments a second time, by hand, for the schema the model reads: two
copies that could drift (a verb in one and not the other). Both are one table here.

* **One table** (`V.entry`: name, description, arguments), a `match` on a closed type, so a new verb is a compile error until it has an entry.
  `schema` (what the model reads) is built from the table and `parse` (what the machine does with a call) reads its argument names from it.
* **Total, and every refusal a statement** (`front_total`): any name, any bytes and any history give a typed call or a typed refusal, whose
  words are bracketed.
* **The schema cannot drift from the parser** (`schema_names`, `parse_knows_exactly`, `every_verb_parses`): the names in the schema are exactly the
  verbs the parser knows, and each verb's schema arguments make a call that parses.
* **Task verbs refuse a missing task alike** (`task_verb_needs_task`, `task_verbs_are_guarded`): every verb that reads a `task` is named `*_task`,
  and a `*_task` call without one is refused with `needsArg`, before the name is looked up (a made-up `x_task` is told it needs a task).
* **A delegation is complete iff its four fields parse** (`briefOf_complete`, `assigned_needs_four_fields`): the machine's `delegate_needs_complete_brief`
  tied to the fields the model sent: a task is assigned only if the goal and done-when are non-empty and the delivery and autonomy are words of the
  vocabulary.
* **A delegation may name the files it changes; naming none is normal (discover mode), and a task is assigned only if what it names is feasible** (`assigned_call_feasible`, `LungSpec.Feasibility`): the `files` argument is read by `parseFiles`
  (comma or newline separated), and a call whose files are read-only in the crew's jail or protected, or whose base is red, is refused by the step before any member starts.
* **The doom-loop guard is the machine's limit** (`repeatGuard`, `guard_uses_doomLimit`, `guard_spares_writers`): the same read-only call a third
  time (`System.doomLimit`) is refused; a verb that changes state is never refused as a repeat.

What is **not** proved: that the descriptions tell the model the truth; the JSON text -> value step (Lean's library, the toolchain); that a call's arguments
make sense (a task id is any number; the step refuses an unknown one). The golden test (`impl/Lung/CallsCheck.lean`) pins the schema bytes and the
parse of a corpus of calls against the code this replaces. -/
open Lean
namespace LungSpec.Calls
open LungSpec LungSpec.Steward

/-- A text argument (`""` when missing or not a string). -/
def argStr (j : Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
/-- A number, given as a number or as a string of digits (models send either). -/
def argNat (j : Json) (k : String) : Option Nat :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => n.toString.toNat?
  | some (.str s) => s.trimAscii.toString.toNat?
  | _ => none

/-! ## The verb table -/

/-- The steward's verbs. -/
inductive V | delegate | validate | rework | steer | land | deliver | stop | list | read
  deriving DecidableEq

/-- The verbs in the order the model sees them (the order is the schema's, and the prompt cache's). -/
def V.all : List V := [.delegate, .validate, .rework, .steer, .land, .deliver, .list, .read, .stop]

theorem V.mem_all (v : V) : v ∈ V.all := by cases v <;> simp [V.all]

/-- A verb's row: its name, what the model is told it does, and its arguments (name, description). Every argument is required. -/
structure Entry where
  name : String
  desc : String
  args : List (String × String)

/-- **The table.** -/
def V.entry : V → Entry
  | .delegate => ⟨"delegate", "Assign a task to a new crew coder, which works in its own git worktree. A brief needs all four fields; a missing one is refused. A task may name the files it will change; naming none is fine (the crew discovers where to edit). Named files are checked before any crew starts: a path the crew's jail mounts read-only (scripts/, spec/, ...) or the protected set holds is excluded and named in the reply, and the task is refused only if every path it names is one of those, or the finish gate is red on the base. A crew that discovers it must write a read-only path is stopped at that write.",
      [("goal", "The edit the crew must make: what to build or change (the crew's brief is this edit, not a report)"), ("done_when", "What the validator will check (concrete, checkable); the crew is not asked to prove it"),
       ("delivery", "branch | pr | none"), ("autonomy", "read_only | edit | edit_and_commit"),
       ("files", "Optional: the files (or directories) the task will change, relative to the repository root, comma or newline separated; leave empty to let the crew discover them")]⟩
  | .validate => ⟨"validate_task", "Have a read-only validator, who is not the author, judge a finished task. Only a validator's PASS makes a task done.", [("task", "Task id")]⟩
  | .rework => ⟨"rework_task", "Send an active task back to its crew coder with instructions.", [("task", "Task id"), ("instructions", "What to fix")]⟩
  | .steer => ⟨"steer_task", "Send a running crew coder a message it will read at its next turn boundary (a durable inbox item, not an interruption).",
      [("task", "Task id"), ("message", "What it should do or change")]⟩
  | .land => ⟨"land_task", "Land a done task on main with the project's lander (rebase, its checks, fast-forward push; no pull request). Needs the principal's authority; refused without it.", [("task", "Task id")]⟩
  | .deliver => ⟨"deliver_task", "Open a pull request for a done task (once). Lung has no pull requests (decision 0012): use land_task instead.", [("task", "Task id")]⟩
  | .stop => ⟨"stop_task", "Stop a task and record it failed (its worktree is kept).", [("task", "Task id")]⟩
  | .list => ⟨"list_tasks", "List every task and its stage.", []⟩
  | .read => ⟨"read_task", "Show one task: brief, stage, author, verdict and last report.", [("task", "Task id")]⟩

def V.name (v : V) : String := v.entry.name
/-- The name of the verb's `k`-th argument, from the table (`""` past the end). -/
def V.argName (v : V) (k : Nat) : String := (v.entry.args.getD k ("", "")).1
/-- A verb that reads a task. -/
def V.usesTask : V → Bool
  | .delegate | .list => false
  | _ => true
/-- A verb that only reads: the doom-loop guard refuses its repeats (a verb that changes state is never blindly repeated). -/
def V.readOnly : V → Bool
  | .list | .read => true
  | _ => false

def V.ofName (n : String) : Option V := V.all.find? (·.name == n)

theorem V.ofName_name (v : V) : V.ofName v.name = some v := by cases v <;> decide

theorem V.ofName_eq_some {n : String} {v : V} (h : V.ofName n = some v) : v.name = n := by
  have := List.find?_some h; simpa using this

/-! ## The schema the model reads, from the table -/

/-- One tool of the schema (the OpenAI function-calling shape). -/
def Entry.toJson (e : Entry) : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", e.name), ("description", e.desc),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj (e.args.map fun (k, d) => (k, Json.mkObj [("type", "string"), ("description", d)]))),
      ("required", Json.arr (e.args.toArray.map fun (k, _) => Json.str k))])])]

def schema : Json := Json.arr (V.all.toArray.map fun v => v.entry.toJson)

/-- The name a schema entry declares. -/
def entryName (e : Json) : String := ((e.getObjVal? "function").toOption.bind fun f => (f.getObjVal? "name").toOption.bind (·.getStr?.toOption)).getD ""

def schemaNames (s : Json) : List String := ((s.getArr?.toOption.getD #[]).map entryName).toList

/-- **The schema's names are the table's.** -/
theorem schema_names : schemaNames schema = V.all.map V.name := by
  decide +kernel

/-! ## What a call means -/

/-- A call, typed. A delegation carries the four fields of the brief and the files it names, as sent (the brief and the feasibility of the files are checked by the step, not here). -/
inductive Call
  | delegate (goal doneWhen delivery autonomy files : String)
  | validate (id : Nat)
  | rework (id : Nat) (instructions : String)
  | steer (id : Nat) (message : String)
  | land (id : Nat)
  | deliver (id : Nat)
  | stop (id : Nat)
  | list
  | read (id : Nat)

/-- Why a call is not run, or the call. -/
inductive Parse
  | ok (c : Call)
  | badArgs                          -- the arguments are not JSON
  | repeated                         -- the doom-loop guard
  | needs (verb arg : String)        -- a missing argument
  | needsA (verb arg : String)       -- a missing text argument (`steer_task` without a message), worded "needs a `arg`"
  | unknown (name : String)          -- no such verb

/-- A missing text argument. -/
def needsAText (verb arg : String) : String := "[tool error: " ++ verb ++ " needs a `" ++ arg ++ "`]"

def Parse.isOk : Parse → Bool
  | .ok _ => true
  | _ => false

/-- The words of a refusal (`none` for a call that parses). -/
def Parse.refusal : Parse → Option String
  | .ok _ => none
  | .badArgs => some Refusal.badArgs
  | .repeated => some Refusal.repeatRefused
  | .needs v a => some (Refusal.needsArg v a)
  | .needsA v a => some (needsAText v a)
  | .unknown n => some (Refusal.unknownVerb n)

def deliveryOf : String → Option Delivery
  | "branch" => some .branch | "pr" => some .pullRequest | "none" => some .none | _ => none
def autonomyOf : String → Option Autonomy
  | "read_only" => some .readOnly | "edit" => some .edit | "edit_and_commit" => some .editAndCommit | _ => none

/-- The brief the four fields make (a text field is present when non-empty; the vocabulary words make the other two). -/
def briefOf (goal doneWhen delivery autonomy : String) : Brief :=
  { goal := if goal.isEmpty then none else some 1, doneWhen := if doneWhen.isEmpty then none else some 1,
    delivery := deliveryOf delivery, autonomy := autonomyOf autonomy }

/-- The step's verb for a call (`authorised`: the principal has granted merge authority for this project and request; only a landing reads it). -/
def Call.verb (authorised : Bool) : Call → Verb
  | .delegate g d l a fs => .delegate (briefOf g d l a) (Feasibility.parseFiles fs)
  | .validate id => .validate id
  | .rework id _ => .rework id
  | .steer id m => .steer id (!m.isEmpty)
  | .land id => .land id authorised
  | .deliver id => .deliver id
  | .stop id => .stop id
  | .list => .list
  | .read id => .read id

/-- Does answering this call need the finish gate's verdict on the base (a probe)? Only a delegation with a complete brief, that edits, and that nothing static refuses: a refused or
read-only task never costs a probe (`Feasibility.needsProbe`). -/
def Call.needsProbe (f : Feasibility.Facts) : Call → Bool
  | .delegate g d l a fs =>
    (briefOf g d l a).complete && (match autonomyOf a with | some au => Feasibility.needsProbe f au (Feasibility.parseFiles fs) | none => false)
  | _ => false

/-- The handler's question, as an `Option`: `some` when the call needs the probe (the facts without the base are `f`). -/
def Parse.probe? (f : Feasibility.Facts) : Parse → Option Unit
  | .ok c => if c.needsProbe f then some () else none
  | _ => none

/-- What the arguments of a known verb say. The task is `id` (read by the caller). -/
def V.parse (v : V) (j : Json) (id : Nat) : Parse :=
  let s := fun k => argStr j (v.argName k)
  match v with
  | .delegate => .ok (.delegate (s 0) (s 1) (s 2) (s 3) (s 4))
  | .validate => .ok (.validate id)
  | .rework => .ok (.rework id (s 1))
  | .steer => if (s 1).isEmpty then .needsA v.name (v.argName 1) else .ok (.steer id (s 1))
  | .land => .ok (.land id)
  | .deliver => .ok (.deliver id)
  | .stop => .ok (.stop id)
  | .list => .ok .list
  | .read => .ok (.read id)

/-- A call by name and arguments (after the JSON is read and the repeat guard passed). The verbs about one task all refuse a missing `task` alike, by
name before the name is looked up. -/
def call (name : String) (j : Json) : Parse :=
  let task := argNat j "task"
  if name.endsWith "_task" && task.isNone then .needs name "task"
  else match V.ofName name with
    | none => .unknown name
    | some v => v.parse j (task.getD 0)

/-- The doom-loop guard: the same read-only call, seen `times` times already, is refused at the machine's limit (`System.doomLimit`). -/
def repeatGuard (times : Nat) (name : String) : Bool :=
  decide (System.doomLimit ≤ times) && ((V.ofName name).map V.readOnly == some true)

/-- The front door: arguments that are not JSON, then the doom-loop guard (`times`: how often this exact call was made before), then the call. -/
def front (name args : String) (times : Nat) : Parse :=
  match Json.parse args with
  | .error _ => .badArgs
  | .ok j => if repeatGuard times name then .repeated else call name j

/-! ## What the table and the parser prove -/

/-- **Total, and every refusal a statement.** Any name, any bytes and any history give a call, or a refusal whose words are bracketed. -/
theorem front_total (name args : String) (times : Nat) :
    (∃ c, front name args times = .ok c) ∨ ∃ t b : String, (front name args times).refusal = some t ∧ t = "[" ++ b ++ "]" := by
  have hb : ∀ t : String, t = Refusal.badArgs ∨ t = Refusal.repeatRefused ∨ (∃ v a, t = Refusal.needsArg v a) ∨ (∃ v a, t = needsAText v a) ∨ (∃ n, t = Refusal.unknownVerb n) →
      ∃ b : String, t = "[" ++ b ++ "]" := by
    rintro t (rfl | rfl | ⟨v, a, rfl⟩ | ⟨v, a, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨"tool error: the arguments are not valid JSON", by decide⟩
    · exact ⟨"refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer", by decide⟩
    · have h1 : "[tool error: " = "[" ++ "tool error: " := by decide
      have h2 : "`]" = "`" ++ "]" := by decide
      exact ⟨"tool error: " ++ v ++ " needs `" ++ a ++ "`", by simp only [Refusal.needsArg, h1, h2, String.append_assoc]⟩
    · have h1 : "[tool error: " = "[" ++ "tool error: " := by decide
      have h2 : "`]" = "`" ++ "]" := by decide
      exact ⟨"tool error: " ++ v ++ " needs a `" ++ a ++ "`", by simp only [needsAText, h1, h2, String.append_assoc]⟩
    · have h1 : "[tool error: unknown verb " = "[" ++ "tool error: unknown verb " := by decide
      exact ⟨"tool error: unknown verb " ++ n, by simp only [Refusal.unknownVerb, h1, String.append_assoc]⟩
  have key : ∀ p : Parse, (∃ c, p = .ok c) ∨ ∃ t b : String, p.refusal = some t ∧ t = "[" ++ b ++ "]" := by
    intro p
    cases p with
    | ok c => exact Or.inl ⟨c, rfl⟩
    | badArgs => exact Or.inr (by obtain ⟨b, hb'⟩ := hb _ (Or.inl rfl); exact ⟨_, b, rfl, hb'⟩)
    | repeated => exact Or.inr (by obtain ⟨b, hb'⟩ := hb _ (Or.inr (Or.inl rfl)); exact ⟨_, b, rfl, hb'⟩)
    | needs v a => exact Or.inr (by obtain ⟨b, hb'⟩ := hb _ (Or.inr (Or.inr (Or.inl ⟨v, a, rfl⟩))); exact ⟨_, b, rfl, hb'⟩)
    | needsA v a => exact Or.inr (by obtain ⟨b, hb'⟩ := hb _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, a, rfl⟩)))); exact ⟨_, b, rfl, hb'⟩)
    | unknown n => exact Or.inr (by obtain ⟨b, hb'⟩ := hb _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl⟩)))); exact ⟨_, b, rfl, hb'⟩)
  exact key _

/-- **The parser knows exactly the schema's names** (a name the table lacks is `unknown`, unless it is `*_task` with no task, which is told it needs one). -/
theorem parse_knows_exactly (name : String) (j : Json) :
    call name j = .unknown name ↔
      name ∉ schemaNames schema ∧ ¬(name.endsWith "_task" = true ∧ (argNat j "task").isNone = true) := by
  rw [schema_names]
  unfold call
  by_cases h : (name.endsWith "_task" && (argNat j "task").isNone) = true
  · simp only [h, ite_true]
    simp only [Bool.and_eq_true] at h
    simp [h]
  · simp only [Bool.and_eq_true] at h
    simp only [Bool.and_eq_true, h, ite_false, not_false_eq_true, and_true]
    cases ho : V.ofName name with
    | none =>
      simp only [true_iff]
      intro hm
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
      rw [V.ofName_name] at ho; cases ho
    | some v =>
      have hn : v.name = name := V.ofName_eq_some ho
      have hmem : name ∈ V.all.map V.name := List.mem_map.mpr ⟨v, V.mem_all v, hn⟩
      simp only [hmem, not_true_eq_false, iff_false]
      cases v <;> simp [V.parse] <;> (try split) <;> simp

/-- **Task verbs are guarded.** Every verb that reads a task is named `*_task`, so the missing-task refusal covers it (and no other verb is named so). -/
theorem task_verbs_are_guarded : ∀ v ∈ V.all, v.usesTask = v.name.endsWith "_task" := by decide +kernel

theorem task_verbs_are_guarded' (v : V) : v.usesTask = v.name.endsWith "_task" := task_verbs_are_guarded v (V.mem_all v)


/-- **Every table verb parses** when the arguments its schema requires are there: a task (for a verb that reads one) and, for `steer_task`, its message.
The schema cannot name a verb the parser lacks or cannot take. -/
theorem every_verb_parses (v : V) (j : Json) (n : Nat) (ht : v.usesTask = true → argNat j "task" = some n)
    (hm : v = .steer → argStr j (v.argName 1) ≠ "") : (call v.name j).isOk = true := by
  have hn : v.name.endsWith "_task" = v.usesTask := ((task_verbs_are_guarded' v)).symm
  unfold call
  rw [V.ofName_name]
  cases v <;> simp_all [V.usesTask, V.parse, Parse.isOk, V.argName, V.entry]

/-- **A task verb without a task is refused with `needsArg`** (whatever its name: the check comes before the name is looked up). -/
theorem task_verb_needs_task (name : String) (j : Json) (h : name.endsWith "_task" = true) (ht : argNat j "task" = none) :
    call name j = .needs name "task" := by
  simp [call, h, ht]

/-- The arguments of every task verb begin with `task`, in the table: the argument the guard checks is the one the parser reads. -/
theorem task_verbs_take_task : ∀ v ∈ V.all, v.usesTask = true → v.argName 0 = "task" := by decide +kernel

/-- **A delegation is complete iff its four fields parse.** -/
theorem briefOf_complete (g d l a : String) :
    (briefOf g d l a).complete = true ↔ g ≠ "" ∧ d ≠ "" ∧ (deliveryOf l).isSome = true ∧ (autonomyOf a).isSome = true := by
  simp [briefOf, Brief.complete, String.isEmpty_iff, and_assoc]

/-- **A task is assigned only for a call whose four fields parse.** `delegate_needs_complete_brief`, tied to what the model sent. -/
theorem assigned_needs_four_fields (s : State) (auth : Bool) (g d l a fs : String) (id author : Nat) (ex : List Feasibility.Blocked) (st : State) (acts : List Steward.Act)
    (h : verb s ((Call.delegate g d l a fs).verb auth) = ⟨st, .assigned id author ex, acts⟩) :
    g ≠ "" ∧ d ≠ "" ∧ (deliveryOf l).isSome = true ∧ (autonomyOf a).isSome = true :=
  (briefOf_complete g d l a).mp (delegate_needs_complete_brief s _ _ id author ex st acts h)

/-- **A task is assigned only for a call whose files are feasible.** The files the model sent, as `parseFiles` reads them, pass the feasibility check against the state's facts. -/
theorem assigned_call_feasible (s : State) (auth : Bool) (g d l a fs : String) (id author : Nat) (ex : List Feasibility.Blocked) (st : State) (acts : List Steward.Act)
    (h : verb s ((Call.delegate g d l a fs).verb auth) = ⟨st, .assigned id author ex, acts⟩) :
    Feasibility.check s.facts ((briefOf g d l a).autonomy.getD .edit) (Feasibility.parseFiles fs) = .allow ex :=
  delegate_assigned_feasible s _ _ id author ex st acts h

/-- **The guard is the machine's limit.** A read-only call seen the machine's limit of times is refused as a repeat; one seen fewer times is not. -/
theorem guard_uses_doomLimit (v : V) (hv : v.readOnly = true) (times : Nat) :
    repeatGuard times v.name = true ↔ System.doomLimit ≤ times := by
  simp [repeatGuard, V.ofName_name, hv]

/-- **A verb that changes state is never refused as a repeat.** -/
theorem guard_spares_writers (v : V) (hv : v.readOnly = false) (times : Nat) : repeatGuard times v.name = false := by
  simp [repeatGuard, V.ofName_name, hv]

end LungSpec.Calls
