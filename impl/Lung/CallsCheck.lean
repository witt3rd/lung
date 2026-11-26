import LungSpec
/-! # The steward's tool calls, byte for byte (decision 0007: the call parser and the schema moved into the spec)

`LungSpec.Calls` reads a tool call (JSON, the doom-loop guard, which verb, which arguments) and builds the schema the model sees from one verb table.
It does not prove that this is the reading and the schema the binary has always had (the prompt cache and the model's behaviour depend on the schema's
bytes). This suite pins both against the code this replaced, kept verbatim in `Legacy` as the reference: the schema's compressed JSON, and the decision of every
call of a corpus (names x arguments x how often the call was seen), compared as a canonical string: the refusal's words, or the verb and the arguments the old
handler passed on. Test code: not part of what `lung-agent` executes. -/
namespace Lung.CallsCheck
open LeanJson.Compat LungSpec LungSpec.Steward LungSpec.Calls

namespace Legacy
def argStr (j : Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
def argNat (j : Json) (k : String) : Option Nat :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => n.toString.toNat?
  | some (.str s) => s.trimAscii.toString.toNat?
  | _ => none

def tool (name desc : String) (props : List (String × String)) (req : List String) : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", name), ("description", desc),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj (props.map fun (k, d) => (k, Json.mkObj [("type", "string"), ("description", d)]))),
      ("required", Json.arr (req.toArray.map Json.str))])])]

def tools : Json := Json.arr #[
  tool "delegate" "Assign a task to a new crew coder, which works in its own git worktree. A brief needs all four fields; a missing one is refused. A task may name the files it will change; naming none is fine (the crew discovers where to edit). Named files are checked before any crew starts: a path the crew's jail mounts read-only (scripts/, spec/, ...) or the protected set holds is excluded and named in the reply, and the task is refused only if every path it names is one of those, or the finish gate is red on the base. A crew that discovers it must write a read-only path is stopped at that write."
    [("goal", "The edit the crew must make: what to build or change (the crew's brief is this edit, not a report)"), ("done_when", "What the validator will check (concrete, checkable); the crew is not asked to prove it"),
     ("delivery", "branch | pr | none"), ("autonomy", "read_only | edit | edit_and_commit"),
     ("files", "Optional: the files (or directories) the task will change, relative to the repository root, comma or newline separated; leave empty to let the crew discover them")] ["goal", "done_when", "delivery", "autonomy", "files"],
  tool "validate_task" "Have a read-only validator, who is not the author, judge a finished task. Only a validator's PASS makes a task done." [("task", "Task id")] ["task"],
  tool "rework_task" "Send an active task back to its crew coder with instructions." [("task", "Task id"), ("instructions", "What to fix")] ["task", "instructions"],
  tool "steer_task" "Send a running crew coder a message it will read at its next turn boundary (a durable inbox item, not an interruption)." [("task", "Task id"), ("message", "What it should do or change")] ["task", "message"],
  tool "land_task" "Land a done task on main with the project's lander (rebase, its checks, fast-forward push; no pull request). Needs the principal's authority; refused without it." [("task", "Task id")] ["task"],
  tool "deliver_task" "Open a pull request for a done task (once). Lung has no pull requests (decision 0012): use land_task instead." [("task", "Task id")] ["task"],
  tool "list_tasks" "List every task and its stage." [] [],
  tool "read_task" "Show one task: brief, stage, author, verdict and last report." [("task", "Task id")] ["task"],
  tool "stop_task" "Stop a task and record it failed (its worktree is kept)." [("task", "Task id")] ["task"]]

def showBrief (b : Brief) : String :=
  s!"goal={b.goal.isSome} done={b.doneWhen.isSome} delivery={match b.delivery with | some .branch => "branch" | some .pullRequest => "pr" | some .none => "none" | none => "-"} autonomy={match b.autonomy with | some .readOnly => "read_only" | some .edit => "edit" | some .editAndCommit => "edit_and_commit" | none => "-"} complete={b.complete}"

/-- The old `Fleet.call`'s decisions, up to the point it asks the step: the refusal's words, or the verb and arguments. -/
def decide (name args : String) (rep : Bool) : String :=
  match (Json.parse args).toOption with
  | none => Refusal.badArgs
  | some j =>
    if rep && (name == "list_tasks" || name == "read_task") then Refusal.repeatRefused
    else
      let idArg := argNat j "task"
      if idArg.isNone && name.endsWith "_task" then Refusal.needsArg name "task"
      else
        let id := idArg.getD 0
        match name with
        | "delegate" =>
          let goal := argStr j "goal"; let doneWhen := argStr j "done_when"
          let delivery := argStr j "delivery"; let autonomy := argStr j "autonomy"; let files := argStr j "files"
          let dl : Option Delivery := match delivery with
            | "branch" => some .branch | "pr" => some .pullRequest | "none" => some .none | _ => none
          let au : Option Autonomy := match autonomy with
            | "read_only" => some .readOnly | "edit" => some .edit | "edit_and_commit" => some .editAndCommit | _ => none
          let brief : Brief := { goal := if goal.isEmpty then none else some 1, doneWhen := if doneWhen.isEmpty then none else some 1,
                                 delivery := dl, autonomy := au }
          s!"delegate {goal}|{doneWhen}|{delivery}|{autonomy}|{files} {showBrief brief}"
        | "validate_task" => s!"validate {id}"
        | "rework_task" => s!"rework {id} {argStr j "instructions"}"
        | "steer_task" =>
          let msg := argStr j "message"
          if msg.isEmpty then "[tool error: steer_task needs a `message`]" else s!"steer {id} {msg}"
        | "land_task" => s!"land {id}"
        | "deliver_task" => s!"deliver {id}"
        | "list_tasks" => "list"
        | "read_task" => s!"read {id}"
        | "stop_task" => s!"stop {id}"
        | _ => Refusal.unknownVerb name
end Legacy

/-- The new parse, in the same canonical form. -/
def fmt : Parse → String
  | .badArgs => Refusal.badArgs
  | .repeated => Refusal.repeatRefused
  | .needs v a => Refusal.needsArg v a
  | .needsA v a => Calls.needsAText v a
  | .unknown n => Refusal.unknownVerb n
  | .ok c => match c with
    | .delegate g d l a fs => s!"delegate {g}|{d}|{l}|{a}|{fs} {Legacy.showBrief (briefOf g d l a)}"
    | .validate id => s!"validate {id}" | .rework id i => s!"rework {id} {i}" | .steer id m => s!"steer {id} {m}"
    | .land id => s!"land {id}" | .deliver id => s!"deliver {id}" | .list => "list" | .read id => s!"read {id}" | .stop id => s!"stop {id}"

def names : List String := [
  "delegate", "validate_task", "rework_task", "steer_task", "land_task", "deliver_task", "list_tasks", "read_task", "stop_task",
  "foo", "foo_task", "tasks", "_task", "", "Delegate", "list_task", "read_tasks", "delegate_task", "validate", "stop_task "]

def argss : List String := [
  "{}", "{\"task\":3}", "{\"task\":\"3\"}", "{\"task\":\" 4 \"}", "{\"task\":3.0}", "{\"task\":3.5}", "{\"task\":-1}", "{\"task\":null}", "{\"task\":[1]}",
  "{\"task\":99999999999999999999}", "{\"task\":\"x\"}", "{\"task\":true}", "{\"task\":0}", "not json", "", "[]", "[1,2]", "null", "7",
  "{\"goal\":\"g\",\"done_when\":\"d\",\"delivery\":\"pr\",\"autonomy\":\"edit\"}",
  "{\"goal\":\"g\",\"done_when\":\"d\",\"delivery\":\"branch\",\"autonomy\":\"read_only\"}",
  "{\"goal\":\"g\",\"done_when\":\"d\",\"delivery\":\"none\",\"autonomy\":\"edit_and_commit\"}",
  "{\"goal\":\"\",\"done_when\":\"d\",\"delivery\":\"pr\",\"autonomy\":\"edit\"}",
  "{\"goal\":\"g\",\"done_when\":\"d\",\"delivery\":\"PR\",\"autonomy\":\"edit\"}",
  "{\"goal\":\"g\",\"done_when\":\"d\",\"delivery\":\"pr\",\"autonomy\":\"write\"}",
  "{\"goal\":5,\"done_when\":\"d\",\"delivery\":\"pr\",\"autonomy\":\"edit\"}",
  "{\"goal\":\"g\",\"done_when\":\"d\",\"delivery\":\"pr\"}",
  "{\"goal\":\"q\\\"uote é 日本\",\"done_when\":\"d\\n2\",\"delivery\":\"pr\",\"autonomy\":\"edit\",\"extra\":1}",
  "{\"task\":2,\"message\":\"hi\"}", "{\"task\":2,\"message\":\"\"}", "{\"task\":2,\"message\":5}", "{\"task\":2}", "{\"message\":\"hi\"}",
  "{\"task\":2,\"instructions\":\"fix it\"}", "{\"task\":2,\"instructions\":7}", "{\"task\":\"2\",\"instructions\":\"é\"}" ]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  if Calls.schema.compress != Legacy.tools.compress then IO.eprintln "[calls] the schema differs from the old hand-written one"; bad := bad + 1
  if Calls.schemaNames Calls.schema != ["delegate", "validate_task", "rework_task", "steer_task", "land_task", "deliver_task", "list_tasks", "read_task", "stop_task"] then
    IO.eprintln "[calls] schema names"; bad := bad + 1
  for name in names do
    for args in argss do
      for rep in [false, true] do
        n := n + 1
        let got := fmt (Calls.front name args rep)
        let want := Legacy.decide name args rep
        if got != want then IO.eprintln s!"[calls] {name} {args} rep={rep}: got {repr got}, wanted {repr want}"; bad := bad + 1
  -- the verbs the step gets: authority only for a landing, a steer's message is given
  if Call.verb true (.land 3) matches .land 3 true |> not then IO.eprintln "[calls] land verb"; bad := bad + 1
  if (Call.land 3).verb false matches .land 3 false |> not then IO.eprintln "[calls] land verb unauthorised"; bad := bad + 1
  if bad == 0 then IO.println s!"calls: the schema ({Calls.schema.compress.length} bytes) and {n} calls (names x arguments x repeats) decided as the handler decided them: ok"
  return if bad == 0 then 0 else 1

end Lung.CallsCheck
