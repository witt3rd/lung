import LeanJson.Compat
import LungSpec.WorkOutcome
import LungSpec.RunFailedCause
import LungSpec.WorkSteps
import LungSpec.WorkItem
/-! # WorkEnd: the end of an item as the worker takes it: the word and the whole report, decided here

`lung-work` only moves what these give: it prints the line, writes the report and cleans up. Which kind, which cause and which report is a function here. -/
open LeanJson.Compat
namespace LungSpec.WorkEnd
open LungSpec WorkOutcome

/-- **An end the pool gives an item**: the word (the log line, the kind of the step) and the report written for it. -/
structure PoolEnd where
  kind : String
  report : Json
  /-- The lines the worker logs first (at most the one the failing step printed) (what the failing command said: carried, never read). -/
  lines : List String := []

/-- **What the worker logs for an end**: the lines the failing step printed, then the pool's own line naming the item and the word. -/
def PoolEnd.log (e : PoolEnd) (id : String) : List String := e.lines ++ [s!"{id}: ended by the pool: {e.kind}"]

/-- The end with a word and a typed cause (the item's own `retryOf` rides along). -/
def endFor (item : Json) (kind : String) (cause : RunFailedCause.RunFailedCause) : PoolEnd := { kind, report := poolEndFor item kind cause }

/-- **A setup step's gate as an end**: exactly when the gate ends the item (`RunFailedCause.gateEnd`), carrying the step and its exit code. -/
def gateEndFor (item : Json) (s : WorkSetup.Step) (code : Nat) (line : Option String := none) : Option PoolEnd := (RunFailedCause.gateEnd s code).map fun (k, c) => { endFor item k c with lines := line.toList }

theorem gateEndFor_none (item : Json) (s : WorkSetup.Step) (line : Option String) : gateEndFor item s 0 line = none := by
  simp [gateEndFor, RunFailedCause.gateEnd, WorkSteps.gate_zero]

/-- **The report of a gate's end records the step and the exit code verbatim**, and the word is the gate's. -/
theorem gateEndFor_report {item : Json} {s : WorkSetup.Step} {code : Nat} {line : Option String} {e : PoolEnd} (h : gateEndFor item s code line = some e) :
    ∃ k, WorkSteps.gate s code = some k ∧ e = { endFor item k (.setupStep s code) with lines := line.toList } := by
  unfold gateEndFor RunFailedCause.gateEnd at h
  cases hg : WorkSteps.gate s code with
  | none => simp [hg] at h
  | some k => simp only [hg, Option.map_some, Option.some.injEq] at h; exact ⟨k, rfl, h.symm⟩

/-- The steps, as spec constants: the driver names a step by these and builds no constructor. -/
def stepProject : WorkSetup.Step := .project
def stepTool : WorkSetup.Step := .tool
def stepCache : WorkSetup.Step := .cache
def stepRepo : WorkSetup.Step := .repo
def stepWorktree : WorkSetup.Step := .worktree
def stepPrep : WorkSetup.Step := .prep
def stepBuild : WorkSetup.Step := .build

/-- The project's gate, from the project name (`WorkSteps.projectGate`'s exit code). -/
def endProjectOf (item : Json) (project : String) : Option PoolEnd := gateEndFor item .project (WorkSteps.okCode (WorkItem.validProject project))

/-- The unusable clone URL: a clone that failed (the cache step's exit 2), its word the gate's own. -/
def endUrlRefused (item : Json) : PoolEnd := endFor item ((WorkSteps.gCache 2).getD WorkSteps.badItem) RunFailedCause.urlRefused

/-- An item with no plan. -/
def endNoPlan (item : Json) : PoolEnd := endFor item WorkSteps.badItem RunFailedCause.noPlan

/-- A run whose broker credential minting failed or was unreachable (`noAccess`). -/
def endNoAccess (item : Json) : PoolEnd := endFor item "noAccess" RunFailedCause.noPlan

/-- Uncertain execution is not an ordinary mechanical retry. -/
def unconfirmed (_item : Json) : PoolEnd :=
  { kind := "unconfirmedEffect", report := Json.mkObj [
    ("outcome", Json.mkObj [("outcome", .str "needs_clarification"), ("citations", .arr #[]),
      ("question", .str "Prior execution uncertain. Reconcile recipient and meter before retry."),
      ("default", .str "Keep the hold; do not publish.")]),
    ("landed", .null), ("spent", .null), ("spentExact", .bool false), ("recovered", .bool false)] }

example : (endProjectOf (Json.mkObj []) "bad/name").map (·.kind) = some "badProject" := by decide
example : (endProjectOf (Json.mkObj []) "lung").isNone := by decide

end LungSpec.WorkEnd
