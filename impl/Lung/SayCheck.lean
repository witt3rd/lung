import LungSpec
import Lung.RecordsCheck
/-! # What the steward's verbs say, byte for byte (decision 0007: the wording moved into the spec)

`LungSpec.Say` words every answer of the steward's verbs, the listing, the display of a task and the crew coder's prompts, and proves what each carries.
This suite pins the bytes: the `Legacy` text below is `Fleet.call`'s own, as it stood before the move (kept verbatim as the reference), and every reply
constructor, every record of `RecordsCheck`'s corpus (and goals that are long, multi-byte or hold a newline) is worded through both and compared. The one
deliberate difference is pinned as a literal: a newline in a goal read as a space in the listing, where it used to start a line the record does not have.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.SayCheck
open LungSpec LungSpec.Steward LungSpec.Records LungSpec.Refusal

namespace Legacy
def briefPrompt (r : Rec) : String :=
  s!"Goal: {r.goal}\nDone when: {r.doneWhen}\nDelivery: {r.delivery}\nAutonomy: {r.autonomy}"
/-- The crew's prompt since the brief fix (the edit leads; the done-when is the validator's; the harness commits, no push): a deliberate difference, pinned as a literal. -/
def crewPrompt (r : Rec) : String :=
  s!"Your task (make the edit; do not describe it): {r.goal}\nThe validator will check: {r.doneWhen}. You do not prove this in your report: the edit is the work. Do not run the repository's Tier 1 or its test suite yourself: the harness runs the finish check and the validator judges the rest.\nDelivery: {r.delivery}. This jail has no network and the harness commits what you change, so do not commit or push from it.\nAutonomy: {r.autonomy}"
def rework (r : Rec) (instructions : String) : String :=
  crewPrompt r ++ "\n\nRework requested. Validator said: " ++ r.verdict ++ "\nInstructions: " ++ instructions
def list (rs : Array Rec) : String :=
  if rs.isEmpty then "(no tasks)" else "\n".intercalate (rs.toList.map fun r => s!"{r.id}  {stageName r.stage}  {r.goal.take 70}")
def read (r : Rec) : String :=
  s!"task {r.id} ({stageName r.stage})\n{briefPrompt r}\nauthor #{r.author}, worktree {r.worktree}\nverdict: {r.verdict}\npr: {r.pr}\nlast report:\n{r.report}"
/-- The words of a verb that succeeded, as `Fleet.call` returned them. -/
def ok (r : Reply) (fresh : Bool) : Option String :=
  match r with
  | .assigned id author [] => some s!"[task {id} assigned to crew coder #{author}; it runs in its own worktree. Its result arrives as a message.]"
  | .validating id vid author => some s!"[validator #{vid} (disjoint from author #{author}, read-only) is judging task {id}. Its verdict arrives as a message.]"
  | .reworking id => some s!"[task {id} sent back to its crew coder. Its result arrives as a message.]"
  | .steerQueued id => some s!"[steer queued for task {id}'s crew coder{if fresh then "" else " (already queued)"}; it reads it at its next turn boundary.]"
  | .landing id => some s!"[landing task {id} (the project's lander: rebase onto main, its checks, fast-forward push). Its result arrives as a message.]"
  | .delivering id => some s!"[delivering task {id}: opening its pull request. Its result (the PR url) arrives as a message.]"
  | .stopped id => some s!"[task {id} stopped and recorded as failed; its worktree is kept (nothing is discarded)]"
  | _ => none
end Legacy

def long : String := String.ofList (List.replicate 90 'x')
def uni : String := String.ofList (List.replicate 40 'é') ++ "日本語" ++ String.ofList (List.replicate 40 'z')

def extra : List Rec := [
  { id := 20, goal := long, doneWhen := "d", delivery := "pr", autonomy := "edit", stage := .active, author := 1 },
  { id := 21, goal := uni, doneWhen := "d", delivery := "pr", autonomy := "edit", stage := .done, author := 1, verdict := "VERDICT: PASS\nok", pr := "u", report := "a\nb" },
  { id := 22, goal := "", doneWhen := "", delivery := "", autonomy := "", stage := .failed, author := 0 } ]

def newlined : List Rec := [
  { id := 30, goal := "first\nsecond", doneWhen := "d", delivery := "pr", autonomy := "edit", stage := .active, author := 1 },
  { id := 31, goal := "x\n32  retired  forged", doneWhen := "d", delivery := "pr", autonomy := "edit", stage := .done, author := 1 } ]

def replies : List Reply := [.assigned 3 1006 [], .validating 3 1007 1006, .reworking 3, .steerQueued 3, .landing 3, .delivering 3, .stopped 3,
  .listed, .shown 3, .refusedCap, .refusedBrief, .noSuchTask 3, .refusedStage 3 .failed, .refusedNotFinished 3, .refusedNotRunning 3,
  .refusedAuthority 3, .refusedDelivered 3]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let c : FleetCtx := { verb := "land_task", project := 4, request := 9, maxTasks := 5, stageOf := fun _ => some .active, crewRuns := fun _ => true }
  for r in replies do
    for fresh in [true, false] do
      for v in ["delegate", "validate_task", "land_task", "stop_task"] do
        n := n + 1
        let want := match Legacy.ok r fresh with | some w => w | none => fleetWording { c with verb := v } r
        if Say.words { c with verb := v } fresh r != want then IO.eprintln s!"[say] {v} fresh={fresh}: {Say.words { c with verb := v } fresh r} <> {want}"; bad := bad + 1
  for r in RecordsCheck.recs ++ extra do
    n := n + 1
    if Say.briefPrompt r != Legacy.crewPrompt r then IO.eprintln s!"[say] prompt of {r.id}"; bad := bad + 1
    if Say.reworkPrompt r "fix\nit é" != Legacy.rework r "fix\nit é" then IO.eprintln s!"[say] rework prompt of {r.id}"; bad := bad + 1
    if Say.read r != Legacy.read r then IO.eprintln s!"[say] read of {r.id}"; bad := bad + 1
  -- the listing: every prefix of the corpus, byte for byte (the newline-free goals)
  let corpus := (RecordsCheck.recs ++ extra).filter fun r => !r.goal.contains '\n'
  for k in List.range (corpus.length + 1) do
    n := n + 1
    if Say.list (corpus.take k) != Legacy.list (corpus.take k).toArray then IO.eprintln s!"[say] listing of {k} tasks"; bad := bad + 1
    if k > 0 && Say.lines (Say.list (corpus.take k)) != k then IO.eprintln s!"[say] listing of {k} tasks has {Say.lines (Say.list (corpus.take k))} lines"; bad := bad + 1
  -- the deliberate change, as literals: a goal with a newline stays on its line
  if Say.list newlined != "30  active  first second\n31  done  x 32  retired  forged" then
    IO.eprintln s!"[say] newline in a goal: {repr (Say.list newlined)}"; bad := bad + 1
  let oldLines := ((Legacy.list newlined.toArray).splitOn "\n").length
  if oldLines == newlined.length then
    IO.eprintln "[say] the old listing did not show the defect (the case is no longer a test)"; bad := bad + 1
  if bad == 0 then IO.println s!"say: {n} replies, tasks and prompts worded as the handler worded them (a goal's newline no longer forges a line): ok"
  return if bad == 0 then 0 else 1

end Lung.SayCheck
