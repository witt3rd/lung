import LeanJson.Compat
import LungSpec.JudgeRound
import LungSpec.JudgeRun
import LungSpec.CliPlan
/-! # JudgeReport: how often the shadow would have said `stuck`, and what finally happened to those tasks

The judge is promoted from shadow to deciding by a measurement, not a feeling (decision 0026: "Probabilities are inputs, not truth"). The measurement is this report, a pure function of the trail's typed records:
the `{"round": ...}` line each judged round writes and the `{"end": ...}` line each task writes once (`LungSpec.JudgeRound`). Every other line of the trail (a checkpoint's, a `{"shadow": ...}` line) is not read.

For each SOURCE (the Judge's own answer; the decision model's) it counts the judged rounds, the rounds that WOULD have decided `stuck`, and the tasks with at least one such round, and for those tasks, and for the others, what became of them
(`Fate`: `landed`, `blocked:<kind>`, `other`, `open` when no end was recorded). So a task the shadow would have stopped and that landed is a wrong stop, and one it would have stopped and that blocked on `checksFailed` is a right one: the two
numbers next to each other are the cost of promotion. Reading a line is parsing JSON against its decoder; nothing reads prose.

**The theorems.** `bump_total` (a tally keeps every fate it was given: its counts sum to the number of fates), `report_partition` (the tasks with a would-be stop and those without are all the tasks, none twice), `stuckRounds_le`
(a task's would-be stops are among its judged rounds), `fateOf_landed`/`fateOf_blocked` (a landing is `landed`, a block is its kind), `rowOf_none` (a line that is not a round is not read). Each has a non-vacuity witness.
Pure: no I/O, no clock, no float, no numeric limit. -/
namespace LungSpec
namespace JudgeReport
open LeanJson.Compat

/-- What became of a task. -/
inductive Fate where
  | landed
  | blocked (kind : String)
  | other
  | open_
  deriving DecidableEq, Repr

/-- The fate's word in the report. -/
def Fate.name : Fate → String
  | .landed => "landed" | .blocked k => "blocked:" ++ k | .other => "other" | .open_ => "open"

/-- One judged round as the record states it: the task, the round, the feedback's kind, and what each source would decide (`none`: that source was not asked). -/
structure Row where
  task : String
  round : Nat
  kind : String
  judge : Option JudgeRound.Decision
  model : Option JudgeRound.Decision
  deriving DecidableEq, Repr

/-- One task's end as the record states it. -/
structure End where
  task : String
  outcome : String
  kind : Option String
  landed : Bool
  deriving DecidableEq, Repr

private def field? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
private def strField? (j : Json) (k : String) : Option String := (field? j k).bind fun x => x.getStr?.toOption
private def natField? (j : Json) (k : String) : Option Nat := (field? j k).bind fun x => x.getNat?.toOption

/-- The `would_decide` of a part of the record (`judge` or `decision_model`), if the part is an object that has one. -/
def wouldOf (j : Json) (part : String) : Option JudgeRound.Decision :=
  (field? j part).bind fun p => (strField? p "would_decide").bind JudgeRound.Decision.ofName?

/-- **A judged round**, read from a trail line: only a `{"round": {...}}` line with its task, round and kind is one. -/
def rowOf (j : Json) : Option Row :=
  (field? j "round").bind fun b =>
    (strField? b "task").bind fun task =>
      (natField? b "round").bind fun round =>
        (strField? b "feedback_kind").map fun kind =>
          { task, round, kind, judge := wouldOf b "judge", model := wouldOf b "decision_model" }

/-- **A task's end**, read from a trail line: only a `{"end": {...}}` line with its task and outcome is one. -/
def endOf (j : Json) : Option End :=
  (field? j "end").bind fun b =>
    (strField? b "task").bind fun task =>
      (strField? b "outcome").map fun outcome =>
        { task, outcome, kind := strField? b "kind", landed := (strField? b "landed").isSome }

/-- **A line that is not a round is not read.** -/
theorem rowOf_none (j : Json) (h : (j.getObjVal? "round").toOption = none) : rowOf j = none := by simp [rowOf, field?, h]

/-- **The fate an end states**: a landing is `landed`; a block is its kind; any other end is `other`. -/
def fateOf (e : End) : Fate :=
  if e.landed then .landed else if e.outcome = "blocked" then .blocked (e.kind.getD "") else .other

theorem fateOf_landed (e : End) (h : e.landed = true) : fateOf e = .landed := by simp [fateOf, h]

theorem fateOf_blocked (e : End) (h : e.landed = false) (ho : e.outcome = "blocked") : fateOf e = .blocked (e.kind.getD "") := by simp [fateOf, h, ho]

/-- **A task with no end is `open`**, else its LAST end's fate (the entry point writes one, once). -/
def fateOfTask (ends : List End) (task : String) : Fate :=
  match (ends.filter (·.task == task)).getLast? with
  | some e => fateOf e
  | none => .open_

/-- A tally: the fates' words and how many of each. -/
abbrev Tally := List (String × Nat)

/-- One more of a fate's word. -/
def bump (k : String) : Tally → Tally
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' = k then (k', n + 1) :: rest else (k', n) :: bump k rest

/-- The sum of a tally. -/
def Tally.total (t : Tally) : Nat := (t.map (·.2)).sum

/-- **A bump adds exactly one.** -/
theorem bump_total (k : String) (t : Tally) : (bump k t).total = t.total + 1 := by
  induction t with
  | nil => simp [bump, Tally.total]
  | cons p rest ih =>
    obtain ⟨k', n⟩ := p
    by_cases h : k' = k
    · simp [bump, h, Tally.total, List.sum_cons]; omega
    · simp only [bump, h, ite_false, Tally.total, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- The tally of a list of fates. -/
def tallyOf (fs : List Fate) : Tally := fs.foldl (fun t f => bump f.name t) []

theorem foldl_bump_total (fs : List Fate) (t : Tally) : (fs.foldl (fun t f => bump f.name t) t).total = t.total + fs.length := by
  induction fs generalizing t with
  | nil => simp
  | cons f rest ih => simp [List.foldl, ih, bump_total]; omega

/-- **A tally keeps every fate**: its counts sum to the number of fates it was given. -/
theorem tallyOf_total (fs : List Fate) : (tallyOf fs).total = fs.length := by
  have := foldl_bump_total fs []
  simpa [tallyOf, Tally.total] using this

/-- **One task, as the report sees it**: how many rounds the source judged, how many it would have stopped, and the fate. -/
structure View where
  task : String
  judged : Nat
  stops : Nat
  fate : Fate
  deriving DecidableEq, Repr

/-- The source's decision on a row, `none` when that source was not asked. -/
abbrev Source := Row → Option JudgeRound.Decision

def judgeSource : Source := (·.judge)
def modelSource : Source := (·.model)

/-- **The views of the tasks a source judged**: each task with a round the source answered, once, in the order of its first round. -/
def viewsOf (src : Source) (rows : List Row) (ends : List End) : List View :=
  let mine := rows.filter fun r => (src r).isSome
  (mine.map (·.task)).eraseDups.map fun t =>
    let rs := mine.filter (·.task == t)
    { task := t, judged := rs.length, stops := (rs.filter fun r => src r = some .stuck).length, fate := fateOfTask ends t }

/-- **A task's would-be stops are among its judged rounds.** -/
theorem stops_le (src : Source) (rows : List Row) (ends : List End) (v : View) (hv : v ∈ viewsOf src rows ends) : v.stops ≤ v.judged := by
  unfold viewsOf at hv
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
  exact List.length_filter_le _ _

/-- **The report of one source**: the rounds judged and would-be stops, the tasks, and the fates of the tasks with a would-be stop and of the others. -/
structure SourceReport where
  rounds : Nat
  stopRounds : Nat
  tasks : Nat
  stopTasks : List Fate
  clearTasks : List Fate
  deriving DecidableEq, Repr

def sourceReport (src : Source) (rows : List Row) (ends : List End) : SourceReport :=
  let vs := viewsOf src rows ends
  { rounds := (vs.map (·.judged)).sum, stopRounds := (vs.map (·.stops)).sum, tasks := vs.length
    stopTasks := (vs.filter (0 < ·.stops)).map (·.fate), clearTasks := (vs.filter (fun v => !decide (0 < v.stops))).map (·.fate) }

/-- **The tasks split into those with a would-be stop and those without, none twice and none lost.** -/
theorem filter_split {α : Type} (q : α → Bool) (l : List α) : (l.filter q).length + (l.filter (fun x => !q x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    cases hq : q x <;> simp [hq] <;> omega

theorem report_partition (src : Source) (rows : List Row) (ends : List End) :
    (sourceReport src rows ends).stopTasks.length + (sourceReport src rows ends).clearTasks.length = (sourceReport src rows ends).tasks := by
  simp only [sourceReport, List.length_map]
  exact filter_split (fun v : View => decide (0 < v.stops)) _

/-- The JSON of a tally: an object of the fates' words to their counts. -/
def tallyJson (t : Tally) : Json := Json.mkObj (t.map fun p => (p.1, (p.2 : Json)))

/-- The JSON of one source's report. -/
def sourceJson (r : SourceReport) : Json :=
  Json.mkObj
    [ ("rounds_judged", (r.rounds : Json)), ("rounds_would_stop", (r.stopRounds : Json)), ("tasks_judged", (r.tasks : Json))
    , ("tasks_would_stop", (r.stopTasks.length : Json)), ("tasks_would_stop_fates", tallyJson (tallyOf r.stopTasks))
    , ("tasks_never_would_stop", (r.clearTasks.length : Json)), ("tasks_never_would_stop_fates", tallyJson (tallyOf r.clearTasks)) ]

/-- **The report over a trail's lines** (each already parsed): the Judge's own would-be decision and the decision model's, each against how the tasks ended. -/
def reportOf (lines : List Json) : Json :=
  let rows := lines.filterMap rowOf
  let ends := lines.filterMap endOf
  Json.mkObj
    [ ("rounds", (rows.length : Json)), ("ends", (ends.length : Json))
    , ("judge", sourceJson (sourceReport judgeSource rows ends)), ("decision_model", sourceJson (sourceReport modelSource rows ends)) ]

/-- **The report over a trail's text**: one JSON value per line; a line that is not JSON is not read. -/
def reportOfText (text : String) : Json :=
  reportOf ((text.splitOn "\n").filterMap fun l => (Json.parse l).toOption)

/-- **The command's arguments** (`lung-judge-report [TRAIL]`): none reads the host's trail, one reads that file, more is the usage. -/
def commandArgs : List String → Option (Option String)
  | [] => some none
  | [p] => some (some p)
  | _ => none

theorem commandArgs_default : commandArgs [] = some none := rfl
theorem commandArgs_path (p : String) : commandArgs [p] = some (some p) := rfl
theorem commandArgs_usage (a b : String) (rest : List String) : commandArgs (a :: b :: rest) = none := rfl

/-- The usage, on stderr, exit 2. -/
def usage : CliPlan.Output := { err := ["usage: lung-judge-report [TRAIL]"], exit := 2 }

/-- **What the command prints**: the report line and exit 0 when the trail was read; a line on stderr naming the path and exit 2 when it was not. -/
def say (path : String) : Option String → CliPlan.Output
  | some text => { out := [(reportOfText text).compress] }
  | none => { err := ["judge-report: cannot read " ++ path], exit := 2 }

theorem say_unreadable (path : String) : (say path none).exit = 2 ∧ (say path none).out = [] := ⟨rfl, rfl⟩
theorem say_read (path text : String) : (say path (some text)).exit = 0 ∧ (say path (some text)).out = [(reportOfText text).compress] := ⟨rfl, rfl⟩
example : (say "/x" none).err = ["judge-report: cannot read /x"] := rfl

/-- **The file the command reads**: the argument, else the host's trail; `none` for more than one argument (the usage). -/
def pathOf (args : List String) (hostTrail : String) : Option String := (commandArgs args).map (·.getD hostTrail)

theorem pathOf_default (h : String) : pathOf [] h = some h := rfl
theorem pathOf_path (p h : String) : pathOf [p] h = some p := rfl
theorem pathOf_usage (a b h : String) (rest : List String) : pathOf (a :: b :: rest) h = none := rfl

/-! ## Non-vacuity: three tasks. A would be stopped by both and landed (a wrong stop); B would be stopped and blocked; C is never stopped and landed; the model was not asked on C. -/

def sampleRows : List Row :=
  [ ⟨"A", 2, "checksFailed", some .stuck, some .stuck⟩, ⟨"A", 3, "checksFailed", some .progressing, some .progressing⟩
  , ⟨"B", 2, "checksFailed", some .stuck, none⟩, ⟨"C", 2, "conflict", some .progressing, none⟩ ]

def sampleEnds : List End :=
  [ ⟨"A", "done", none, true⟩, ⟨"B", "blocked", some "checksFailed", false⟩, ⟨"C", "done", none, true⟩ ]

example : (sourceReport judgeSource sampleRows sampleEnds) =
    { rounds := 4, stopRounds := 2, tasks := 3, stopTasks := [.landed, .blocked "checksFailed"], clearTasks := [.landed] } := by decide +kernel
example : (sourceReport modelSource sampleRows sampleEnds) =
    { rounds := 2, stopRounds := 1, tasks := 1, stopTasks := [.landed], clearTasks := [] } := by decide +kernel
example : (tallyOf [Fate.landed, .blocked "checksFailed", .landed]) = [("landed", 2), ("blocked:checksFailed", 1)] := by decide +kernel
example : (tallyOf [Fate.landed, .blocked "checksFailed", .landed]).total = 3 := tallyOf_total _
example : (sourceReport judgeSource sampleRows sampleEnds).stopTasks.length + (sourceReport judgeSource sampleRows sampleEnds).clearTasks.length = 3 :=
  report_partition judgeSource sampleRows sampleEnds
example : ∀ v ∈ viewsOf judgeSource sampleRows sampleEnds, v.stops ≤ v.judged := fun v hv => stops_le _ _ _ v hv
example : fateOfTask sampleEnds "Z" = .open_ := by decide +kernel
example : fateOf ⟨"A", "done", none, true⟩ = .landed := fateOf_landed _ rfl
example : fateOf ⟨"B", "blocked", some "checksFailed", false⟩ = .blocked "checksFailed" := fateOf_blocked _ rfl rfl
example : commandArgs ["/x"] = some (some "/x") := commandArgs_path _
example : commandArgs ["a", "b"] = none := commandArgs_usage "a" "b" []
example : pathOf ["a", "b"] "/h" = none := pathOf_usage _ _ _ []
example : pathOf [] "/h" = some "/h" := pathOf_default _
example : (say "/h" (some "")).exit = 0 := rfl
-- a trail's lines read back: a round line and an end line are rows; a checkpoint's line is neither
example : rowOf (JudgeRound.roundJson ⟨"A", 2, .checksFailed, 7, "h"⟩ (some Judge.Thresholds.default) (.answer 330) none .unavailable) =
    some ⟨"A", 2, "checksFailed", some .stuck, none⟩ := by decide +kernel
example : endOf (JudgeRound.endJson "A" (.blocked .checksFailed "r" []) none 3 9) = some ⟨"A", "blocked", some "checksFailed", false⟩ := by decide +kernel
example : rowOf (Json.mkObj [("set", Json.str "orchestrator")]) = none := rowOf_none _ (by decide +kernel)

end JudgeReport
end LungSpec
