import LeanJson.Compat
import LungSpec.Judge
import LungSpec.JudgeWire
import LungSpec.Money
import LungSpec.OrchJudge
import LungSpec.OrchWait
import LungSpec.ProcProgress
/-! # GateProgress: gate rounds are a progress question

Caps audit, slice 7 (C9: `LUNG_VERIFY_ROUNDS`, `verify_rounds`, `RoleGuard.gateRounds` 5/6, `Turn.rounds < gateRounds`):
replaces the fixed per-run verifier round cap with the orchestrator's `converging` question over the typed history of
gate results.

* **The observations** (`RoundResult`, `RoundResult.toJson`, `historyToJson`): a typed sequence of gate rounds, each
  carrying the round ordinal (`round`, kept as data, never a cap), whether it passed (`passed`), the typed list of
  failing check IDs (`failingCheckIds : List String`, never log text), and the diff size between rounds (`diffSize : Option Nat`,
  encoded as JSON `null` when unreadable via `ProcProgress.optNat`, never a guess).
* **The question and state** (`wire`, `questions`, `stateOf`): the same `progress` question key (`OrchJudge.progress.key`)
  and `noul` kind as `OrchJudge`, worded for gate convergence over typed failing check IDs and diff size, with state
  carrying `task`, `spent` (dollars via `Money.toDecimal`), `rounds` (count as data), and `history` (typed JSON array).
* **The truth table** (`Action`, `table`, `answerOf`, `choose`): reuses `OrchWait.table`, `OrchWait.resolve`, and
  `OrchWait.answerOf` directly. Fails toward **waiting** (`.resume`, one more round): `unavailable` (failed call,
  missing reply, or probability in the 300..700 permille band) and `progressing` both resume; only a confidently low
  (`stuck`) answer closes (`choose_closes_iff_low`). Bounded only by the money fuse and item wall.
* **The audit record** (`Record`, `recordOf`, `Record.toJson`): one typed JSON object `{"gate_progress": {...}}` for
  the judge trail (`record_action`, `record_failed`, `record_history`).
* **The default-off switch** (`profileSwitch`, `enabledOf`, `gateRoundsOf`): `gate_progress` / `LUNG_GATE_PROGRESS=1`
  (default OFF); when ON and a gate is asked, `gateRoundsOf` returns `none` (unbounded, no round cap).

Pure: no I/O, no clock, no float, no word list, no regex. Unwired (`impl/` does not import it yet); wiring into
`RoleGuard`, `RolesRead`, `Roles`, and `OrchestrateMain` follows in the wiring slices. -/
namespace LungSpec
namespace GateProgress
open LeanJson.Compat

/-! ## Per-round typed gate observations (no log text, `null` when unreadable) -/

/-- Typed gate result for a single round: round ordinal as data, pass/fail, failing check IDs, and optional diff size. -/
structure RoundResult where
  round : Nat
  passed : Bool
  failingCheckIds : List String := []
  diffSize : Option Nat := none
  deriving DecidableEq, Repr

/-- Encode one `RoundResult` as typed JSON; unreadable `diffSize` is `null`, never a guess. -/
def RoundResult.toJson (r : RoundResult) : Json :=
  Json.mkObj
    [("round", (r.round : Json)),
     ("passed", Json.bool r.passed),
     ("failing_check_ids", Json.arr (r.failingCheckIds.map Json.str).toArray),
     ("diff_size", ProcProgress.optNat r.diffSize)]

/-- Encode the typed gate-round history as a JSON array. -/
def historyToJson (history : List RoundResult) : Json :=
  Json.arr (history.map RoundResult.toJson).toArray

theorem RoundResult.toJson_diffSize_none (round : Nat) (passed : Bool) (ids : List String) :
    ((RoundResult.mk round passed ids none).toJson.getObjVal? "diff_size") = .ok Json.null := by
  exact Records.mkObj_get
    [("round", (round : Json)),
     ("passed", Json.bool passed),
     ("failing_check_ids", Json.arr (ids.map Json.str).toArray),
     ("diff_size", Json.null)]
    ["round", "passed", "failing_check_ids", "diff_size"] rfl (by decide)
    (k := "diff_size") (v := Json.null) (by simp)

theorem historyToJson_nil : historyToJson [] = Json.arr #[] := rfl

example : ((RoundResult.mk 1 false ["lint", "build"] none).toJson.getObjVal? "diff_size") = .ok Json.null :=
  RoundResult.toJson_diffSize_none 1 false ["lint", "build"]

/-! ## The question and typed state -/

/-- The question's key in the Judge port: shared with `OrchJudge.progress.key` (`"progress"`). -/
def key : String := OrchJudge.progress.key

/-- **The wire question for gate convergence**: pure data (`noul`) with non-empty yes/no criteria. -/
def wire : JudgeWire.Question :=
  .noul
    "Given the task, the typed sequence of gate results (round, pass/fail, failing check IDs, and diff size between rounds), and how much has been spent, are the gate rounds converging on passing all checks?"
    "The gate rounds are converging: failing check IDs are shrinking or changing toward resolution, or the diff is making targeted progress."
    "The gate rounds are not converging: the exact same check IDs keep failing across rounds with no meaningful progress."

/-- The one-question set for the Judge port. -/
def questions : List (String × JudgeWire.Question) := [(key, wire)]

theorem key_eq_orchJudge : key = OrchJudge.progress.key := rfl

theorem wire_criteria_nonempty : ∃ a t f, wire = .noul a t f ∧ t ≠ "" ∧ f ≠ "" :=
  ⟨_, _, _, rfl, by decide +kernel, by decide +kernel⟩

/-- **The typed state sent to the judge**: task intent, dollar spend, round count as data, and typed round history. -/
def stateOf (task : String) (history : List RoundResult) (spentPico : Nat) : Json :=
  Json.mkObj
    [(OrchJudge.taskKey.name, Json.str task),
     (OrchJudge.spentKey.name, Json.str (Money.toDecimal spentPico)),
     ("rounds", (history.length : Json)),
     ("history", historyToJson history)]

/-! ## Fail-toward-waiting truth table (reused from `OrchWait`) -/

/-- What the gate loop does after the judge is asked: `.resume` (one more round) or `.close` (stop). -/
abbrev Action := OrchWait.Action

/-- **THE TRUTH TABLE**: reuses `OrchWait.table` directly; `stuck` closes, `progressing` and `unavailable` resume. -/
abbrev table : VbmOrchestrator.JudgeAnswer → Action := OrchWait.table

theorem table_unavailable : table .unavailable = .resume := OrchWait.unavailable_resumes
theorem table_progressing : table .progressing = .resume := rfl
theorem table_stuck : table .stuck = .close := rfl

theorem table_close_iff (a : VbmOrchestrator.JudgeAnswer) : table a = .close ↔ a = .stuck :=
  OrchWait.table_close_iff a

/-- The machine answer over `OrchJudge.answerOf`, failing toward waiting (`unavailable` -> `progressing`). -/
def answerOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : VbmOrchestrator.JudgeAnswer :=
  OrchWait.answerOf t js

/-- The gate action over `OrchJudge.answerOf`: `.close` iff confidently low; `.resume` on high, band, or failed. -/
def choose (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : Action :=
  OrchWait.resolve t js

theorem choose_failed (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (h : OrchJudge.judgmentOf js key = .failed) : choose t js = .resume :=
  OrchWait.resolve_failed t js h

theorem choose_nil (t : Judge.Thresholds) : choose t [] = .resume :=
  choose_failed t [] (by simp [OrchJudge.judgmentOf])

theorem choose_band (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .unsettled) :
    choose t js = .resume :=
  OrchWait.resolve_unsettled h hb

theorem choose_high (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .yes) :
    choose t js = .resume := by
  have hs : OrchJudge.answerOf t js = .progressing := by
    rw [OrchJudge.answerOf_eq_row]
    change OrchJudge.judgmentOf js key = .answer p at h
    have h' : OrchJudge.judgmentOf js OrchJudge.progress.key = .answer p := h
    rw [h']
    simp [OrchJudge.row, hb]
  simp [choose, OrchWait.resolve, hs, OrchWait.table]

theorem choose_closes_iff_low {t : Judge.Thresholds} {js : List (String × Judge.Judgment)} :
    choose t js = .close ↔ ∃ p, OrchJudge.judgmentOf js key = .answer p ∧ t.tri p = .no :=
  OrchWait.stuck_closes_iff_low

theorem answerOf_unavailable_resumes {t : Judge.Thresholds} {js : List (String × Judge.Judgment)}
    (h : OrchJudge.answerOf t js = .unavailable) : answerOf t js = .progressing :=
  OrchWait.answerOf_eq_progressing_of_unavailable h

theorem answerOf_stuck_iff_low {t : Judge.Thresholds} {js : List (String × Judge.Judgment)} :
    answerOf t js = .stuck ↔ ∃ p, OrchJudge.judgmentOf js key = .answer p ∧ t.tri p = .no :=
  OrchWait.answerOf_stuck_iff_low

/-- Non-vacuity witnesses: in-band (500), failed, absent, and high (900) all resume; low (50) closes. -/
example : choose Judge.Thresholds.default [(key, .answer 500)] = .resume := by decide
example : choose Judge.Thresholds.default [(key, .failed)] = .resume := by decide
example : choose Judge.Thresholds.default [] = .resume := by decide
example : choose Judge.Thresholds.default [(key, .answer 900)] = .resume := by decide
example : choose Judge.Thresholds.default [(key, .answer 50)] = .close := by decide
example : answerOf Judge.Thresholds.default [(key, .answer 500)] = .progressing := by decide
example : answerOf Judge.Thresholds.default [(key, .failed)] = .progressing := by decide
example : answerOf Judge.Thresholds.default [(key, .answer 50)] = .stuck := by decide
example : ∃ p, OrchJudge.judgmentOf [(key, .answer 50)] key = .answer p ∧
    Judge.Thresholds.default.tri p = .no :=
  choose_closes_iff_low.mp (by decide)

/-! ## The audit record -/

/-- Human-readable name of an `Action` for audit records. -/
def Action.name : Action → String
  | .resume => "resume"
  | .close => "close"

/-- One judged gate-progress moment for the judge trail. -/
structure Record where
  history : List RoundResult
  answer : VbmOrchestrator.JudgeAnswer
  probability : Option Nat
  action : Action
  deriving DecidableEq, Repr

/-- Build the audit record for one judged gate-progress check. -/
def recordOf (t : Judge.Thresholds) (history : List RoundResult) (js : List (String × Judge.Judgment)) : Record :=
  { history := history
    answer := answerOf t js
    probability := match OrchJudge.judgmentOf js key with | .answer p => some p | .failed => none
    action := choose t js }

theorem record_action (t : Judge.Thresholds) (history : List RoundResult) (js : List (String × Judge.Judgment)) :
    (recordOf t history js).action = table (recordOf t history js).answer := by
  unfold recordOf answerOf choose OrchWait.answerOf
  cases OrchWait.resolve t js <;> rfl

theorem record_history (t : Judge.Thresholds) (history : List RoundResult) (js : List (String × Judge.Judgment)) :
    (recordOf t history js).history = history := rfl

theorem record_failed (t : Judge.Thresholds) (history : List RoundResult) (js : List (String × Judge.Judgment))
    (h : OrchJudge.judgmentOf js key = .failed) : (recordOf t history js).probability = none := by
  simp [recordOf, h]

/-- Encode one audit record as `{"gate_progress": {...}}`. -/
def Record.toJson (r : Record) : Json :=
  Json.mkObj [("gate_progress", Json.mkObj
    [("rounds", (r.history.length : Json)),
     ("history", historyToJson r.history),
     ("answer", Json.str (ProcProgress.answerName r.answer)),
     ("probability", ProcProgress.optNat r.probability),
     ("action", Json.str r.action.name)])]

example : (recordOf Judge.Thresholds.default [⟨1, false, ["tier1:lint"], some 120⟩] [(key, .failed)]).probability = none ∧
    (recordOf Judge.Thresholds.default [⟨1, false, ["tier1:lint"], some 120⟩] [(key, .failed)]).action = .resume := by
  decide

/-! ## The default-off switch (`gate_progress` / `LUNG_GATE_PROGRESS`) -/

/-- Profile key `gate_progress`: default OFF (`false`); `true` only for JSON `true` or `1`. -/
def profileSwitch (prof : Json) : Bool :=
  match (prof.getObjVal? "gate_progress").toOption with
  | some (.bool b) => b
  | some (.num n) => n == 1
  | _ => false

/-- Env switch `LUNG_GATE_PROGRESS=1`: default OFF. -/
def enabledOf (v : Option String) : Bool := if v = some "1" then true else false

/-- **Gate round bound under `gate_progress`**: when `enabled = true` (or no gate was asked), there is no round cap (`none`);
when `enabled = false` and a gate was asked, the legacy `legacyRounds` bound applies. -/
def gateRoundsOf (enabled asked : Bool) (legacyRounds : Nat) : Option Nat :=
  if !asked || enabled then none else some legacyRounds

theorem gateRoundsOf_on_unbounded (asked : Bool) (legacyRounds : Nat) :
    gateRoundsOf true asked legacyRounds = none := by
  cases asked <;> rfl

theorem gateRoundsOf_off_legacy (legacyRounds : Nat) :
    gateRoundsOf false true legacyRounds = some legacyRounds := rfl

theorem gateRoundsOf_unasked (enabled : Bool) (legacyRounds : Nat) :
    gateRoundsOf enabled false legacyRounds = none := rfl

theorem profileSwitch_empty : profileSwitch (Json.mkObj []) = false := rfl
theorem enabledOf_none : enabledOf none = false := rfl

example : profileSwitch (Json.mkObj [("gate_progress", Json.bool true)]) = true := by decide
example : profileSwitch (Json.mkObj [("gate_progress", Json.bool false)]) = false := by decide
example : enabledOf (some "1") = true ∧ enabledOf (some "0") = false := by decide
example : gateRoundsOf true true 6 = none ∧ gateRoundsOf false true 6 = some 6 := by decide

end GateProgress
end LungSpec
