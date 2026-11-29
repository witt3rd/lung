import LeanJson.Compat
import LungSpec.Judge
import LungSpec.JudgeWire
import LungSpec.OrchJudge
import LungSpec.ProcProgress
/-! # AgentProgress: the agent attempt is watched, not timed (`wall_s`)

Caps audit, slice 6 (C4: `wall_s` in `impl/Lung/WorkMain.lean` and `spec/LungSpec/WorkLaunch.lean`): replaces the fixed
per-attempt wall deadline with a progress decision over the typed facts the worker already writes, reusing
`ProcProgress.table` and `ProcProgress.step`.

* **The observations** (`Obs`): elapsed ms since the attempt started (`elapsedMs`), the journal's last entry time
  (`journalLastMs`, epoch ms or relative ms), count of model calls since the previous look (`callsDelta`), count of tool
  results since the previous look (`toolResultsDelta`), the `.beat` file's last update time (`beatMs`, epoch ms or
  relative ms), spend since the previous look in picodollars (`spentPicoDelta`), and whether the attempt's process group
  lives (`alive`). Any field the boundary cannot read is `none`, encoded as JSON `null` (`ProcProgress.optNat`,
  `optBool_none`), never a guess.
* **The cadence** (`moment`, `due`): a doubling cadence reusing `ProcProgress`'s cadence shape `(base + 1) * 2 ^ asked`,
  where `base` is the slowest completed attempt observed by this item (`slowestOf`), or when none has been seen (`[]`),
  a share of the item's remaining wall (`wallMs / ProcProgress.wallShareDenom`), never a constant (`moment_from_wall_when_empty`,
  `moment_none_when_empty_and_no_wall`, `moment_lt`, `moment_mono_history`).
* **The question** (`key`, `wire`, `questions`): `"has this attempt made progress since the previous look?"` via the
  Judge port (decision 0026).
* **The truth table** (`table`, `answerOf`, `choose`, `step`): reuses `ProcProgress.table` and `ProcProgress.step` directly
  (`table_eq_proc`, `table_unavailable`, `choose_failed`, `choose_band`, `choose_high`, `choose_stuck`,
  `step_one_stuck_waits`, `step_two_stuck_ends`, `step_end_iff`, `step_unavailable_waits`, `step_progressing_resets`).
  `stuck` ends THAT attempt (with a report, as `timeout` does now, so the orchestrator still judges and retries); an
  unreachable or unsettled judge waits.
* **The ceiling when on** (`attemptWall`): when `attempt_progress` is ON, `wall_s` is not passed and `$2` of `WorkLaunch`
  is the item's remaining wall (`orchestrate_wall_s` / remaining seconds), never `wall_s` (`attemptWall_on`,
  `attemptWall_off`).
* **The record** (`Record`, `Record.toJson`, `recordOf`): one typed JSON object per judged moment beside the judge's
  trail so its quality can be measured (`record_action`, `record_obs`, `record_failed`).
* **The switch** (`profileSwitch`, `enabledOf`): `attempt_progress` (default OFF).

Pure: no I/O, no clock, no float, no word list. Unwired (`impl/` does not import it yet); wiring and deletion of
`wall_s` follow in the wiring step. -/
namespace LungSpec
namespace AgentProgress
open LeanJson.Compat

/-! ## Observations (typed journal, beat, spend, process-group liveness; `null` when unreadable) -/

/-- Typed observations of one running agent attempt at one look; `none` for any field the boundary cannot read. -/
structure Obs where
  elapsedMs : Nat
  journalLastMs : Option Nat := none
  callsDelta : Option Nat := none
  toolResultsDelta : Option Nat := none
  beatMs : Option Nat := none
  spentPicoDelta : Option Nat := none
  alive : Option Bool := none
  deriving DecidableEq, Repr

/-- A boolean or an absence, as JSON carries it (`null` when unreadable). -/
def optBool (o : Option Bool) : Json := match o with | some b => Json.bool b | none => Json.null

/-- What the boundary cannot observe is `null`, never a guess. -/
theorem optBool_none : optBool none = Json.null := rfl

/-- A reading is the boolean itself. -/
theorem optBool_some (b : Bool) : optBool (some b) = Json.bool b := rfl

/-! ## The doubling cadence (from observed attempt durations or item remaining wall, never a constant) -/

/-- The slowest duration in a list of completed attempt durations (ms). -/
def slowestOf (xs : List Nat) : Nat := ProcProgress.slowestOf xs

/-- The base duration (ms) before doubling: the slowest completed attempt if any was observed, else a share of the item's remaining wall (`wallMs / ProcProgress.wallShareDenom`), else `none`. -/
def baseMs (historyMs : List Nat) (wallMs : Option Nat) : Option Nat :=
  match historyMs with
  | [] => match wallMs with
    | some w => let share := w / ProcProgress.wallShareDenom; if 0 < share then some share else none
    | none => none
  | xs => some (slowestOf xs)

/-- **The moment to ask the judge, the `asked`-th time** (ms since attempt start): `(base + 1) * 2 ^ asked`. -/
def moment (historyMs : List Nat) (wallMs : Option Nat) (asked : Nat) : Option Nat :=
  (baseMs historyMs wallMs).map fun b => (b + 1) * 2 ^ asked

/-- Whether the judge is due to be asked now. -/
def due (historyMs : List Nat) (wallMs : Option Nat) (asked elapsed : Nat) : Bool :=
  match moment historyMs wallMs asked with
  | none => false
  | some m => decide (m ≤ elapsed)

theorem baseMs_empty_none : baseMs [] none = none := rfl

theorem moment_none_when_empty_and_no_wall (a : Nat) : moment [] none a = none := rfl

theorem moment_from_wall_when_empty (w a : Nat) (hw : 0 < w / ProcProgress.wallShareDenom) :
    moment [] (some w) a = some ((w / ProcProgress.wallShareDenom + 1) * 2 ^ a) := by
  simp [moment, baseMs, hw]

theorem moment_pos (h : List Nat) (w : Option Nat) (a m : Nat) (hm : moment h w a = some m) : 0 < m := by
  unfold moment at hm
  cases hb : baseMs h w with
  | none => simp [hb] at hm
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at hm
    subst hm
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))

theorem moment_lt (h : List Nat) (w : Option Nat) {a b m n : Nat} (hab : a < b)
    (hm : moment h w a = some m) (hn : moment h w b = some n) : m < n := by
  unfold moment at hm hn
  cases hb : baseMs h w with
  | none => simp [hb] at hm
  | some base =>
    simp only [hb, Option.map_some, Option.some.injEq] at hm hn
    subst hm hn
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hab) (Nat.succ_pos _)

/-- **A longer non-empty history is never earlier.** -/
theorem moment_mono_history {h h' : List Nat} (hs : ∀ x ∈ h, x ∈ h') (w : Option Nat) (a : Nat)
    {x : Nat} {xs : List Nat} (hne : h = x :: xs) {m m' : Nat}
    (hm : moment h w a = some m) (hm' : moment h' w a = some m') : m ≤ m' := by
  have hne' : h' ≠ [] := by
    intro he
    have hxmem : x ∈ h := by rw [hne]; exact List.mem_cons_self ..
    have := hs x hxmem
    rw [he] at this
    simp at this
  have key : slowestOf h ≤ slowestOf h' := ProcProgress.slowestOf_mono hs
  unfold moment baseMs at hm hm'
  rw [hne] at hm
  cases hs' : h' with
  | nil => exact absurd hs' hne'
  | cons y ys =>
    rw [hs'] at hm'
    rw [hne, hs'] at key
    simp only [Option.map_some, Option.some.injEq] at hm hm'
    subst hm hm'
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ key)

/-- Non-vacuity witnesses for cadence: history, wall share, and no wall. -/
example : moment [10000, 30000] (some 600000) 0 = some 30001 := by decide
example : moment [30000] (some 600000) 1 = some 60002 := by decide
example : moment [] (some 600000) 0 = some 150001 := by decide
example : moment [] none 0 = none := by decide
example : due [1000] none 0 1000 = false ∧ due [1000] none 0 1001 = true := by decide

/-! ## The question and the state -/

/-- The question's key in the Judge port. -/
def key : String := "attempt_progress"

/-- **The question as the wire carries it**: one yes/no question about the running agent attempt, pure data. -/
def wire : JudgeWire.Question :=
  .noul "Given the observations of this running agent attempt (elapsed ms, journal's last entry time, model calls since the previous look, tool results since the previous look, .beat file time, spend in picodollars since the previous look, whether the process group lives) and the durations of previous attempts, has this attempt made progress since the previous look?"
    "The attempt has made progress: new model calls, tool results, journal entries, heartbeat updates, or spend occurred since the previous look while the process group is alive."
    "The attempt has not made progress: no new calls, tool results, journal updates, heartbeat updates, or spend occurred since the previous look."

/-- The one-question set. -/
def questions : List (String × JudgeWire.Question) := [(key, wire)]

/-- **The typed state sent to the judge**: typed numbers and booleans only, `null` for unreadable fields, never prose. -/
def stateOf (o : Obs) (historyMs : List Nat) : Json :=
  Json.mkObj
    [("elapsed_ms", (o.elapsedMs : Json)),
     ("journal_last_ms", ProcProgress.optNat o.journalLastMs),
     ("calls_delta", ProcProgress.optNat o.callsDelta),
     ("tool_results_delta", ProcProgress.optNat o.toolResultsDelta),
     ("beat_ms", ProcProgress.optNat o.beatMs),
     ("spent_pico_delta", ProcProgress.optNat o.spentPicoDelta),
     ("alive", optBool o.alive),
     ("previous_attempts_ms", Json.arr (historyMs.map (fun n : Nat => (n : Json))).toArray)]

/-! ## The truth table and two-consecutive-stuck rule (reused from `ProcProgress`) -/

/-- **THE TRUTH TABLE**: reuses `ProcProgress.table` directly; `stuck` only on a confidently low answer, `progressing` and `unavailable` wait. -/
abbrev table : VbmOrchestrator.JudgeAnswer → ProcProgress.Verdict := ProcProgress.table

theorem table_eq_proc : table = ProcProgress.table := rfl
theorem table_unavailable : table .unavailable = .wait := ProcProgress.table_unavailable

/-- The judge's answer from `Judge` thresholds; failed or unsettled is `unavailable`. -/
def answerOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : VbmOrchestrator.JudgeAnswer :=
  Judge.decide1 t VbmOrchestrator.JudgeAnswer.unavailable OrchJudge.row (OrchJudge.judgmentOf js key)

def choose (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : ProcProgress.Verdict := table (answerOf t js)

theorem choose_failed (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) (h : OrchJudge.judgmentOf js key = .failed) :
    choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, ProcProgress.table]

theorem choose_nil (t : Judge.Thresholds) : choose t [] = .wait :=
  choose_failed t [] (by simp [OrchJudge.judgmentOf])

theorem choose_band (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .unsettled) : choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, hb, OrchJudge.row, ProcProgress.table]

theorem choose_high (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .yes) : choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, hb, OrchJudge.row, ProcProgress.table]

theorem choose_stuck (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) (h : choose t js = .stuck) :
    ∃ p, OrchJudge.judgmentOf js key = .answer p ∧ t.tri p = .no := by
  unfold choose answerOf at h
  cases hj : OrchJudge.judgmentOf js key with
  | failed => simp [hj, Judge.decide1, ProcProgress.table] at h
  | answer p =>
    refine ⟨p, rfl, ?_⟩
    cases hb : t.tri p <;> simp [hj, Judge.decide1, hb, OrchJudge.row, ProcProgress.table] at h ⊢

/-- Step the watch on a judge answer, reusing `ProcProgress.step` directly. -/
abbrev step : ProcProgress.Watch → VbmOrchestrator.JudgeAnswer → ProcProgress.Watch × ProcProgress.Action :=
  ProcProgress.step

theorem step_one_stuck_waits (asked : Nat) :
    step { consecutiveStuck := 0, asked } .stuck = ({ consecutiveStuck := 1, asked := asked + 1 }, .waitMore) :=
  ProcProgress.step_one_stuck_waits asked

theorem step_two_stuck_ends (w : ProcProgress.Watch) (h : w.consecutiveStuck ≥ 1) :
    (step w .stuck).2 = .endTimedOut :=
  ProcProgress.step_two_stuck_ends w h

theorem step_end_iff (w : ProcProgress.Watch) (a : VbmOrchestrator.JudgeAnswer) :
    (step w a).2 = .endTimedOut ↔ a = .stuck ∧ w.consecutiveStuck ≥ 1 :=
  ProcProgress.step_end_iff w a

theorem step_unavailable_waits (w : ProcProgress.Watch) : (step w .unavailable).2 = .waitMore :=
  ProcProgress.step_unavailable_waits w

theorem step_progressing_resets (w : ProcProgress.Watch) : (step w .progressing).1.consecutiveStuck = 0 :=
  ProcProgress.step_progressing_resets w

/-- Non-vacuity witnesses: 500 (in-band) and failed both wait; first 50 (stuck) waits; second 50 (stuck) ends. -/
example : choose Judge.Thresholds.default [(key, .answer 500)] = .wait := by decide +kernel
example : choose Judge.Thresholds.default [(key, .failed)] = .wait := by decide +kernel
example : choose Judge.Thresholds.default [(key, .answer 900)] = .wait := by decide +kernel
example : choose Judge.Thresholds.default [(key, .answer 50)] = .stuck := by decide +kernel
example :
    let (w1, a1) := step {} (answerOf Judge.Thresholds.default [(key, .answer 50)])
    let (w2, a2) := step w1 (answerOf Judge.Thresholds.default [(key, .answer 50)])
    a1 = .waitMore ∧ w1.consecutiveStuck = 1 ∧ a2 = .endTimedOut ∧ w2.consecutiveStuck = 2 := by
  decide +kernel

/-! ## The audit record -/

/-- One judged moment of a watched agent attempt. -/
structure Record where
  obs : Obs
  asked : Nat
  answer : VbmOrchestrator.JudgeAnswer
  probability : Option Nat
  action : ProcProgress.Action
  consecutiveStuck : Nat
  deriving DecidableEq, Repr

/-- Build the audit record for one judged moment. -/
def recordOf (t : Judge.Thresholds) (o : Obs) (w : ProcProgress.Watch) (js : List (String × Judge.Judgment)) : Record :=
  let ans := answerOf t js
  let (w', act) := step w ans
  { obs := o
    asked := w.asked
    answer := ans
    probability := match OrchJudge.judgmentOf js key with | .answer p => some p | .failed => none
    action := act
    consecutiveStuck := w'.consecutiveStuck }

theorem record_action (t : Judge.Thresholds) (o : Obs) (w : ProcProgress.Watch) (js : List (String × Judge.Judgment)) :
    (recordOf t o w js).action = (step w (recordOf t o w js).answer).2 := rfl

theorem record_obs (t : Judge.Thresholds) (o : Obs) (w : ProcProgress.Watch) (js : List (String × Judge.Judgment)) :
    (recordOf t o w js).obs = o := rfl

theorem record_failed (t : Judge.Thresholds) (o : Obs) (w : ProcProgress.Watch) (js : List (String × Judge.Judgment))
    (h : OrchJudge.judgmentOf js key = .failed) : (recordOf t o w js).probability = none := by
  simp [recordOf, h]

/-- One JSON line `{"attempt_progress": {...}}` for the judge trail. -/
def Record.toJson (r : Record) : Json :=
  Json.mkObj [("attempt_progress", Json.mkObj
    [("elapsed_ms", (r.obs.elapsedMs : Json)),
     ("journal_last_ms", ProcProgress.optNat r.obs.journalLastMs),
     ("calls_delta", ProcProgress.optNat r.obs.callsDelta),
     ("tool_results_delta", ProcProgress.optNat r.obs.toolResultsDelta),
     ("beat_ms", ProcProgress.optNat r.obs.beatMs),
     ("spent_pico_delta", ProcProgress.optNat r.obs.spentPicoDelta),
     ("alive", optBool r.obs.alive),
     ("asked", (r.asked : Json)),
     ("answer", Json.str (ProcProgress.answerName r.answer)),
     ("probability", ProcProgress.optNat r.probability),
     ("action", Json.str r.action.name),
     ("consecutive_stuck", (r.consecutiveStuck : Json))])]

/-! ## The default-off switch (`attempt_progress`) and `$2` of `WorkLaunch` -/

/-- Profile key `attempt_progress`: default OFF (`false`); `true` only for JSON `true` or `1`. -/
def profileSwitch (prof : Json) : Bool :=
  match (prof.getObjVal? "attempt_progress").toOption with
  | some (.bool b) => b
  | some (.num n) => n == 1
  | _ => false

/-- Env switch `LUNG_ATTEMPT_PROGRESS=1`: default OFF. -/
def enabledOf (v : Option String) : Bool := if v = some "1" then true else false

/-- **The attempt wall handed as `$2` of `WorkLaunch`**: when `attempt_progress` is ON, `wall_s` is not passed and `$2` is the item's remaining wall (`remainingWallS`); when OFF, it is the legacy `wallS`. -/
def attemptWall (enabled : Bool) (remainingWallS wallS : Nat) : Nat :=
  if enabled then remainingWallS else wallS

theorem attemptWall_on (remainingWallS wallS : Nat) : attemptWall true remainingWallS wallS = remainingWallS := rfl
theorem attemptWall_off (remainingWallS wallS : Nat) : attemptWall false remainingWallS wallS = wallS := rfl

theorem profileSwitch_empty : profileSwitch (Json.mkObj []) = false := rfl
theorem enabledOf_none : enabledOf none = false := rfl
example : profileSwitch (Json.mkObj [("attempt_progress", Json.bool true)]) = true := by decide
example : profileSwitch (Json.mkObj [("attempt_progress", Json.bool false)]) = false := by decide
example : enabledOf (some "1") = true ∧ enabledOf (some "0") = false := by decide
example : attemptWall true 21600 900 = 21600 ∧ attemptWall false 21600 900 = 900 := by decide

end AgentProgress
end LungSpec
