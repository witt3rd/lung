import LeanJson.Compat
import LungSpec.Judge
import LungSpec.JudgeWire
import LungSpec.OrchJudge
/-! # ProcProgress: a long command is watched, not timed

Caps audit, slice 5 (C5, C6, C7, C8): replaces the fixed wall deadlines on long-running commands (`pyMs` /
`LUNG_PY_TIMEOUT_MS`, `InterpPlan.gateCommand`'s `timeout=900`, `Feasibility.probeArgv`'s `900`, `prep_s`, `build_s`)
with one progress decision over typed process observations.

* **The command kind** (`Kind`): python strike (`strike`), verifier gate (`gate`), base probe (`probe`), project prep
  (`prep` / hook), prebuild (`build`).
* **The observations** (`Obs`): CPU-seconds delta of the process group since the previous look (`cpuMsDelta`, in ms),
  bytes written to stdout/stderr or log since the previous look (`bytesDelta`), ms since the last byte (`sinceByteMs`),
  live descendants (`descendants`), resident memory (`rssKb`, in KiB), elapsed ms (`elapsedMs`), and the kind. Any
  field the boundary cannot read from `/proc` or the cgroup is `none`, encoded as JSON `null` (`optNat_none`), never a
  guess. Output text is never included.
* **The cadence** (`moment`, `due`): a doubling cadence, `(base + 1) * 2 ^ asked`, where `base` is the slowest similar
  command of the same kind observed by this process (`similar`, `slowestOf`), or when none has been seen (`similar k h = []`),
  a share of the item's remaining wall (`wallMs / wallShareDenom`), never a constant (`moment_from_wall_when_empty`,
  `moment_none_when_empty_and_no_wall`, `moment_lt`, `moment_mono_history`).
* **The question** (`key`, `wire`, `questions`): `"is this command still making progress?"` via the Judge port
  (decision 0026).
* **The truth table** (`table`, `choose`, `Session`, `step`): `stuck` ends the command ONLY after two consecutive
  confidently low (`stuck`) answers (`step_two_stuck_ends`, `step_one_stuck_waits`); a single `stuck` waits, `progressing`
  waits and resets the consecutive count (`step_progressing_resets`), and `unavailable` (a failed, unreachable, or
  unsettled judge) waits and preserves/resets safely (`table_unavailable`, `choose_failed`, `choose_band`).
* **The record** (`Record`, `Record.toJson`, `recordOf`): one typed JSON object per judged moment beside the judge's
  trail so its quality can be measured (`record_action`, `record_obs`, `record_failed`).
* **The switch** (`enabledOf`, `profileSwitch`): `proc_progress` (default OFF).

Pure: no I/O, no clock, no float, no word list. Unwired (`impl/` does not import it yet); wiring and deletion of the
five numbers follow in the wiring step. -/
namespace LungSpec
namespace ProcProgress
open LeanJson.Compat

/-! ## Command kinds and samples -/

/-- The kind of long command being watched: all five caps-audit slice 5 sites share this type. -/
inductive Kind where
  | strike
  | gate
  | probe
  | prep
  | build
  deriving DecidableEq, Repr

/-- The kind's word in the state and the audit record. -/
def Kind.name : Kind → String
  | .strike => "strike"
  | .gate => "gate"
  | .probe => "probe"
  | .prep => "prep"
  | .build => "build"

/-- One observed command duration (ms) for a given kind. -/
structure Sample where
  kind : Kind
  ms : Nat
  deriving DecidableEq, Repr

/-! ## Observations (typed `/proc` or cgroup numbers; `null` when unreadable, never prose) -/

/-- Typed process-group observations at one look; `none` for any field unreadable from `/proc` or the cgroup. -/
structure Obs where
  kind : Kind
  elapsedMs : Nat
  cpuMsDelta : Option Nat := none
  bytesDelta : Option Nat := none
  sinceByteMs : Option Nat := none
  descendants : Option Nat := none
  rssKb : Option Nat := none
  deriving DecidableEq, Repr

/-- A natural or an absence, as JSON carries it (`null` when unreadable). -/
def optNat (o : Option Nat) : Json := match o with | some n => (n : Json) | none => Json.null

/-- What the boundary cannot observe is `null`, never a guess. -/
theorem optNat_none : optNat none = Json.null := rfl

/-- A reading is the number itself. -/
theorem optNat_some (n : Nat) : optNat (some n) = (n : Json) := rfl

/-! ## The doubling cadence -/

/-- The durations of completed commands of the same kind. -/
def similar (k : Kind) (h : List Sample) : List Nat := (h.filter fun s => s.kind == k).map (·.ms)

/-- The slowest duration in a list (0 on empty). -/
def slowestOf (xs : List Nat) : Nat := xs.foldr max 0

/-- Denominator for the initial look's share of the item wall when no similar command has been seen. -/
def wallShareDenom : Nat := 4

/-- The base duration (ms) before doubling: the slowest similar command if any was observed, else a share of the item wall (`wallMs / wallShareDenom`) if `wallMs` is given (`some w` with `0 < w / wallShareDenom`), else `none`. -/
def baseMs (h : List Sample) (k : Kind) (wallMs : Option Nat) : Option Nat :=
  match similar k h with
  | [] => match wallMs with
    | some w => let share := w / wallShareDenom; if 0 < share then some share else none
    | none => none
  | xs => some (slowestOf xs)

/-- **The moment to ask the judge, the `asked`-th time** (ms since command start): `(base + 1) * 2 ^ asked`, where `base` comes from `baseMs` (history first, else share of item wall). -/
def moment (h : List Sample) (k : Kind) (wallMs : Option Nat) (asked : Nat) : Option Nat :=
  (baseMs h k wallMs).map fun b => (b + 1) * 2 ^ asked

/-- Whether the judge is due to be asked now. -/
def due (h : List Sample) (k : Kind) (wallMs : Option Nat) (asked elapsed : Nat) : Bool :=
  match moment h k wallMs asked with
  | none => false
  | some m => decide (m ≤ elapsed)

theorem baseMs_empty_none (h : List Sample) (k : Kind) (he : similar k h = []) :
    baseMs h k none = none := by
  simp [baseMs, he]

theorem moment_none_when_empty_and_no_wall (h : List Sample) (k : Kind) (a : Nat) (he : similar k h = []) :
    moment h k none a = none := by
  simp [moment, baseMs_empty_none h k he]

theorem moment_from_wall_when_empty (h : List Sample) (k : Kind) (w a : Nat)
    (he : similar k h = []) (hw : 0 < w / wallShareDenom) :
    moment h k (some w) a = some ((w / wallShareDenom + 1) * 2 ^ a) := by
  simp [moment, baseMs, he, hw]

theorem moment_pos (h : List Sample) (k : Kind) (w : Option Nat) (a m : Nat) (hm : moment h k w a = some m) :
    0 < m := by
  unfold moment at hm
  cases hb : baseMs h k w with
  | none => simp [hb] at hm
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at hm
    subst hm
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))

theorem moment_lt (h : List Sample) (k : Kind) (w : Option Nat) {a b m n : Nat} (hab : a < b)
    (hm : moment h k w a = some m) (hn : moment h k w b = some n) : m < n := by
  unfold moment at hm hn
  cases hb : baseMs h k w with
  | none => simp [hb] at hm
  | some base =>
    simp only [hb, Option.map_some, Option.some.injEq] at hm hn
    subst hm hn
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hab) (Nat.succ_pos _)

theorem le_slowestOf {x : Nat} {ys : List Nat} (hx : x ∈ ys) : x ≤ slowestOf ys := by
  induction ys with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [slowestOf, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

theorem slowestOf_mono {xs ys : List Nat} (h : ∀ x ∈ xs, x ∈ ys) : slowestOf xs ≤ slowestOf ys := by
  induction xs with
  | nil => simp [slowestOf]
  | cons x xs ih =>
    simp only [slowestOf, List.foldr_cons]
    exact Nat.max_le.mpr ⟨le_slowestOf (h x (List.mem_cons_self ..)), ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **A longer non-empty history is never earlier.** -/
theorem moment_mono_history {h h' : List Sample} (hs : ∀ s ∈ h, s ∈ h') (k : Kind) (w : Option Nat) (a : Nat)
    {x : Nat} {xs : List Nat} (hne : similar k h = x :: xs) {m m' : Nat}
    (hm : moment h k w a = some m) (hm' : moment h' k w a = some m') : m ≤ m' := by
  have hsub : ∀ y ∈ similar k h, y ∈ similar k h' := by
    intro y hy
    simp only [similar, List.mem_map, List.mem_filter] at hy ⊢
    obtain ⟨s, ⟨hsm, hk⟩, rfl⟩ := hy
    exact ⟨s, ⟨hs s hsm, hk⟩, rfl⟩
  have hne' : similar k h' ≠ [] := by
    intro he
    have hxmem : x ∈ similar k h := by rw [hne]; exact List.mem_cons_self ..
    have := hsub x hxmem
    rw [he] at this
    simp at this
  have key : slowestOf (similar k h) ≤ slowestOf (similar k h') := slowestOf_mono hsub
  unfold moment baseMs at hm hm'
  rw [hne] at hm
  cases hs' : similar k h' with
  | nil => exact absurd hs' hne'
  | cons y ys =>
    rw [hs'] at hm'
    rw [hne, hs'] at key
    simp only [Option.map_some, Option.some.injEq] at hm hm'
    subst hm hm'
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ key)

/-- Non-vacuity witnesses for cadence: history, wall share, and no wall. -/
example : moment [⟨.build, 10000⟩, ⟨.build, 30000⟩] .build (some 600000) 0 = some 30001 := by decide
example : moment [⟨.build, 30000⟩] .build (some 600000) 1 = some 60002 := by decide
example : moment [] .build (some 600000) 0 = some 150001 := by decide
example : moment [] .build none 0 = none := by decide
example : due [⟨.prep, 1000⟩] .prep none 0 1000 = false ∧ due [⟨.prep, 1000⟩] .prep none 0 1001 = true := by decide

/-! ## The question and the state -/

/-- The question's key in the Judge port. -/
def key : String := "proc_progress"

/-- **The question as the wire carries it**: one yes/no question about the running command, pure data. -/
def wire : JudgeWire.Question :=
  .noul "Given the observations of this running command (its kind, elapsed ms, CPU-ms delta since the previous look, output bytes delta since the previous look, ms since the last byte, live descendants, resident memory in KiB) and the durations of similar commands this process has seen, is this command still making progress?"
    "The command is making progress: CPU time is advancing, output bytes are being written, or live descendants are actively working."
    "The command is not making progress: CPU delta is zero or negligible, no bytes have been written for a long time, and nothing in the process group appears to be advancing."

/-- The one-question set. -/
def questions : List (String × JudgeWire.Question) := [(key, wire)]

/-- **The typed state sent to the judge**: numbers only, `null` for unreadable fields, never command output text. -/
def stateOf (o : Obs) (h : List Sample) : Json :=
  Json.mkObj
    [("kind", Json.str o.kind.name),
     ("elapsed_ms", (o.elapsedMs : Json)),
     ("cpu_ms_delta", optNat o.cpuMsDelta),
     ("bytes_delta", optNat o.bytesDelta),
     ("since_byte_ms", optNat o.sinceByteMs),
     ("descendants", optNat o.descendants),
     ("rss_kb", optNat o.rssKb),
     ("similar_durations_ms", Json.arr ((similar o.kind h).map (fun n : Nat => (n : Json))).toArray)]

/-! ## The truth table and two-consecutive-stuck rule -/

/-- What one judge answer maps to: wait or count toward stuck. -/
inductive Verdict where
  | wait
  | stuck
  deriving DecidableEq, Repr

/-- **THE TRUTH TABLE**: `stuck` only on a confidently low answer; `progressing` and `unavailable` both wait. -/
def table : VbmOrchestrator.JudgeAnswer → Verdict
  | .progressing => .wait
  | .stuck => .stuck
  | .unavailable => .wait

theorem table_unavailable : table .unavailable = .wait := rfl

theorem table_stuck_iff (a : VbmOrchestrator.JudgeAnswer) : table a = .stuck ↔ a = .stuck := by
  cases a <;> simp [table]

/-- The judge's answer from `Judge` thresholds; failed or unsettled is `unavailable`. -/
def answerOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : VbmOrchestrator.JudgeAnswer :=
  Judge.decide1 t VbmOrchestrator.JudgeAnswer.unavailable OrchJudge.row (OrchJudge.judgmentOf js key)

def choose (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : Verdict := table (answerOf t js)

theorem choose_failed (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) (h : OrchJudge.judgmentOf js key = .failed) :
    choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, table]

theorem choose_nil (t : Judge.Thresholds) : choose t [] = .wait :=
  choose_failed t [] (by simp [OrchJudge.judgmentOf])

theorem choose_band (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .unsettled) : choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, hb, OrchJudge.row, table]

theorem choose_high (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) {p : Nat}
    (h : OrchJudge.judgmentOf js key = .answer p) (hb : t.tri p = .yes) : choose t js = .wait := by
  simp [choose, answerOf, h, Judge.decide1, hb, OrchJudge.row, table]

theorem choose_stuck (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) (h : choose t js = .stuck) :
    ∃ p, OrchJudge.judgmentOf js key = .answer p ∧ t.tri p = .no := by
  unfold choose answerOf at h
  cases hj : OrchJudge.judgmentOf js key with
  | failed => simp [hj, Judge.decide1, table] at h
  | answer p =>
    refine ⟨p, rfl, ?_⟩
    cases hb : t.tri p <;> simp [hj, Judge.decide1, hb, OrchJudge.row, table] at h ⊢

/-- Watch state for one running command: number of consecutive `stuck` verdicts and number of looks asked. -/
structure Watch where
  consecutiveStuck : Nat := 0
  asked : Nat := 0
  deriving DecidableEq, Repr

/-- Action after one judge look. -/
inductive Action where
  | waitMore
  | endTimedOut
  deriving DecidableEq, Repr

/-- **Step the watch on a judge answer**: `stuck` needs TWO consecutive `stuck` verdicts (`consecutiveStuck ≥ 1` before this one) to return `endTimedOut`; a single `stuck` increments `consecutiveStuck` and waits; `progressing` resets `consecutiveStuck` to 0 and waits; `unavailable` waits without changing `consecutiveStuck` or ending the command. -/
def step (w : Watch) (a : VbmOrchestrator.JudgeAnswer) : Watch × Action :=
  match table a with
  | .wait =>
    let nextStuck := match a with | .progressing => 0 | _ => w.consecutiveStuck
    ({ consecutiveStuck := nextStuck, asked := w.asked + 1 }, .waitMore)
  | .stuck =>
    if w.consecutiveStuck ≥ 1 then
      ({ consecutiveStuck := w.consecutiveStuck + 1, asked := w.asked + 1 }, .endTimedOut)
    else
      ({ consecutiveStuck := w.consecutiveStuck + 1, asked := w.asked + 1 }, .waitMore)

/-- **One `stuck` from 0 waits.** -/
theorem step_one_stuck_waits (asked : Nat) :
    step { consecutiveStuck := 0, asked } .stuck = ({ consecutiveStuck := 1, asked := asked + 1 }, .waitMore) := rfl

/-- **Two consecutive `stuck` verdicts end the command.** -/
theorem step_two_stuck_ends (w : Watch) (h : w.consecutiveStuck ≥ 1) :
    (step w .stuck).2 = .endTimedOut := by
  simp [step, table, h]

/-- **Ending requires `stuck` and prior `consecutiveStuck ≥ 1`.** -/
theorem step_end_iff (w : Watch) (a : VbmOrchestrator.JudgeAnswer) :
    (step w a).2 = .endTimedOut ↔ a = .stuck ∧ w.consecutiveStuck ≥ 1 := by
  cases a <;> simp [step, table]
  split <;> simp_all

/-- **`unavailable` never ends the command.** -/
theorem step_unavailable_waits (w : Watch) : (step w .unavailable).2 = .waitMore := rfl

/-- **`progressing` resets the consecutive-stuck count to zero.** -/
theorem step_progressing_resets (w : Watch) : (step w .progressing).1.consecutiveStuck = 0 := rfl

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

def answerName : VbmOrchestrator.JudgeAnswer → String
  | .progressing => "progressing"
  | .stuck => "stuck"
  | .unavailable => "unavailable"

def Action.name : Action → String
  | .waitMore => "wait"
  | .endTimedOut => "end"

/-- One judged moment of a watched command. -/
structure Record where
  obs : Obs
  asked : Nat
  answer : VbmOrchestrator.JudgeAnswer
  probability : Option Nat
  action : Action
  consecutiveStuck : Nat
  deriving DecidableEq, Repr

/-- Build the audit record for one judged moment. -/
def recordOf (t : Judge.Thresholds) (o : Obs) (w : Watch) (js : List (String × Judge.Judgment)) : Record :=
  let ans := answerOf t js
  let (w', act) := step w ans
  { obs := o
    asked := w.asked
    answer := ans
    probability := match OrchJudge.judgmentOf js key with | .answer p => some p | .failed => none
    action := act
    consecutiveStuck := w'.consecutiveStuck }

theorem record_action (t : Judge.Thresholds) (o : Obs) (w : Watch) (js : List (String × Judge.Judgment)) :
    (recordOf t o w js).action = (step w (recordOf t o w js).answer).2 := rfl

theorem record_obs (t : Judge.Thresholds) (o : Obs) (w : Watch) (js : List (String × Judge.Judgment)) :
    (recordOf t o w js).obs = o := rfl

theorem record_failed (t : Judge.Thresholds) (o : Obs) (w : Watch) (js : List (String × Judge.Judgment))
    (h : OrchJudge.judgmentOf js key = .failed) : (recordOf t o w js).probability = none := by
  simp [recordOf, h]

/-- One JSON line `{"proc_progress": {...}}` for the judge trail. -/
def Record.toJson (r : Record) : Json :=
  Json.mkObj [("proc_progress", Json.mkObj
    [("kind", Json.str r.obs.kind.name),
     ("elapsed_ms", (r.obs.elapsedMs : Json)),
     ("cpu_ms_delta", optNat r.obs.cpuMsDelta),
     ("bytes_delta", optNat r.obs.bytesDelta),
     ("since_byte_ms", optNat r.obs.sinceByteMs),
     ("descendants", optNat r.obs.descendants),
     ("rss_kb", optNat r.obs.rssKb),
     ("asked", (r.asked : Json)),
     ("answer", Json.str (answerName r.answer)),
     ("probability", optNat r.probability),
     ("action", Json.str r.action.name),
     ("consecutive_stuck", (r.consecutiveStuck : Json))])]

/-! ## The default-off switch (`proc_progress`) -/

/-- Profile key `proc_progress`: default OFF (`false`); `true` only for JSON `true` or `1`. -/
def profileSwitch (prof : Json) : Bool :=
  match (prof.getObjVal? "proc_progress").toOption with
  | some (.bool b) => b
  | some (.num n) => n == 1
  | _ => false

/-- Env switch `LUNG_PROC_PROGRESS=1`: default OFF. -/
def enabledOf (v : Option String) : Bool := if v = some "1" then true else false

theorem profileSwitch_empty : profileSwitch (Json.mkObj []) = false := rfl
theorem enabledOf_none : enabledOf none = false := rfl
example : profileSwitch (Json.mkObj [("proc_progress", Json.bool true)]) = true := by decide
example : profileSwitch (Json.mkObj [("proc_progress", Json.bool false)]) = false := by decide
example : enabledOf (some "1") = true ∧ enabledOf (some "0") = false := by decide

end ProcProgress
end LungSpec
