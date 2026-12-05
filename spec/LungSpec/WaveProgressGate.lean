module

/-! # LungSpec.WaveProgressGate: deterministic anti-spin gate & wave-review truth table (decision 0085)

STATUS: unwired (spec lands first; `StewardRun` wires it in a follow-up commit).

Prevents autonomous initiatives from spinning indefinitely in spec-only waves when Key Results are
flat and nothing is being wired into runtime/product code (`impl/`, `web/`, `ui/`, `gateway/`,
`cloud/`, `pool/`, `substrate/`).

**Code decides; a model judges; fail closed.**
- `waveProductive w`: `w.krMoved || w.wiredTouch`.
- `unproductiveStreak history`: number of consecutive trailing unproductive waves (newest first).
- `decideNextWave reviewAfter history judgeVerdict`:
  - If `unproductiveStreak history < reviewAfter` (and `reviewAfter > 0`), proceed with `.planNormal`.
  - Otherwise, code halts blind planning and applies the truth table over `Option WaveJudgeVerdict`:
    - `some .advancingKr`          => `.planNormal`
    - `some .wiringNeeded`         => `.planWiringOnly`
    - `some .speculativeSpin`      => `.pauseAndAsk .speculativeSpin`
    - `some .missingExternalInput` => `.pauseAndAsk .missingExternalInput`
    - `none` (judge unavailable)   => `.pauseAndAsk .judgeUnavailable` (fail closed!)
-/

@[expose] public section

namespace LungSpec.WaveProgressGate

/-- Summary facts for one completed wave of an initiative (derived from Postgres KRs + git diff). -/
structure WaveSummary where
  /-- True iff at least one Key Result of the initiative's Goal improved during this wave. -/
  krMoved : Bool
  /-- True iff at least one landed commit in this wave touched runtime/product code (not spec/docs only). -/
  wiredTouch : Bool
  deriving DecidableEq, Repr

/-- Typed answer from the wave-boundary Judge model (decision 0026). -/
inductive WaveJudgeVerdict where
  | advancingKr
  | wiringNeeded
  | speculativeSpin
  | missingExternalInput
  deriving DecidableEq, Repr

/-- Reason code attached to the 7-part Owner Ask when the gate pauses an initiative. -/
inductive PauseReason where
  | speculativeSpin
  | missingExternalInput
  | judgeUnavailable
  deriving DecidableEq, Repr

/-- Deterministic steward decision for the initiative's next wave. -/
inductive WaveDecision where
  | planNormal
  | planWiringOnly
  | pauseAndAsk (reason : PauseReason)
  deriving DecidableEq, Repr

/-- Whether a completed wave demonstrated measurable KR or wiring progress. -/
def waveProductive (w : WaveSummary) : Bool :=
  w.krMoved || w.wiredTouch

/-- Count consecutive unproductive waves starting from the most recent wave (`history` is newest-first). -/
def unproductiveStreak : List WaveSummary → Nat
  | [] => 0
  | w :: rest => if waveProductive w then 0 else 1 + unproductiveStreak rest

/-- Truth table turning a Judge verdict (or `none` when unreachable/undecodable) into a `WaveDecision`.
    Fails closed on `none`. -/
def verdictToDecision : Option WaveJudgeVerdict → WaveDecision
  | some .advancingKr => .planNormal
  | some .wiringNeeded => .planWiringOnly
  | some .speculativeSpin => .pauseAndAsk .speculativeSpin
  | some .missingExternalInput => .pauseAndAsk .missingExternalInput
  | none => .pauseAndAsk .judgeUnavailable

/-- Decide how the steward may plan the next wave for an initiative.
    `history` is newest-first; `reviewAfter` is the number of consecutive unproductive waves that
    triggers mandatory Judge review (e.g. `2`). -/
def decideNextWave (reviewAfter : Nat) (history : List WaveSummary)
    (judge : Option WaveJudgeVerdict) : WaveDecision :=
  if unproductiveStreak history < reviewAfter then
    .planNormal
  else
    verdictToDecision judge

/-! ## Proved properties -/

/-- A productive latest wave always resets the unproductive streak to `0`. -/
theorem productive_resets_streak (w : WaveSummary) (rest : List WaveSummary)
    (h : waveProductive w = true) :
    unproductiveStreak (w :: rest) = 0 := by
  simp [unproductiveStreak, h]

/-- If the latest wave moved a KR or wired runtime code (and `reviewAfter > 0`),
    planning always proceeds normally without pausing or requiring Judge review. -/
theorem productive_wave_proceeds (reviewAfter : Nat) (w : WaveSummary) (rest : List WaveSummary)
    (judge : Option WaveJudgeVerdict) (hr : 0 < reviewAfter) (hp : waveProductive w = true) :
    decideNextWave reviewAfter (w :: rest) judge = .planNormal := by
  unfold decideNextWave
  rw [productive_resets_streak w rest hp]
  simp [hr]

/-- Fail-closed theorem: once `unproductiveStreak history ≥ reviewAfter`, an unavailable/undecodable
    Judge (`none`) ALWAYS pauses the initiative and escalates to the owner — never plans blindly. -/
theorem fail_closed_on_missing_judge (reviewAfter : Nat) (history : List WaveSummary)
    (h : reviewAfter ≤ unproductiveStreak history) :
    decideNextWave reviewAfter history none = .pauseAndAsk .judgeUnavailable := by
  unfold decideNextWave
  have hnot : ¬ (unproductiveStreak history < reviewAfter) := Nat.not_lt.mpr h
  simp [hnot, verdictToDecision]

/-- Anti-spin theorem: once `unproductiveStreak history ≥ reviewAfter`, a `.speculativeSpin` verdict
    ALWAYS pauses the initiative and opens an Owner Ask. -/
theorem speculative_spin_pauses (reviewAfter : Nat) (history : List WaveSummary)
    (h : reviewAfter ≤ unproductiveStreak history) :
    decideNextWave reviewAfter history (some .speculativeSpin) = .pauseAndAsk .speculativeSpin := by
  unfold decideNextWave
  have hnot : ¬ (unproductiveStreak history < reviewAfter) := Nat.not_lt.mpr h
  simp [hnot, verdictToDecision]

/-- Wiring-needed theorem: once `unproductiveStreak history ≥ reviewAfter`, a `.wiringNeeded` verdict
    forces `.planWiringOnly` (never `.planNormal`). -/
theorem wiring_needed_forces_wiring_wave (reviewAfter : Nat) (history : List WaveSummary)
    (h : reviewAfter ≤ unproductiveStreak history) :
    decideNextWave reviewAfter history (some .wiringNeeded) = .planWiringOnly := by
  unfold decideNextWave
  have hnot : ¬ (unproductiveStreak history < reviewAfter) := Nat.not_lt.mpr h
  simp [hnot, verdictToDecision]

/-- Non-vacuity witness covering all four cases:
    1. A wired wave (`I-03`/`I-14`) proceeds normally even with `judge = none`.
    2. Two consecutive spec-only waves (`Loamis L-H7` / `lung I-12`) with `judge = none` fail closed.
    3. Two consecutive spec-only waves with `judge = some .speculativeSpin` pause & ask owner.
    4. Two consecutive spec-only waves with `judge = some .wiringNeeded` force a wiring-only wave. -/
theorem witness_wave_progress_gate :
    let wired : WaveSummary := ⟨false, true⟩
    let specOnly : WaveSummary := ⟨false, false⟩
    decideNextWave 2 [wired, specOnly, specOnly] none = .planNormal ∧
    decideNextWave 2 [specOnly, specOnly, wired] none = .pauseAndAsk .judgeUnavailable ∧
    decideNextWave 2 [specOnly, specOnly] (some .speculativeSpin) = .pauseAndAsk .speculativeSpin ∧
    decideNextWave 2 [specOnly, specOnly] (some .wiringNeeded) = .planWiringOnly := by
  decide

end LungSpec.WaveProgressGate

end
