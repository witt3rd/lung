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

/-! ## Extended anti-spin gate: plumbing/docs-only waves without route/API/KR progress -/

/-- Extended summary facts for one completed wave, distinguishing genuine route/API/KR progress
    from plumbing-only or docs-only churn (decision 0085 extension). -/
structure WaveProgress where
  /-- True iff at least one Key Result of the initiative's Goal improved during this wave. -/
  krMoved : Bool
  /-- True iff at least one landed commit in this wave delivered route or API progress. -/
  routeApiTouch : Bool
  /-- True iff the wave touched only internal plumbing, scripts, or documentation. -/
  plumbingOrDocsOnly : Bool
  deriving DecidableEq, Repr

/-- Project `WaveProgress` onto the base `WaveSummary` where only KR or non-plumbing/docs
    route/API progress counts as `wiredTouch`. -/
def WaveProgress.toWaveSummary (w : WaveProgress) : WaveSummary :=
  ⟨w.krMoved, w.routeApiTouch && !w.plumbingOrDocsOnly⟩

/-- Whether a completed wave demonstrated measurable KR or route/API progress.
    Plumbing/docs-only waves without KR movement return `false`. -/
def waveHasProgress (w : WaveProgress) : Bool :=
  w.krMoved || (w.routeApiTouch && !w.plumbingOrDocsOnly)

/-- Count consecutive waves without route/API/KR progress starting from the most recent wave
    (`history` is newest-first). -/
def noProgressStreak : List WaveProgress → Nat
  | [] => 0
  | w :: rest => if waveHasProgress w then 0 else 1 + noProgressStreak rest

/-- Extended anti-spin gate: halts automatic `.planNormal` once `noProgressStreak history ≥ reviewAfter`
    (e.g. `≥ 2` consecutive plumbing/docs-only waves without route/API/KR progress). -/
def decideNextWaveProgress (reviewAfter : Nat) (history : List WaveProgress)
    (judge : Option WaveJudgeVerdict) : WaveDecision :=
  if noProgressStreak history < reviewAfter then
    .planNormal
  else
    verdictToDecision judge

theorem noProgressStreak_eq_unproductiveStreak (history : List WaveProgress) :
    noProgressStreak history = unproductiveStreak (history.map WaveProgress.toWaveSummary) := by
  induction history with
  | nil => rfl
  | cons w rest ih =>
    simp [noProgressStreak, unproductiveStreak, waveHasProgress, waveProductive,
      WaveProgress.toWaveSummary, ih]

theorem decideNextWaveProgress_eq_decideNextWave (reviewAfter : Nat)
    (history : List WaveProgress) (judge : Option WaveJudgeVerdict) :
    decideNextWaveProgress reviewAfter history judge =
      decideNextWave reviewAfter (history.map WaveProgress.toWaveSummary) judge := by
  simp [decideNextWaveProgress, decideNextWave, noProgressStreak_eq_unproductiveStreak]

/-- A plumbing/docs-only wave without KR movement never counts as progress. -/
theorem plumbing_docs_only_unproductive (w : WaveProgress)
    (hkr : w.krMoved = false) (hpd : w.plumbingOrDocsOnly = true) :
    waveHasProgress w = false := by
  simp [waveHasProgress, hkr, hpd]

/-- A wave with no KR movement and no route/API touch never counts as progress. -/
theorem no_route_api_kr_unproductive (w : WaveProgress)
    (hkr : w.krMoved = false) (hra : w.routeApiTouch = false) :
    waveHasProgress w = false := by
  simp [waveHasProgress, hkr, hra]

/-- A wave that moved a KR or delivered non-plumbing/docs route/API progress resets the streak to `0`
    and proceeds with `.planNormal` when `reviewAfter > 0`. -/
theorem progress_wave_proceeds (reviewAfter : Nat) (w : WaveProgress) (rest : List WaveProgress)
    (judge : Option WaveJudgeVerdict) (hr : 0 < reviewAfter) (hp : waveHasProgress w = true) :
    decideNextWaveProgress reviewAfter (w :: rest) judge = .planNormal := by
  have hp' : waveProductive w.toWaveSummary = true := by
    simpa [waveProductive, waveHasProgress, WaveProgress.toWaveSummary] using hp
  rw [decideNextWaveProgress_eq_decideNextWave, List.map_cons]
  exact productive_wave_proceeds reviewAfter w.toWaveSummary (rest.map WaveProgress.toWaveSummary)
    judge hr hp'

/-- Two or more consecutive plumbing/docs-only waves without KR progress (or without route/API/KR
    progress) produce `noProgressStreak ≥ 2`. -/
theorem two_plumbing_docs_waves_streak (w₁ w₂ : WaveProgress) (rest : List WaveProgress)
    (h₁ : waveHasProgress w₁ = false) (h₂ : waveHasProgress w₂ = false) :
    2 ≤ noProgressStreak (w₁ :: w₂ :: rest) := by
  simp [noProgressStreak, h₁, h₂]
  omega

/-- Once `noProgressStreak history ≥ reviewAfter` (e.g. `≥ 2` consecutive plumbing/docs-only waves),
    an unavailable Judge (`none`) fails closed with `.pauseAndAsk .judgeUnavailable`. -/
theorem plumbing_docs_streak_fails_closed (reviewAfter : Nat) (history : List WaveProgress)
    (h : reviewAfter ≤ noProgressStreak history) :
    decideNextWaveProgress reviewAfter history none = .pauseAndAsk .judgeUnavailable := by
  rw [decideNextWaveProgress_eq_decideNextWave]
  apply fail_closed_on_missing_judge
  simpa [noProgressStreak_eq_unproductiveStreak] using h

/-- Once `noProgressStreak history ≥ reviewAfter`, `.speculativeSpin` pauses and asks the owner. -/
theorem plumbing_docs_streak_speculative_spin_pauses (reviewAfter : Nat)
    (history : List WaveProgress) (h : reviewAfter ≤ noProgressStreak history) :
    decideNextWaveProgress reviewAfter history (some .speculativeSpin) =
      .pauseAndAsk .speculativeSpin := by
  rw [decideNextWaveProgress_eq_decideNextWave]
  apply speculative_spin_pauses
  simpa [noProgressStreak_eq_unproductiveStreak] using h

/-- Once `noProgressStreak history ≥ reviewAfter`, `.missingExternalInput` pauses and asks the owner. -/
theorem plumbing_docs_streak_missing_input_pauses (reviewAfter : Nat)
    (history : List WaveProgress) (h : reviewAfter ≤ noProgressStreak history) :
    decideNextWaveProgress reviewAfter history (some .missingExternalInput) =
      .pauseAndAsk .missingExternalInput := by
  unfold decideNextWaveProgress
  have hnot : ¬ (noProgressStreak history < reviewAfter) := Nat.not_lt.mpr h
  simp [hnot, verdictToDecision]

/-- Non-vacuity witness for the extended plumbing/docs-only anti-spin gate:
    1. A route/API wave resets a prior plumbing/docs-only streak and proceeds normally.
    2. A KR-moved wave resets a prior plumbing/docs-only streak and proceeds normally.
    3. A single plumbing/docs-only wave after a route/API wave still proceeds (`streak = 1 < 2`).
    4. Two consecutive plumbing/docs-only waves without route/API/KR progress halt:
       - `none` fails closed (`.pauseAndAsk .judgeUnavailable`)
       - `some .speculativeSpin` pauses (`.pauseAndAsk .speculativeSpin`)
       - `some .missingExternalInput` pauses (`.pauseAndAsk .missingExternalInput`)
       - `some .wiringNeeded` forces `.planWiringOnly`. -/
theorem witness_plumbing_docs_anti_spin :
    let routeApi : WaveProgress := ⟨false, true, false⟩
    let krWave : WaveProgress := ⟨true, false, true⟩
    let plumbingOnly : WaveProgress := ⟨false, false, true⟩
    let docsOnly : WaveProgress := ⟨false, false, true⟩
    decideNextWaveProgress 2 [routeApi, plumbingOnly, docsOnly] none = .planNormal ∧
    decideNextWaveProgress 2 [krWave, plumbingOnly, docsOnly] none = .planNormal ∧
    decideNextWaveProgress 2 [plumbingOnly, routeApi] none = .planNormal ∧
    decideNextWaveProgress 2 [plumbingOnly, docsOnly, routeApi] none =
      .pauseAndAsk .judgeUnavailable ∧
    decideNextWaveProgress 2 [plumbingOnly, docsOnly] (some .speculativeSpin) =
      .pauseAndAsk .speculativeSpin ∧
    decideNextWaveProgress 2 [plumbingOnly, docsOnly] (some .missingExternalInput) =
      .pauseAndAsk .missingExternalInput ∧
    decideNextWaveProgress 2 [plumbingOnly, docsOnly] (some .wiringNeeded) = .planWiringOnly := by
  decide

end LungSpec.WaveProgressGate

end
