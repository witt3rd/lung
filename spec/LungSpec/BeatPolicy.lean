module

/-! # BeatPolicy: Delayed Volition, Recurring Beats, One-Shot Initiatives, and Inter-Agent Mail Guardrails

Pure, total, decidable Lean 4.36.0 specification for generic scheduled and asynchronous
agentic primitives:

1. **Quiet windows (`QuietWindow`, `inQuietWindow`, `deferPastQuiet`):**
   Supports both daytime (`startMinute < endMinute`) and wrap-around overnight windows
   (e.g. `22:00..07:00`, `startMinute = 1320`, `endMinute = 420`), with proof
   `deferPastQuiet_lands_awake` that shifting by `deferPastQuiet` always lands outside the window.
2. **Inter-agent mail guardrails (`MailGuardrails`, `decideInterAgentMail`):**
   Deterministic loop-prevention and rate/budget enforcement: refuses self-send,
   thread-hop cap, per-pair hourly/daily caps, and daily budget; enforces `defaultDelaySec`
   (default 900s = 15m) and shifts delivery past quiet hours when needed.
3. **One-shot staleness check (`StalenessVerdict`, `shouldExecuteOneShot`):**
   Executes deferred one-shot initiatives only on `.relevant`.
4. **Recurring vs one-shot rescheduling (`nextBeatAction`):**
   Recurring beats reschedule only on `.done`; one-shot beats never reschedule.

100% generic, domain- and tenant-agnostic. Pure: no I/O, no heuristics. -/

@[expose] public section

namespace LungSpec.BeatPolicy

/-- Minutes in a 24-hour day (`24 * 60 = 1440`). -/
def minutesPerDay : Nat := 1440

/-- Kind of scheduled or asynchronous agent beat. -/
inductive BeatKind where
  | recurring
  | oneShot
  | interAgentMail
  deriving DecidableEq, Repr

/-- Local-time quiet window in minutes since midnight (`0..1439`).
    If `startMinute < endMinute`, active on `[startMinute, endMinute)`.
    If `startMinute > endMinute`, wraps past midnight: `[startMinute, 1440) ∪ [0, endMinute)`.
    If `startMinute = endMinute`, empty (no quiet hours). -/
structure QuietWindow where
  startMinute : Nat
  endMinute   : Nat
  deriving DecidableEq, Repr

/-- Whether local minute `localMin` (normalized modulo 1440) falls inside quiet window `w`. -/
def inQuietWindow (w : QuietWindow) (localMin : Nat) : Bool :=
  let m := localMin % minutesPerDay
  let s := w.startMinute % minutesPerDay
  let e := w.endMinute % minutesPerDay
  if s == e then false
  else if s < e then decide (s ≤ m ∧ m < e)
  else decide (s ≤ m ∨ m < e)

/-- Exact seconds to wait from `localMin` until quiet window `w` ends (`0` if already awake). -/
def deferPastQuiet (w : QuietWindow) (localMin : Nat) : Nat :=
  if !inQuietWindow w localMin then 0
  else
    let m := localMin % minutesPerDay
    let e := w.endMinute % minutesPerDay
    let waitMin := if m ≤ e then e - m else (minutesPerDay - m) + e
    waitMin * 60

/-- Guardrails preventing infinite inter-agent mail loops and budget burn. -/
structure MailGuardrails where
  defaultDelaySec : Nat := 900    -- 15 minutes default
  maxPerHourPair  : Nat := 4
  maxPerDayPair   : Nat := 12
  maxThreadHops   : Nat := 6      -- resets to 0 on any human message in thread
  dailyBudgetPico : Nat := 0      -- 0 = unlimited
  deriving DecidableEq, Repr

/-- Typed decision for an inter-agent mail send request. -/
inductive MailDecision where
  | enqueue (delaySec : Nat) (nextHop : Nat)
  | deferQuiet (delaySec : Nat) (nextHop : Nat)
  | refuse (reason : String)
  deriving DecidableEq, Repr

/-- Decide whether to enqueue, defer past quiet hours, or refuse an inter-agent mail message. -/
def decideInterAgentMail (g : MailGuardrails) (q : Option QuietWindow) (localMin : Nat)
    (sender recipient : String) (hourCount dayCount threadHops spentPico : Nat) : MailDecision :=
  if sender == recipient then
    .refuse "self_send"
  else if threadHops >= g.maxThreadHops then
    .refuse "max_hops"
  else if hourCount >= g.maxPerHourPair then
    .refuse "rate_hour"
  else if dayCount >= g.maxPerDayPair then
    .refuse "rate_day"
  else if g.dailyBudgetPico > 0 && spentPico >= g.dailyBudgetPico then
    .refuse "budget"
  else
    let baseDelay := g.defaultDelaySec
    let deliveryMin := localMin + baseDelay / 60
    match q with
    | none => .enqueue baseDelay (threadHops + 1)
    | some w =>
      let extra := deferPastQuiet w deliveryMin
      if extra > 0 then .deferQuiet (baseDelay + extra) (threadHops + 1)
      else .enqueue baseDelay (threadHops + 1)

/-- Typed staleness verdict for a deferred one-shot initiative. -/
inductive StalenessVerdict where
  | stale
  | redundant
  | relevant
  deriving DecidableEq, Repr

/-- Execute a deferred one-shot initiative if and only if its verdict is `.relevant`. -/
def shouldExecuteOneShot : StalenessVerdict → Bool
  | .relevant => true
  | .stale | .redundant => false

/-- Whether a beat should reschedule its next wake after an execution outcome (`done` = true). -/
def shouldRescheduleBeat (kind : BeatKind) (succeeded : Bool) : Bool :=
  match kind with
  | .recurring => succeeded
  | .oneShot | .interAgentMail => false

/-! ## Proof Obligations -/

theorem decideInterAgentMail_no_self_send (g : MailGuardrails) (q : Option QuietWindow)
    (localMin : Nat) (a : String) (hc dc hops spent : Nat) :
    decideInterAgentMail g q localMin a a hc dc hops spent = .refuse "self_send" := by
  simp [decideInterAgentMail]

theorem decideInterAgentMail_hop_bound (g : MailGuardrails) (q : Option QuietWindow)
    (localMin : Nat) (sender recipient : String) (hc dc hops spent : Nat)
    (h : hops ≥ g.maxThreadHops) :
    ∃ r, decideInterAgentMail g q localMin sender recipient hc dc hops spent = .refuse r := by
  unfold decideInterAgentMail
  by_cases hs : (sender == recipient) = true
  · exact ⟨"self_send", by simp [hs]⟩
  · exact ⟨"max_hops", by simp [hs, h]⟩

theorem decideInterAgentMail_rate_bound (g : MailGuardrails) (q : Option QuietWindow)
    (localMin : Nat) (sender recipient : String) (hc dc hops spent : Nat)
    (h : hc ≥ g.maxPerHourPair ∨ dc ≥ g.maxPerDayPair) :
    ∃ r, decideInterAgentMail g q localMin sender recipient hc dc hops spent = .refuse r := by
  unfold decideInterAgentMail
  by_cases hs : (sender == recipient) = true
  · exact ⟨"self_send", by simp [hs]⟩
  · by_cases hh : g.maxThreadHops ≤ hops
    · exact ⟨"max_hops", by simp [hs, hh]⟩
    · by_cases hhc : g.maxPerHourPair ≤ hc
      · exact ⟨"rate_hour", by simp [hs, hh, hhc]⟩
      · have hdc : g.maxPerDayPair ≤ dc := by
          rcases h with h1 | h2
          · exact absurd h1 hhc
          · exact h2
        exact ⟨"rate_day", by simp [hs, hh, hhc, hdc]⟩

theorem decideInterAgentMail_budget_bound (g : MailGuardrails) (q : Option QuietWindow)
    (localMin : Nat) (sender recipient : String) (hc dc hops spent : Nat)
    (hb : g.dailyBudgetPico > 0) (hs : spent ≥ g.dailyBudgetPico) :
    ∃ r, decideInterAgentMail g q localMin sender recipient hc dc hops spent = .refuse r := by
  unfold decideInterAgentMail
  by_cases hself : (sender == recipient) = true
  · exact ⟨"self_send", by simp [hself]⟩
  · by_cases hh : g.maxThreadHops ≤ hops
    · exact ⟨"max_hops", by simp [hself, hh]⟩
    · by_cases hhc : g.maxPerHourPair ≤ hc
      · exact ⟨"rate_hour", by simp [hself, hh, hhc]⟩
      · by_cases hdc : g.maxPerDayPair ≤ dc
        · exact ⟨"rate_day", by simp [hself, hh, hhc, hdc]⟩
        · exact ⟨"budget", by simp [hself, hh, hhc, hdc, hb, hs]⟩

theorem decideInterAgentMail_delay_monotone (g : MailGuardrails) (q : Option QuietWindow)
    (localMin : Nat) (sender recipient : String) (hc dc hops spent d nh : Nat)
    (h : decideInterAgentMail g q localMin sender recipient hc dc hops spent = .enqueue d nh ∨
         decideInterAgentMail g q localMin sender recipient hc dc hops spent = .deferQuiet d nh) :
    d ≥ g.defaultDelaySec := by
  unfold decideInterAgentMail at h
  split at h
  · rcases h with h | h <;> cases h
  · split at h
    · rcases h with h | h <;> cases h
    · split at h
      · rcases h with h | h <;> cases h
      · split at h
        · rcases h with h | h <;> cases h
        · split at h
          · rcases h with h | h <;> cases h
          · cases q with
            | none =>
              simp only at h
              rcases h with h | h
              · cases h; exact Nat.le_refl _
              · cases h
            | some w =>
              simp only at h
              split at h
              · rcases h with h | h
                · cases h
                · cases h; exact Nat.le_add_right _ _
              · rcases h with h | h
                · cases h; exact Nat.le_refl _
                · cases h

theorem deferPastQuiet_lands_awake (w : QuietWindow) (localMin : Nat)
    (_hne : w.startMinute % minutesPerDay ≠ w.endMinute % minutesPerDay) :
    inQuietWindow w ((localMin + deferPastQuiet w localMin / 60) % minutesPerDay) = false := by
  by_cases hq : inQuietWindow w localMin = false
  · have hdef : deferPastQuiet w localMin = 0 := by simp [deferPastQuiet, hq]
    rw [hdef]
    simpa [inQuietWindow, Nat.mod_mod] using hq
  · have hqt : inQuietWindow w localMin = true := by cases h : inQuietWindow w localMin <;> simp_all
    have hdef : deferPastQuiet w localMin / 60 =
        if localMin % minutesPerDay ≤ w.endMinute % minutesPerDay
        then w.endMinute % minutesPerDay - localMin % minutesPerDay
        else (minutesPerDay - localMin % minutesPerDay) + w.endMinute % minutesPerDay := by
      simp [deferPastQuiet, hqt, Nat.mul_div_cancel _ (by decide : 0 < 60)]
    rw [hdef]
    have hm_lt : localMin % minutesPerDay < minutesPerDay := Nat.mod_lt _ (by decide)
    have he_lt : w.endMinute % minutesPerDay < minutesPerDay := Nat.mod_lt _ (by decide)
    have hmod : (localMin +
        if localMin % minutesPerDay ≤ w.endMinute % minutesPerDay
        then w.endMinute % minutesPerDay - localMin % minutesPerDay
        else (minutesPerDay - localMin % minutesPerDay) + w.endMinute % minutesPerDay) % minutesPerDay
        = w.endMinute % minutesPerDay := by
      by_cases hle : localMin % minutesPerDay ≤ w.endMinute % minutesPerDay
      · simp only [hle, ↓reduceIte]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : w.endMinute % minutesPerDay - localMin % minutesPerDay < minutesPerDay)]
        have : localMin % minutesPerDay + (w.endMinute % minutesPerDay - localMin % minutesPerDay) = w.endMinute % minutesPerDay := by omega
        rw [this, Nat.mod_eq_of_lt he_lt]
      · simp only [hle, ↓reduceIte]
        have h1 : (localMin + ((minutesPerDay - localMin % minutesPerDay) + w.endMinute % minutesPerDay)) % minutesPerDay
                = (localMin % minutesPerDay + ((minutesPerDay - localMin % minutesPerDay) + w.endMinute % minutesPerDay)) % minutesPerDay := by
          rw [Nat.add_mod]; conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have h2 : localMin % minutesPerDay + ((minutesPerDay - localMin % minutesPerDay) + w.endMinute % minutesPerDay)
                = minutesPerDay + w.endMinute % minutesPerDay := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt he_lt]
    rw [hmod]
    unfold inQuietWindow
    simp only [Nat.mod_mod]
    split
    · rfl
    · split
      · simp [Nat.lt_irrefl]
      · rename_i hne_se hnotlt
        have hgt : w.endMinute % minutesPerDay < w.startMinute % minutesPerDay := by
          have hneq : w.startMinute % minutesPerDay ≠ w.endMinute % minutesPerDay := by
            intro heq; apply hne_se; exact beq_iff_eq.mpr heq
          omega
        simp [Nat.not_le.mpr hgt, Nat.lt_irrefl]

theorem shouldExecuteOneShot_iff (v : StalenessVerdict) :
    shouldExecuteOneShot v = true ↔ v = .relevant := by
  cases v <;> simp [shouldExecuteOneShot]

theorem shouldRescheduleBeat_oneShot (ok : Bool) :
    shouldRescheduleBeat .oneShot ok = false := rfl

/-! ## Non-vacuity witnesses (`decide +kernel`) -/

/-- Overnight wrap-around quiet window `22:00..07:00` (`1320..420`). -/
def overnightQuiet : QuietWindow := { startMinute := 1320, endMinute := 420 }

example : inQuietWindow overnightQuiet 1380 = true := by decide +kernel   -- 23:00 is quiet
example : inQuietWindow overnightQuiet 120 = true := by decide +kernel    -- 02:00 is quiet
example : inQuietWindow overnightQuiet 420 = false := by decide +kernel   -- 07:00 is awake
example : inQuietWindow overnightQuiet 720 = false := by decide +kernel   -- 12:00 is awake

example : deferPastQuiet overnightQuiet 1380 = 8 * 3600 := by decide +kernel  -- 23:00 -> 07:00 = 8h
example : deferPastQuiet overnightQuiet 120 = 5 * 3600 := by decide +kernel   -- 02:00 -> 07:00 = 5h
example : deferPastQuiet overnightQuiet 720 = 0 := by decide +kernel          -- 12:00 -> 0s

example :
    decideInterAgentMail {} (some overnightQuiet) 720 "agent-a" "agent-b" 0 0 0 0
      = .enqueue 900 1 := by decide +kernel

example :
    decideInterAgentMail {} (some overnightQuiet) 1310 "agent-a" "agent-b" 0 0 0 0
      = .deferQuiet (900 + 535 * 60) 1 := by decide +kernel   -- 21:50 + 15m = 22:05 -> shifted to 07:00

example :
    decideInterAgentMail {} none 720 "agent-a" "agent-a" 0 0 0 0
      = .refuse "self_send" := by decide +kernel

example :
    decideInterAgentMail {} none 720 "agent-a" "agent-b" 4 0 0 0
      = .refuse "rate_hour" := by decide +kernel

example :
    decideInterAgentMail {} none 720 "agent-a" "agent-b" 0 0 6 0
      = .refuse "max_hops" := by decide +kernel

example : shouldExecuteOneShot .relevant = true := by decide +kernel
example : shouldExecuteOneShot .stale = false := by decide +kernel
example : shouldExecuteOneShot .redundant = false := by decide +kernel

end LungSpec.BeatPolicy

end
