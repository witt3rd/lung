import Lean.Data.Json
/-! # How long a run's reasoning text lives: hot, cold, expired (the reasoning log, part 3 of 3; parts 1-2: `LungSpec.ReasoningText`, `LungSpec.ReasoningLog`)

STATUS: unwired. Decision: `docs/decisions/0021-reasoning-log.md`. Design note A (`data/design-notes/reasoning-log-lifecycle.md`), confirmed by main.

The newest 100 runs of a host are **hot** (their reasoning text in full, on the host's disk). An older run's text is **cold** (compressed, one archive a day named by its hash, off the host) until its horizon:
**30 days** if the run took anything from a stranger (its reasoning may quote one), **180 days** otherwise (the owner's words, other agents', its own); then **expired**. The chain and the per-call numbers are never
tiered: nothing here names them, they stay with the journal forever. A verdict is a function of (rank, age, class) alone, a pure policy the one handler that closes a run's day only performs.

* `runClass_le`: a run lives no longer than the shortest-lived thing it read.
* `tierOf_expired_mono`: once expired, always (a run never goes back to a younger tier as it ages); `tierOf_cold_not_hot`: cold only for a run outside the hot window.

What is **not** proved: that the handler applies the verdict to every file (the suite checks it on a real directory), that the archive host keeps the bytes. -/
namespace LungSpec.ReasoningTier

inductive Tier where
  | hot
  | cold
  | expired
  deriving DecidableEq

/-- Whose words the run took in: the owner's and its own agents' (and its own), or a stranger's (an observer's), pulled by the agent. -/
inductive Class where
  | owner
  | stranger
  deriving DecidableEq

def hotRuns : Nat := 100
def strangerDays : Nat := 30
def ownerDays : Nat := 180

def horizon : Class → Nat
  | .owner => ownerDays
  | .stranger => strangerDays

/-- The class of a run is the shortest-lived of anything it read (its reasoning may quote a stranger). -/
def runClass (read : List Class) : Class := if read.contains .stranger then .stranger else .owner

theorem runClass_le (read : List Class) (c : Class) (h : c ∈ read) : horizon (runClass read) ≤ horizon c := by
  unfold runClass horizon
  split <;> cases c <;> simp_all [strangerDays, ownerDays]

/-- Where a run's reasoning text is: `rank` 0 is the newest run of the host, `age` is whole days since the run ended. -/
def tierOf (rank age : Nat) (c : Class) : Tier := if rank < hotRuns then .hot else if age < horizon c then .cold else .expired

theorem tierOf_expired_mono (rank age age' : Nat) (c : Class) (h : tierOf rank age c = .expired) (hle : age ≤ age') : tierOf rank age' c = .expired := by
  unfold tierOf at *
  by_cases h1 : rank < hotRuns
  · simp [h1] at h
  · by_cases h2 : age < horizon c
    · simp [h1, h2] at h
    · have h3 : ¬ age' < horizon c := by omega
      simp [h1, h3]

theorem tierOf_cold_not_hot (rank age : Nat) (c : Class) (h : tierOf rank age c = .cold) : hotRuns ≤ rank := by
  unfold tierOf at h
  split at h <;> simp_all

end LungSpec.ReasoningTier
