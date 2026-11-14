import VbmDispatcher.Pool
/-! # LungSpec.WorkerOutcome: the typed outcome a worker reads off a task run
The spec of `pool/claim:236-251`, bash today (`docs/worker-survey/2-claim.md`; `docs/decisions/0024-worker-layer.md`). Inputs:
the exit of `mise exec -- scripts/task` (`$trc`), the report word (the first word of the agent's LAST `report from agent:` line,
`$fin`) and whether a `$scratch/journals/*.blocked` marker is present. Unwired: no `impl/` module imports it. Total functions.

**The precedence, exactly as the bash reads it.** (1) The report word first: `providerStall` (the word
`[failed: LungSpec.FailureKind.providerStall]` or one starting `[blocked(providerStall)`) gives `blocked providerStall`;
`needsClarification*` gives `needsClarification agentAsked`; `blocked*` gives `blocked agentBlocked`; `failed*`, `[failed*` and
the EMPTY word give `blocked agentFailed`. Any OTHER word falls through to the exit code. (2) The exit code: 0 `done`; 1 `blocked
finishCheckFailed`; 2 `blocked noChange`; 3 `needsClarification finishUnjudged`; 124 or 137 `blocked timeout`; other `blocked
taskFailed`. (3) The blocked marker overrides both, to `blocked blockedStop`. So a `done` word with a marker is `blockedStop`, and
a `done` exit with a `blocked*` word is `agentBlocked`: the word decides first, the exit code only an unrecognised word.

**Why `Result`/`Kind` and not `Pool.Outcome`/`Pool.BlockKind`.** The bash uses TEN kind words; `Pool.BlockKind`
(`VbmDispatcher/Pool.lean`, the vendored `vbm-dispatcher`) has `readOnlyPath`, `protectedPath`, `redBase`, `classExceeded`, `conflict`, `budget`, `lost`,
`depFailed`, `unplaceable`, `gateFailed g`: every one of the ten is absent, and `Pool.Outcome` has no kind on
`needsClarification`. So this module states the bash's vocabulary and ships the bridge `toPool?`, which lands the shapes
`Pool.Outcome` has and answers `none` where there is no case, rather than inventing one. `Pool.lean` is not edited.

Outside these inputs: a `done` whose head equals the base degrades to `blocked noChange`, a `done` at exit 0 has its kind set to
`verified`, `LUNG_LAND=mock` gives `landed` (and the landing failures); the `done` diff is the event's, 0 here. -/
namespace LungSpec
namespace WorkerOutcome

open VbmDispatcher.Pool (Outcome BlockKind)

/-- The report word the bash matches: the head of the agent's last report line. `none` is the empty word (no line). -/
inductive Report
  | none          -- "" (the empty word)
  | providerStall -- "[failed: LungSpec.FailureKind.providerStall]"… or "[blocked(providerStall)"…
  | asked         -- "needsClarification"…
  | blockedWord   -- "blocked"…
  | failed        -- "failed"… or "[failed"…
  | other         -- any other word: the exit code decides
  deriving DecidableEq, Repr

/-- The bash's `$k`: why the run ended as it did. -/
inductive Kind
  | finishCheckFailed | noChange | finishUnjudged | timeout | taskFailed
  | providerStall | agentAsked | agentBlocked | agentFailed | blockedStop
  deriving DecidableEq, Repr

/-- The bash's `$o` with `$k`: the shape of `Pool.Outcome`, in the bash's vocabulary. -/
inductive Result
  | done (diff : Nat)
  | needsClarification (k : Kind)
  | blocked (k : Kind)
  deriving DecidableEq, Repr

/-- The exit of the task, mapped: 0 done, 1 the check failed, 2 nothing changed, 3 could not judge, 124/137 timeout. -/
def byExit (trc : Nat) : Result :=
  match trc with
  | 0 => .done 0
  | 1 => .blocked .finishCheckFailed
  | 2 => .blocked .noChange
  | 3 => .needsClarification .finishUnjudged
  | 124 | 137 => .blocked .timeout
  | _ => .blocked .taskFailed

/-- The report word, mapped: `other` is the only word that reaches the exit code. -/
def byReport (trc : Nat) : Report → Result
  | .providerStall => .blocked .providerStall
  | .asked         => .needsClarification .agentAsked
  | .blockedWord   => .blocked .agentBlocked
  | .failed        => .blocked .agentFailed
  | .none          => .blocked .agentFailed
  | .other         => byExit trc

/-- **The spec of the bash**: the report word first, then the exit code, and the blocked marker last, overriding both. -/
def classify (trc : Nat) (r : Report) : Bool → Result
  | true  => .blocked .blockedStop
  | false => byReport trc r

/-- The bridge into the pool's vocabulary: the shapes `Pool.Outcome` has, `none` where `Pool.BlockKind` has no case. -/
def toPool? : Result → Option Outcome
  | .done d => some (.done d)
  | .needsClarification _ => some .needsClarification
  | .blocked _ => none

/-! ## The laws -/

/-- **Totality**: every exit code, report word and marker yields one `Result`, and the bridge answers each. -/
theorem classify_total (trc : Nat) (r : Report) (marked : Bool) : ∃ s, classify trc r marked = s := ⟨_, rfl⟩

/-- **A blocked marker always yields `blockedStop`**, whatever the exit code and whatever the report says. -/
theorem marker_wins (trc : Nat) (r : Report) : classify trc r true = .blocked .blockedStop := rfl

/-- Exit 0, no marker, and a clean (unrecognised) report word yield `done`. -/
theorem exit_zero_done : classify 0 .other false = .done 0 := rfl

/-- The exit code alone is `done` only at 0: every other branch of the ladder is a block or a question. -/
theorem byExit_done_iff_zero (trc : Nat) (d : Nat) (h : byExit trc = .done d) : trc = 0 := by
  unfold byExit at h
  split at h <;> simp_all

/-- **The exit codes 124 and 137 give the same outcome**: the `timeout` wrapper's own exit and the kill, one kind. -/
theorem timeout_124_137 (r : Report) (marked : Bool) :
    classify 124 r marked = classify 137 r marked := by
  cases marked <;> cases r <;> rfl

/-- **The result is never `done` unless the task exit code is 0.** -/
theorem done_only_exit_zero (trc : Nat) (r : Report) (marked : Bool) (d : Nat)
    (h : classify trc r marked = .done d) : trc = 0 := by
  cases marked with
  | true => simp [classify] at h
  | false =>
    cases r with
    | other => exact byExit_done_iff_zero trc d (by simpa [classify, byReport] using h)
    | none => simp [classify, byReport] at h
    | providerStall => simp [classify, byReport] at h
    | asked => simp [classify, byReport] at h
    | blockedWord => simp [classify, byReport] at h
    | failed => simp [classify, byReport] at h

/-! ## `classify'`: the corrected precedence

`classify` above is the spec of the bash today, kept for conformance. It reads the report word first, and the empty word is
`agentFailed`, so a run killed at the wall — the `timeout` wrapper's 124, the kill's 137, which print no report line at all
— is `blocked agentFailed` and never `blocked timeout`. `classify'` states the precedence the Worker layer wants
(`docs/decisions/0024-worker-layer.md`): the harness killed the run, and a harness fact outranks an agent claim. -/

/-- **The corrected precedence.** (1) A blocked marker is `blockedStop`. (2) Exit 124 or 137 is `blocked timeout`, whatever
the report word says. (3) Otherwise `classify`. -/
def classify' (trc : Nat) (r : Report) (marked : Bool) : Result :=
  match marked, trc with
  | true, _ => .blocked .blockedStop
  | false, 124 => .blocked .timeout
  | false, 137 => .blocked .timeout
  | false, _ => classify trc r false

/-- **The wall outranks the word**: exit 124 or 137 is `blocked timeout` for every report word. -/
theorem timeout_wins (trc : Nat) (r : Report) (h : trc = 124 ∨ trc = 137) :
    classify' trc r false = .blocked .timeout := by
  rcases h with h | h <;> subst h <;> rfl

/-- **A marker outranks everything**, as in `classify`. -/
theorem marker_wins' (trc : Nat) (r : Report) : classify' trc r true = .blocked .blockedStop := rfl

/-- **`classify'` is `classify` off the wall**: the two agree at every exit code but 124 and 137. -/
theorem classify'_eq_classify (trc : Nat) (r : Report) (m : Bool) (h124 : trc ≠ 124) (h137 : trc ≠ 137) :
    classify' trc r m = classify trc r m := by
  cases m with
  | true => rfl
  | false => unfold classify'; split <;> simp_all

/-- **The result is never `done` unless the task exit code is 0**, as for `classify`. -/
theorem done_only_exit_zero' (trc : Nat) (r : Report) (m : Bool) (d : Nat)
    (h : classify' trc r m = .done d) : trc = 0 := by
  cases m with
  | true => simp [classify'] at h
  | false =>
    by_cases h124 : trc = 124
    · subst h124; simp [classify'] at h
    · by_cases h137 : trc = 137
      · subst h137; simp [classify'] at h
      · rw [classify'_eq_classify trc r false h124 h137] at h
        exact done_only_exit_zero trc r false d h

end WorkerOutcome
end LungSpec
