import LungSpec.Tools
/-! # Asynchronous tools (docs/plan.md, super-agent item 2)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

A long-running tool call does not block the loop: `start` is answered at once with a "Started" result (so
pairing holds: one result per call), and the job's outcome arrives *later* as a separate event, exactly once,
to the agent that started it. `stop` ends a running job. An agent may not finish while it has running jobs
(the same rule as unsettled descendants: `Continuation.finish_needs_settled`). Locked specification.
-/
namespace LungSpec

inductive JobStatus where
  | running
  | finished (outcome : ToolOutcome)
  | stopped
  deriving DecidableEq

/-- The job table of one agent: job id -> status (absent = never started). -/
abbrev Jobs := Nat → Option JobStatus

def setJob (j : Jobs) (id : Nat) (s : JobStatus) : Jobs := fun i => if i = id then some s else j i

/-- Start a job: fresh ids only (a started id is never reused), so completions cannot be confused. -/
def startJob (j : Jobs) (id : Nat) : Option Jobs :=
  match j id with
  | none => some (setJob j id .running)
  | some _ => none

/-- The job's outcome arrives: only a *running* job can finish; a stopped or finished one ignores it. -/
def finishJob (j : Jobs) (id : Nat) (o : ToolOutcome) : Jobs × Bool :=
  match j id with
  | some .running => (setJob j id (.finished o), true)     -- true: deliver the completion event
  | _ => (j, false)                                         -- late or duplicate: nothing is delivered

/-- `stop`: ends a running job; on anything else it is a no-op. -/
def stopJob (j : Jobs) (id : Nat) : Jobs :=
  match j id with
  | some .running => setJob j id .stopped
  | _ => j

/-- **Exactly once**: after a completion is delivered, a second one for the same job is not. -/
theorem finish_once (j : Jobs) (id : Nat) (o o' : ToolOutcome) :
    (finishJob (finishJob j id o).1 id o').2 = false := by
  unfold finishJob
  cases h : j id with
  | none => simp [h]
  | some s =>
    cases s with
    | running => simp [setJob]
    | finished _ => simp [h]
    | stopped => simp [h]

/-- A stopped job never delivers a completion (its late result is dropped). -/
theorem stopped_never_delivers (j : Jobs) (id : Nat) (o : ToolOutcome) (h : j id = some .stopped) :
    (finishJob j id o).2 = false := by
  simp [finishJob, h]

/-- Stopping is idempotent. -/
theorem stop_idempotent (j : Jobs) (id : Nat) : stopJob (stopJob j id) id = stopJob j id := by
  unfold stopJob
  cases h : j id with
  | none => simp [h]
  | some s =>
    cases s with
    | running => funext i; by_cases hi : i = id <;> simp [setJob, hi]
    | finished _ => simp [h]
    | stopped => simp [h]

/-- A job that already finished cannot be stopped into losing its outcome. -/
theorem stop_keeps_finished (j : Jobs) (id : Nat) (o : ToolOutcome) (h : j id = some (.finished o)) :
    stopJob j id = j := by
  simp [stopJob, h]

/-- Ids are not reused: starting a known id is refused. -/
theorem start_fresh_only (j : Jobs) (id : Nat) (s : JobStatus) (h : j id = some s) : startJob j id = none := by
  simp [startJob, h]

/-- A job is unsettled while it is running. -/
def unsettled (j : Jobs) (ids : List Nat) : Nat := (ids.filter fun i => j i = some .running).length

/-- The agent may finish only when none of its jobs is running. -/
def jobsMayFinish (j : Jobs) (ids : List Nat) : Bool := decide (unsettled j ids = 0)

theorem finish_needs_jobs_done (j : Jobs) (ids : List Nat) (h : jobsMayFinish j ids = true) :
    ∀ i ∈ ids, j i ≠ some .running := by
  intro i hi hr
  simp only [jobsMayFinish, unsettled, decide_eq_true_eq, List.length_eq_zero_iff] at h
  have : i ∈ ids.filter fun i => j i = some .running := by simp [hi, hr]
  rw [h] at this; simp at this

end LungSpec
