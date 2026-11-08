/-! # The observer's queue view model: rows, their state, and the counts over them

Slice 1a of decision 0023 (`docs/decisions/0023-observer.md`): the pure data an observer reads off the pool, with no I/O, no transport and no second notion of anything. A `QueueRow` is one
message as `snapshot` and `outcomes` describe it (`docs/observer-survey-b.md` §3: `pgmq.q_<q>` for the live message, `lung.hold` for who holds which delivery, `lung.outcome` for the terminal
record); `state` is the one classification a view prints, and `counts` are the three aggregates over a row set. Data and pure functions only: the ports (`QueueSource`, `JournalSource`,
`ObserverTransport`) and the wiring that switches `impl/` to them land in later slices, so nothing imports this module yet.

What is proved: `state` is **total** (`state_total`) and is **exactly one** of queued, running and finished (`state_exactly_one`); a terminal outcome is final, so **finished wins over
running** (`finished_wins`, `finished_not_running`); the three counts of a row set **sum to its length** (`counts_sum`) and an empty row set counts nothing (`counts_nil`). -/
namespace LungSpec.Observer

/-- One row of the queue view: a live message (`snapshot`: `msg_id`, `gen` = `read_ct`, `host` = the holder, `visible`, `exhausted` which is always derived and never written, `enq_at`,
`vt_at`) or a finished one (`outcomes`: same identity, plus the outcome body). `id` is `lung.sent`'s id, which outlives its message. Pure data: no table, verb or connection string. -/
structure QueueRow where
  msgId : Nat
  id : String
  gen : Nat
  host : Option String
  visible : Bool
  exhausted : Bool
  enqAt : Nat
  vtAt : Nat
  outcome : Option String
deriving Repr, DecidableEq

/-- The three states the view distinguishes; they are exhaustive and mutually exclusive by construction. -/
inductive QueueState where
  | queued
  | running
  | finished
deriving Repr, DecidableEq

/-- The word a view prints for a state. -/
def QueueState.name : QueueState → String
  | .queued => "queued"
  | .running => "running"
  | .finished => "finished"

/-- A delivery is being worked on: a host took it and it is no longer visible to the queue. -/
def isRunning (r : QueueRow) : Bool := r.host.isSome && !r.visible

/-- **The classification of a row**: finished when there is an outcome (terminal, it wins), running when a host holds the delivery and it is not visible, queued otherwise. -/
def state (r : QueueRow) : QueueState :=
  if r.outcome.isSome then .finished else if isRunning r then .running else .queued

/-- **State is total**: every row has a state, with no partiality and no default case to get wrong. -/
theorem state_total (r : QueueRow) : ∃ s : QueueState, state r = s := ⟨state r, rfl⟩

theorem state_finished (r : QueueRow) (h : r.outcome.isSome) : state r = .finished := by
  unfold state
  simp only [h, ite_true]

theorem state_running (r : QueueRow) (ho : r.outcome = none) (hh : r.host.isSome) (hv : r.visible = false) :
    state r = .running := by
  simp [state, isRunning, ho, hh, hv]

theorem state_queued (r : QueueRow) (ho : r.outcome = none) (hr : isRunning r = false) : state r = .queued := by
  simp [state, ho, hr]

/-- **State is exactly one of the three**: total (`state_total`) and no two at once. -/
theorem state_exactly_one (r : QueueRow) :
    (state r = .queued ∧ state r ≠ .running ∧ state r ≠ .finished) ∨
    (state r ≠ .queued ∧ state r = .running ∧ state r ≠ .finished) ∨
    (state r ≠ .queued ∧ state r ≠ .running ∧ state r = .finished) := by
  cases h : state r <;> simp

/-- **Finished wins over running**: an outcome is terminal, so a row that has one is never reported as in flight, whoever holds the delivery. -/
theorem finished_wins (r : QueueRow) (h : r.outcome.isSome) : state r = .finished := state_finished r h

theorem finished_not_running (r : QueueRow) (h : r.outcome.isSome) : state r ≠ .running := by
  rw [state_finished r h]; decide

/-! ## Counts: the three aggregates over a row set, and their sum -/

/-- What one row adds to the counts. -/
def tally : QueueState → Nat × Nat × Nat
  | .queued => (1, 0, 0)
  | .running => (0, 1, 0)
  | .finished => (0, 0, 1)

/-- Pointwise addition of counts (queued, running, finished). -/
def padd (a b : Nat × Nat × Nat) : Nat × Nat × Nat := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- The sum of the three counts (the number of rows they describe). -/
def psum (a : Nat × Nat × Nat) : Nat := a.1 + a.2.1 + a.2.2

/-- One row folded into the counts. -/
def step (c : Nat × Nat × Nat) (r : QueueRow) : Nat × Nat × Nat := padd c (tally (state r))

/-- **The counts of a row set**: how many are queued, running and finished. -/
def counts (rows : List QueueRow) : Nat × Nat × Nat := rows.foldl step (0, 0, 0)

theorem psum_padd (a b : Nat × Nat × Nat) : psum (padd a b) = psum a + psum b := by
  simp only [padd, psum]; omega

theorem psum_tally (s : QueueState) : psum (tally s) = 1 := by
  cases s <;> rfl

/-- Each row adds exactly one to the sum: the fold counts every row once. -/
theorem counts_foldl (rows : List QueueRow) (c : Nat × Nat × Nat) :
    psum (rows.foldl step c) = psum c + rows.length := by
  induction rows generalizing c with
  | nil => simp [psum]
  | cons r rows ih =>
    rw [List.foldl_cons, ih, step, psum_padd, psum_tally, List.length_cons]
    omega

/-- **The three counts sum to the number of rows**: no row is counted twice and none is dropped. -/
theorem counts_sum (rows : List QueueRow) : psum (counts rows) = rows.length := by
  rw [counts, counts_foldl]
  simp [psum]

/-- **An empty row set counts nothing.** -/
theorem counts_nil : counts [] = (0, 0, 0) := rfl
end LungSpec.Observer
