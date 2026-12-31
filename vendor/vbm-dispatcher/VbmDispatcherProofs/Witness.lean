module

public import VbmDispatcher.Model
public import VbmDispatcher.Pool
public import VbmDispatcher.Run
public import VbmDispatcher.Tick
public import VbmDispatcher.Vectors
import VbmDispatcherProofs.Model
import VbmDispatcherProofs.Run
import VbmDispatcherProofs.Tick

/-! # Non-vacuity witnesses for `VbmDispatcherProofs`

Concrete examples showing the hypotheses of the conditional theorems in
`Tick`, `Run`, and `Model` are satisfiable. -/

namespace VbmDispatcherProofs

open VbmDispatcher
open VbmDispatcher.Pool

@[expose] public section

/-! ### Tick witnesses -/

/-- Witness: `tick_no_headroom_ends_skipped` and `tick_headroom_reads_queue` hypotheses hold. -/
example :
    ready cfg₀.params cfg₀.me { lc₀ 0 with sysCpuPressure := 900 } = false ∧
    Tick.step cfg₀ .reading (.readings { lc₀ 0 with sysCpuPressure := 900 }) =
      (.ended .skipped, [.endTick .skipped]) ∧
    ready cfg₀.params cfg₀.me (lc₀ 0) = true ∧
    Tick.step cfg₀ .reading (.readings (lc₀ 0)) = (.listing (lc₀ 0), [.readQueue]) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Witness: `tick_claims_only_chosen` and `tick_started_only_on_win` hypotheses hold. -/
example :
    Tick.step cfg₀ (.listing (lc₀ 0)) (.queue q₀) = (.claiming 7 (lc₀ 0), [.claim 7]) ∧
    TickAction.claim 7 ∈ [TickAction.claim 7] ∧
    choose cfg₀.params q₀ cfg₀.me (lc₀ 0) = some 7 ∧
    Tick.step cfg₀ (.claiming 7 (lc₀ 0)) (.claimWon 41 1) =
      (.ended (.started 7 41 1), [.endTick (.started 7 41 1)]) ∧
    TickAction.endTick (.started 7 41 1) ∈ [TickAction.endTick (.started 7 41 1)] := by
  exact ⟨by decide, by decide, by decide, rfl, by decide⟩

/-- Witness: `ready_machine_cpu_busy` and `ready_machine_memory_stalled` hypotheses hold. -/
example :
    cfg₀.params.sysCpuCeil ≤ ({ lc₀ 0 with sysCpuPressure := 900 } : Local).sysCpuPressure ∧
    ready cfg₀.params cfg₀.me { lc₀ 0 with sysCpuPressure := 900 } = false ∧
    cfg₀.params.sysMemCeil ≤ ({ lc₀ 0 with sysMemPressure := 400 } : Local).sysMemPressure ∧
    ready cfg₀.params cfg₀.me { lc₀ 0 with sysMemPressure := 400 } = false := by
  refine ⟨by decide, ready_machine_cpu_busy _ _ _ (by decide),
    by decide, ready_machine_memory_stalled _ _ _ (by decide)⟩

/-! ### Run witnesses -/

/-- Witness: `run_renews_only_at_beat`, `run_finishes_only_the_report`, and `run_closed_means_cleaned` hypotheses hold. -/
example :
    RunAction.renew ∈ (Run.step .running .beat).2 ∧
    RunAction.finish rep₀ ∈ (Run.step .running (.workerReported rep₀)).2 ∧
    owes .running = 1 ∧
    (Run.run .running [.beat, .renewed, .workerReported rep₀, .finished, .cleaned]).1 = .closed ∧
    cleanups (Run.run .running [.beat, .renewed, .workerReported rep₀, .finished, .cleaned]).2 = 1 := by
  refine ⟨by decide, by decide, rfl, by decide, ?_⟩
  exact run_closed_means_cleaned .running _ rfl (by decide)

/-! ### Model witnesses -/

/-- Witness: `scenarios_obey_the_discipline` is non-empty and every scenario obeys its port discipline. -/
example : scenarios ≠ [] ∧ scenarios.all Scenario.obeys = true :=
  ⟨by decide, scenarios_obey_the_discipline⟩

end

end VbmDispatcherProofs
