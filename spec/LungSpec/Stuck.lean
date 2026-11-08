import Init
/-! # Stuck: an agent repeating one failing call
`Stuck` decides from a tool-call history alone (newest first) that an agent is stuck: the last `limit` attempts are
one call (same verb, same fingerprint) and all failed. A zero limit is never stuck, a success in the window clears it,
and one more identical failure at the front keeps it stuck. Unwired: no `impl/` file imports this. -/
namespace LungSpec

/-- One tool call: verb (`kind`), a `fingerprint` of its arguments, and whether it succeeded. -/
structure Attempt where
  kind : String
  fingerprint : String
  ok : Bool
  deriving Repr, DecidableEq

namespace Stuck
/-- The same call failing the same way. -/
def alike (a b : Attempt) : Bool :=
  (a.kind == b.kind) && (a.fingerprint == b.fingerprint) && (a.ok == b.ok)
/-- How many attempts at the front of the list are alike `a`. -/
def run (a : Attempt) : List Attempt → Nat
  | [] => 0
  | b :: t => if alike a b then run a t + 1 else 0
/-- **Stuck**: the newest attempt failed and its run of identical calls reaches `limit`; a run is a prefix, so it
counts exactly the last `limit` attempts: one call, all of them `ok = false`. -/
def stuck (limit : Nat) (history : List Attempt) : Bool :=
  match limit, history with
  | 0, _ => false
  | _ + 1, [] => false
  | n + 1, a :: t => (a.ok == false) && decide (n + 1 ≤ run a (a :: t))
/-- What the core does about a history: go on, or stop and keep the reason. -/
inductive Verdict where
  | continue
  | stop (reason : String)
  deriving Repr, DecidableEq
/-- The decision `stuck` implies, with the reason the journal keeps. -/
def verdict (limit : Nat) (history : List Attempt) : Verdict :=
  match history with
  | [] => Verdict.continue
  | a :: _ => if stuck limit history then
      Verdict.stop s!"stuck: the last {limit} calls were {a.kind} ({a.fingerprint}) and every one failed"
    else Verdict.continue
/-! ### Lemmas -/
theorem stuck_succ {n : Nat} {a : Attempt} {t : List Attempt} :
    stuck (n + 1) (a :: t) = ((a.ok == false) && decide (n + 1 ≤ run a (a :: t))) := rfl
theorem run_self_cons {a : Attempt} {t : List Attempt} : run a (a :: t) = run a t + 1 := by simp [run, alike]
theorem run_replicate {a : Attempt} : ∀ k : Nat, run a (List.replicate k a) = k
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, run_self_cons, run_replicate k]
/-- Every attempt the run counts, up to `k`, is alike `a`. -/
theorem alike_of_mem_take {a b : Attempt} {l : List Attempt} :
    ∀ {k : Nat}, k ≤ run a l → b ∈ l.take k → alike a b = true := by
  induction l with
  | nil => intro k _ hmem; simp at hmem
  | cons c t ih =>
    intro k hk hmem
    cases k with
    | zero => simp at hmem
    | succ m =>
      by_cases hal : alike a c = true
      · have hrun : run a (c :: t) = run a t + 1 := by simp [run, hal]
        rw [hrun] at hk; rw [List.take_succ_cons] at hmem
        rcases List.mem_cons.mp hmem with rfl | hb
        · exact hal
        · exact ih (k := m) (by omega) hb
      · have hrun : run a (c :: t) = 0 := by simp [run, hal]
        rw [hrun] at hk; omega
/-! ### The five theorems -/
/-- A limit of zero is never stuck. -/
theorem stuck_zero (history : List Attempt) : stuck 0 history = false := rfl
/-- An empty history is not stuck, at any limit. -/
theorem stuck_nil (limit : Nat) : stuck limit [] = false := by cases limit <;> rfl
/-- A success among the last `limit` attempts is not stuck. -/
theorem stuck_of_ok_mem {limit : Nat} {history : List Attempt} {a : Attempt}
    (hmem : a ∈ history.take limit) (hok : a.ok = true) : stuck limit history = false := by
  cases limit with
  | zero => rfl
  | succ n =>
    cases history with
    | nil => simp at hmem
    | cons b t =>
      by_cases hrun : n + 1 ≤ run b (b :: t)
      · have hal : alike b a = true := alike_of_mem_take hrun hmem
        rw [stuck_succ]; simp [show b.ok = true by cases b; cases a; simp_all [alike]]
      · rw [stuck_succ]; simp [hrun]
/-- `n + 1` identical failures at the front are stuck. -/
theorem stuck_replicate (n : Nat) (a : Attempt) (ha : a.ok = false) :
    stuck (n + 1) (List.replicate (n + 1) a) = true := by
  rw [List.replicate_succ, stuck_succ, run_self_cons, run_replicate]; simp [ha]
/-- **Monotone**: one more identical failure at the front leaves a stuck history stuck. -/
theorem stuck_mono {limit : Nat} {a : Attempt} {t : List Attempt}
    (h : stuck limit (a :: t) = true) : stuck limit (a :: a :: t) = true := by
  cases limit with
  | zero => exact h
  | succ n =>
    rw [stuck_succ, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [stuck_succ, Bool.and_eq_true, decide_eq_true_eq, run_self_cons]
    exact ⟨h.1, by omega⟩
end Stuck
end LungSpec
