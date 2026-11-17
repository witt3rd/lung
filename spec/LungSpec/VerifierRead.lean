import LungSpec.FinishCheck
/-! # How the finish gate's questions are answered, as a spec (decision 0043: the interpreter only moves bytes)

`LungSpec.FinishCheck` says which questions the finish gate asks (`Check`) and what each answer means. The handler
`Lung.Verifier.observe` used to pick, by a case split on the question, which means of answering to run. That pairing of a question with
its means is a decision, and it is here: `Senses` is the four means a handler has (wait for the finished members, list the open work, ask
whether the workspace changed, run a command), and `Senses.observe` routes each question to its own means. The handler builds the
`Senses` from its configuration and runs `observe`; it never looks at a question.

* `observe_finished`, `observe_open`, `observe_change`, `observe_verify`: each question is answered by exactly its own means, with the
  command a verify question carries.
* `observe_pattern`: a pattern question asks nothing of the world (its answer is the unit; the pattern is tested on the reply text).
* `observe_runM_id`: run in the identity monad, the routed answers are the ones the pure `run` is stated on.
* `observe_witness`: a concrete `Senses` answers a concrete plan, so the statements are not vacuous. -/
namespace LungSpec.FinishCheck

/-- The means a handler has to answer the gate's questions, in any monad. -/
structure Senses (m : Type → Type) where
  finished : m (List String)          -- wait for every running member; what they finished with
  open_    : m (List String)          -- the work still open
  change   : m Bool                   -- does the workspace differ from its last commit
  verify   : String → m (Bool × String)  -- run a command: did it run, and its rendered output

/-- Which means answers which question. -/
def Senses.observe {m : Type → Type} [Pure m] (s : Senses m) : (c : Check) → m c.Ans
  | .finished => s.finished
  | .open_ => s.open_
  | .pattern _ => pure ()
  | .change => s.change
  | .verify cmd => s.verify cmd

theorem observe_finished {m : Type → Type} [Pure m] (s : Senses m) : s.observe .finished = s.finished := rfl

theorem observe_open {m : Type → Type} [Pure m] (s : Senses m) : s.observe .open_ = s.open_ := rfl

theorem observe_change {m : Type → Type} [Pure m] (s : Senses m) : s.observe .change = s.change := rfl

/-- A verify question runs its own command, whatever the other means are. -/
theorem observe_verify {m : Type → Type} [Pure m] (s : Senses m) (cmd : String) : s.observe (.verify cmd) = s.verify cmd := rfl

/-- A pattern question asks nothing of the world. -/
theorem observe_pattern {m : Type → Type} [Pure m] (s : Senses m) (p : String) :
    s.observe (.pattern p) = (pure () : m Unit) := rfl

/-- In the identity monad the routed answers are plain values, and `runM` over them is the pure `run` the theorems are about. -/
theorem observe_runM_id (s : Senses Id) (obs : (c : Check) → c.Ans) (h : ∀ c, s.observe c = obs c)
    (text : String) (cs : List Check) :
    Id.run (runM (m := Id) text s.observe (fun x => pure x) cs) = run text obs (fun x => x) cs := by
  have := runM_id text obs (fun x => x) cs
  have e : s.observe = fun c => pure (obs c) := by funext c; exact h c
  rw [e]; exact this

/-- Non-vacuity: a concrete set of means answers the checks a concrete configuration names, and the verdict is the verify refusal. -/
def witnessSenses : Senses Id :=
  { finished := [], open_ := [], change := true, verify := fun _ => (true, "[exit 1]\nboom") }

theorem observe_witness :
    Id.run (runM (m := Id) "x" witnessSenses.observe (fun x => pure x)
      (plan { members := true, requireChange := true, verify := some "make test" })) =
      some "[verifier failed: `make test`. You may not finish until it passes. Output:\n[exit 1]\nboom]" := by
  decide +kernel

end LungSpec.FinishCheck
