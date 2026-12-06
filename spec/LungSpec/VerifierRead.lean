import LungSpec.FinishCheck
/-! # How the finish gate's questions are answered, as a spec (decision 0043: the interpreter only moves bytes)

`LungSpec.FinishCheck` says which questions the finish gate asks (`Check`) and what each answer means. The handler
`Lung.Verifier.observe` used to pick, by a case split on the question, which means of answering to run. That pairing of a question with
its means is a decision, and it is here: `Senses` is the four means a handler has (wait for the finished members, list the open work, ask
whether the workspace changed, run a command), and `Senses.observe` routes each question to its own means. `MembersM`, `CfgM`, `CfgM.spec`,
`sensesOfCfg`, `observeCfg`, and `checkCfg` move the verifier's parameterized wrapper definitions and `IO` aliases into the spec so
`Lung.Verifier` only re-exports them.

* `observe_finished`, `observe_open`, `observe_change`, `observe_verify`: each question is answered by exactly its own means, with the
  command a verify question carries.
* `observe_pattern`: a pattern question asks nothing of the world (its answer is the unit; the pattern is tested on the reply text).
* `observe_runM_id`: run in the identity monad, the routed answers are the ones the pure `run` is stated on.
* `cfgSpec_eq`, `observeCfg_none_*`, `observeCfg_some_*`, `checkCfg_eq`: the parameterized `CfgM` wrappers reduce to `Senses.observe`
  and `FinishCheck.runM` over `plan g.spec`.
* `observe_witness`: a concrete `Senses` and `CfgM Id` answer a concrete plan, so the statements are not vacuous. -/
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

/-- A steward's or chief's members (crew, validators, stewards), parameterized over the effect monad `m`. -/
structure MembersM (m : Type → Type) where
  awaitAll  : m (List String)
  unsettled : m (List String)

/-- Verifier configuration parameterized over the effect monad `m`. -/
structure CfgM (m : Type → Type) where
  members : Option (MembersM m) := none
  pattern : Option String := none
  verify  : Option String := none
  requireChange : Bool := false
  workdir : String := "."

/-- Project a parameterized `CfgM m` to the pure `FinishCheck.Cfg` that `plan` reads. -/
def CfgM.spec {m : Type → Type} (g : CfgM m) : Cfg :=
  { members := g.members.isSome, pattern := g.pattern, verify := g.verify, requireChange := g.requireChange }

/-- Build the `Senses m` bundle from a `CfgM m` and the `strike`/`changed` callbacks. -/
def sensesOfCfg {m : Type → Type} [Pure m] (g : CfgM m) (strike : String → m (Bool × String)) (changed : m Bool) : Senses m :=
  { finished := match g.members with | some mbr => mbr.awaitAll | none => pure []
    open_ := match g.members with | some mbr => mbr.unsettled | none => pure []
    change := changed
    verify := strike }

/-- Answer one question the spec asks from a `CfgM m` and the `strike`/`changed` callbacks. -/
def observeCfg {m : Type → Type} [Pure m] (g : CfgM m) (strike : String → m (Bool × String)) (changed : m Bool) :
    (c : Check) → m c.Ans :=
  (sensesOfCfg g strike changed).observe

/-- Run `FinishCheck.runM` over `plan g.spec` using `observeCfg`. -/
def checkCfg {m : Type → Type} [Monad m] (g : CfgM m) (text : String)
    (strike : String → m (Bool × String)) (changed : m Bool) (excerpt : String → m String) :
    m (Option String) :=
  runM text (observeCfg g strike changed) excerpt (plan g.spec)

theorem cfgSpec_eq {m : Type → Type} (g : CfgM m) :
    g.spec = { members := g.members.isSome, pattern := g.pattern, verify := g.verify, requireChange := g.requireChange } :=
  rfl

theorem observeCfg_none_finished {m : Type → Type} [Pure m] (g : CfgM m) (h : g.members = none)
    (strike : String → m (Bool × String)) (changed : m Bool) :
    observeCfg g strike changed .finished = pure [] := by
  simp [observeCfg, sensesOfCfg, Senses.observe, h]

theorem observeCfg_none_open {m : Type → Type} [Pure m] (g : CfgM m) (h : g.members = none)
    (strike : String → m (Bool × String)) (changed : m Bool) :
    observeCfg g strike changed .open_ = pure [] := by
  simp [observeCfg, sensesOfCfg, Senses.observe, h]

theorem observeCfg_some_finished {m : Type → Type} [Pure m] (g : CfgM m) (mbr : MembersM m) (h : g.members = some mbr)
    (strike : String → m (Bool × String)) (changed : m Bool) :
    observeCfg g strike changed .finished = mbr.awaitAll := by
  simp [observeCfg, sensesOfCfg, Senses.observe, h]

theorem observeCfg_some_open {m : Type → Type} [Pure m] (g : CfgM m) (mbr : MembersM m) (h : g.members = some mbr)
    (strike : String → m (Bool × String)) (changed : m Bool) :
    observeCfg g strike changed .open_ = mbr.unsettled := by
  simp [observeCfg, sensesOfCfg, Senses.observe, h]

theorem observeCfg_change {m : Type → Type} [Pure m] (g : CfgM m)
    (strike : String → m (Bool × String)) (changed : m Bool) :
    observeCfg g strike changed .change = changed :=
  rfl

theorem observeCfg_verify {m : Type → Type} [Pure m] (g : CfgM m)
    (strike : String → m (Bool × String)) (changed : m Bool) (cmd : String) :
    observeCfg g strike changed (.verify cmd) = strike cmd :=
  rfl

theorem checkCfg_eq {m : Type → Type} [Monad m] (g : CfgM m) (text : String)
    (strike : String → m (Bool × String)) (changed : m Bool) (excerpt : String → m String) :
    checkCfg g text strike changed excerpt = runM text (observeCfg g strike changed) excerpt (plan g.spec) :=
  rfl

/-- `IO` specialization of `MembersM`. -/
abbrev ioMembers := MembersM IO

/-- `IO` specialization of `CfgM`. -/
abbrev ioCfg := CfgM IO

/-- `IO` specialization of `CfgM.spec`. -/
abbrev ioCfgSpec : ioCfg → Cfg := CfgM.spec

/-- `IO` specialization of `observeCfg`. -/
abbrev ioObserve : ioCfg → (String → IO (Bool × String)) → IO Bool → (c : Check) → IO c.Ans := observeCfg

/-- `IO` specialization of `checkCfg`. -/
abbrev ioCheck : ioCfg → String → (String → IO (Bool × String)) → IO Bool → (String → IO String) → IO (Option String) := checkCfg

theorem ioCfgSpec_eq (g : ioCfg) : ioCfgSpec g = g.spec := rfl

theorem ioObserve_eq (g : ioCfg) (strike : String → IO (Bool × String)) (changed : IO Bool) :
    ioObserve g strike changed = observeCfg g strike changed := rfl

theorem ioCheck_eq (g : ioCfg) (text : String) (strike : String → IO (Bool × String))
    (changed : IO Bool) (excerpt : String → IO String) :
    ioCheck g text strike changed excerpt = checkCfg g text strike changed excerpt := rfl

/-- Non-vacuity: a concrete set of means answers the checks a concrete configuration names, and the verdict is the verify refusal. -/
def witnessSenses : Senses Id :=
  { finished := [], open_ := [], change := true, verify := fun _ => (true, "[exit 1]\nboom") }

theorem observe_witness :
    Id.run (runM (m := Id) "x" witnessSenses.observe (fun x => pure x)
      (plan { members := true, requireChange := true, verify := some "make test" })) =
      some "[verifier failed: `make test`. You may not finish until it passes. Output:\n[exit 1]\nboom]" := by
  decide +kernel

/-- Non-vacuity: `CfgM Id`, `observeCfg`, and `checkCfg` answer a concrete plan and `ioObserve_eq`/`ioCheck_eq` hold. -/
theorem checkCfg_witness :
    let g : CfgM Id :=
      { members := some { awaitAll := [], unsettled := [] }
        requireChange := true
        verify := some "make test" }
    Id.run (checkCfg g "x" (fun _ => (true, "[exit 1]\nboom")) true (fun x => pure x)) =
      some "[verifier failed: `make test`. You may not finish until it passes. Output:\n[exit 1]\nboom]" ∧
      (∀ (ig : ioCfg) (strike : String → IO (Bool × String)) (changed : IO Bool),
        ioObserve ig strike changed = observeCfg ig strike changed) ∧
      (∀ (ig : ioCfg) (text : String) (strike : String → IO (Bool × String))
        (changed : IO Bool) (excerpt : String → IO String),
        ioCheck ig text strike changed excerpt = checkCfg ig text strike changed excerpt) := by
  refine ⟨?_, ioObserve_eq, ioCheck_eq⟩
  decide +kernel

end LungSpec.FinishCheck
