import VbmOrchestrator
/-! # The orchestrator's interpreter loop as a step of the specification (decision 0040, roadmap section 3)

`impl/Lung/Orchestrate.lean` connects the pure machine (`VbmOrchestrator.step`) to ports. The ORDER in which it does so used to be written only there: the machine asks for at most one action at a time; before
EVERY call the world is asked whether it has intervened, and an intervening event takes the answer's place (the call is not made); a report is answered by nothing and ends the run with the state it had. This
module states that order as two total functions and the impl loop only moves the bytes: it polls the world's port, calls the action's port, and feeds what it got to these functions.
* `next cfg s acts ext` is what the loop does with the machine's pending actions `acts` and the world's poll `ext`: nothing left to do is `stop s` (`next_nil`); more than one action is `refuse`, never one dropped
  (`next_two`); an intervening event is `preempted` and its new state is the machine's own `step cfg s e` (`next_preempted`, `next_some_no_call`, `preempted_step`); no intervention is `call a` (`next_call`, `call_single`).
* `Next.fold` takes a move apart (`fold_stop`, `fold_refuse`, `fold_preempted`, `fold_call`), so the impl never matches on it.
* `needsWorld acts` says when the world is asked at all: only when exactly one action is pending; otherwise the poll cannot matter (`next_ignores_poll`).
* `afterCall cfg s ev` is the state and the pending actions after a port answered: a report (no answer) ends the run with the state it had (`afterCall_report`); an answer is fed to `step` (`afterCall_answer`).
What is **not** proved here: that a port's answer is the one the machine asked for (the vendored model's port discipline, checked by the conformance suite `Lung.OrchestrateCheck`), or that the port does what it says. -/
namespace LungSpec.OrchestrateDrive
open VbmOrchestrator

/-- What the loop does next. -/
inductive Next where
  /-- Nothing is pending: the run is over, in this state. -/
  | stop (s : State)
  /-- The machine asked for more than one action at once: stop loudly. -/
  | refuse
  /-- The world intervened with `e` before `a` was called: `a` is NOT called; the machine moved to `s'` and now asks `acts'`. -/
  | preempted (a : Action) (e : Event) (s' : State) (acts' : List Action)
  /-- Call the port of `a`. -/
  | call (a : Action)

/-- Eliminate a move: one result per case, so that the loop in `impl/` takes the move apart by calling this and never by matching on it. -/
def Next.fold {β : Type} (stop : State → β) (refuse : β) (pre : Action → Event → State → List Action → β) (call : Action → β) : Next → β
  | .stop s => stop s
  | .refuse => refuse
  | .preempted a e s' acts' => pre a e s' acts'
  | .call a => call a

/-- Is the world asked whether it has intervened? Only when exactly one action is pending. -/
def needsWorld : List Action → Bool
  | [_] => true
  | _ => false

/-- The loop's next move, from the state, the pending actions and the world's poll. -/
def next (cfg : Config) (s : State) : List Action → Option Event → Next
  | [], _ => .stop s
  | [a], some e => .preempted a e (step cfg s e).1 (step cfg s e).2
  | [a], none => .call a
  | _ :: _ :: _, _ => .refuse

/-- The state and the pending actions after a call: no answer (a report) ends the run, an answer is fed to the machine. -/
def afterCall (cfg : Config) (s : State) : Option Event → State × List Action
  | none => (s, [])
  | some e => step cfg s e

/-- Nothing pending: the run stops in the state it has. -/
theorem next_nil (cfg : Config) (s : State) (ext : Option Event) : next cfg s [] ext = .stop s := rfl

/-- Two or more actions at once are refused, whatever the world says. -/
theorem next_two (cfg : Config) (s : State) (a b : Action) (rest : List Action) (ext : Option Event) :
    next cfg s (a :: b :: rest) ext = .refuse := rfl

/-- The world's event pre-empts the call, and the state fed on is the machine's `step cfg s e`. -/
theorem next_preempted (cfg : Config) (s : State) (a : Action) (e : Event) :
    next cfg s [a] (some e) = .preempted a e (step cfg s e).1 (step cfg s e).2 := rfl

/-- With no intervention the single action is called. -/
theorem next_call (cfg : Config) (s : State) (a : Action) : next cfg s [a] none = .call a := rfl

/-- An event from the world never leads to a call: a pre-empted port is not touched. -/
theorem next_some_no_call (cfg : Config) (s : State) (acts : List Action) (e : Event) (a : Action) :
    next cfg s acts (some e) ≠ .call a := by
  match acts with
  | [] => simp [next]
  | [_] => simp [next]
  | _ :: _ :: _ => simp [next]

/-- A call is made only for the one pending action. -/
theorem call_single (cfg : Config) (s : State) (acts : List Action) (ext : Option Event) (a : Action)
    (h : next cfg s acts ext = .call a) : acts = [a] := by
  match acts, ext with
  | [], _ => simp [next] at h
  | [b], some e => simp [next] at h
  | [b], none => simp [next] at h; rw [h]
  | _ :: _ :: _, _ => simp [next] at h

/-- A pre-empted step's result is exactly the machine's step on the world's event. -/
theorem preempted_step (cfg : Config) (s : State) (acts : List Action) (ext : Option Event) (a : Action) (e : Event)
    (s' : State) (acts' : List Action) (h : next cfg s acts ext = .preempted a e s' acts') : (s', acts') = step cfg s e := by
  match acts, ext with
  | [], _ => simp [next] at h
  | [b], some e' => simp [next] at h; obtain ⟨_, rfl, rfl, rfl⟩ := h; rfl
  | [b], none => simp [next] at h
  | _ :: _ :: _, _ => simp [next] at h

/-- When the world is not asked, its poll cannot change the move. -/
theorem next_ignores_poll (cfg : Config) (s : State) (acts : List Action) (ext : Option Event)
    (h : needsWorld acts = false) : next cfg s acts ext = next cfg s acts none := by
  match acts, ext with
  | [], _ => rfl
  | [_], _ => simp [needsWorld] at h
  | _ :: _ :: _, _ => rfl

/-- A report (no answer) ends the run with the state it had and nothing pending. -/
theorem afterCall_report (cfg : Config) (s : State) : afterCall cfg s none = (s, []) := rfl

/-- An answer is the machine's step. -/
theorem afterCall_answer (cfg : Config) (s : State) (e : Event) : afterCall cfg s (some e) = step cfg s e := rfl

/-! ## Monadic orchestration of `Lung.Orchestrate` -/

/-- Effect ports for driving the orchestrator machine in any monad `m`. -/
structure PortsM (m : Type → Type) [Pure m] where
  prepare : m Event
  runAgent : Nat → AgentMode → m Event
  askJudge : Nat → Feedback → Nat → m Event
  validate : String → m Event
  selectRoles : Nat → List String → String → m (Option (List String)) := fun _ rs _ => pure (some rs)
  review : List String → State → String → m Event
  push : String → m Event
  cleanup : m Event
  report : VbmWork.Outcome → Option String → m Unit
  external : m (Option Event)
  trace : Action → Option Event → Nat → m Unit := fun _ _ _ => pure ()

/-- Perform one action through its port in `m`. `none` for `.report`: nothing answers it, the run is over. -/
def performM {m : Type → Type} [Monad m] (p : PortsM m) (cfg : Config) (s : State) : Action → m (Option Event)
  | .prepare => some <$> p.prepare
  | .runAgent r mode => some <$> p.runAgent r mode
  | .askJudge r fb n => some <$> p.askJudge r fb n
  | .validate c => some <$> p.validate c
  | .review c => some <$> p.review cfg.reviewers s c
  | .push c => some <$> p.push c
  | .cleanup => some <$> p.cleanup
  | .report o l => do p.report o l; pure none

/-- Poll the world only when `b` is true; otherwise return `none` without touching `m`. -/
def pollIfM {m : Type → Type} [Applicative m] (b : Bool) (act : m (Option Event)) : m (Option Event) :=
  if b then act else pure none

/-- A validated candidate needs a new decision before the machine can skip
or request review, including after a moved base in the same worker round.
Only the roster can change. The selector receives the previous obligations. -/
def afterValidation {m : Type → Type} [Monad m] (p : PortsM m) (cfg : Config)
    (s : State) (ev : Option Event) : m (Config × Option Event) := do
  match s.phase, ev with
  | .validating n _, some (.validated (.passed c)) =>
    match ← p.selectRoles n cfg.reviewers c with
    | none => return (cfg, some (.validated (.unavailable "specialist selection unavailable")))
    | some roles => return ({cfg with reviewers := roles}, ev)
  | _, _ => return (cfg, ev)

theorem selection_refused (p : PortsM Id) (cfg : Config) (n spent : Nat) (d : Delivery) (c : String)
    (h : p.selectRoles n cfg.reviewers c = none) :
    let s := State.mk (.validating n d) spent
    let pair := afterValidation p cfg s (some (.validated (.passed c)))
    (afterCall pair.1 s pair.2).2 = [.cleanup] := by
  simp [afterValidation, bind, h, pure, afterCall, step, onValidated, close]

/-- A nonempty selection on a passed validation requests review of that
commit, not a push, even if the incoming roster was empty. -/
theorem selected_review (p : PortsM Id) (cfg : Config) (n spent : Nat) (d : Delivery)
    (c role : String) (rest : List String) (h : p.selectRoles n cfg.reviewers c = some (role :: rest)) :
    let s := State.mk (.validating n d) spent
    let pair := afterValidation p cfg s (some (.validated (.passed c)))
    pair.1 = { cfg with reviewers := role :: rest } ∧ (afterCall pair.1 s pair.2).2 = [.review c] := by
  simp [afterValidation, bind, h, pure, afterCall, step, onValidated]

/-- Drive the orchestrator machine in `m`, parameterized by `refuse` (two actions at once) and `monoMsNow` (timing). -/
partial def driveM {m : Type → Type} [Monad m]
    (refuse : m State) (monoMsNow : m Nat)
    (cfg : Config) (p : PortsM m) (s : State) (acts : List Action) : m State := do
  let ext ← pollIfM (needsWorld acts) p.external
  (next cfg s acts ext).fold pure
    refuse
    (fun a e s' acts' => do p.trace a (some e) 0; driveM refuse monoMsNow cfg p s' acts')
    (fun a => do
      let t0 ← monoMsNow
      let result ← performM p cfg s a
      let (cfg, ev) ← afterValidation p cfg s result
      let t1 ← monoMsNow
      p.trace a ev (t1 - t0)
      let r := afterCall cfg s ev
      driveM refuse monoMsNow cfg p r.1 r.2)

/-- Run the orchestrator machine from `start` in `m`. -/
def runM {m : Type → Type} [Monad m]
    (refuse : m State) (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) : m State :=
  driveM refuse monoMsNow cfg p start.1 start.2

/-- The error message when the orchestrator machine asks for more than one action at once. -/
def refuseTwoMsg : String := "the machine asked for more than one action at once"

/-- The `IO.Error` raised when the orchestrator machine asks for more than one action at once. -/
def refuseTwoErr : IO.Error := IO.userError refuseTwoMsg

/-- Refuse two or more simultaneous actions in any monad `m` with `IO.Error` exceptions. -/
def refuseTwoM {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] : m State :=
  throw refuseTwoErr

/-- Drive the orchestrator machine in `m`, binding `refuseTwoM` as the refusal hook and parameterized by `monoMsNow`. -/
partial def driveWithM {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) (s : State) (acts : List Action) : m State :=
  driveM refuseTwoM monoMsNow cfg p s acts

/-- Run the orchestrator machine from `start` in `m`, binding `refuseTwoM` as the refusal hook. -/
def runWithM {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) : m State :=
  runM refuseTwoM monoMsNow cfg p

theorem pollIfM_false {m : Type → Type} [Applicative m] (act : m (Option Event)) :
    pollIfM false act = pure none := rfl

theorem pollIfM_true {m : Type → Type} [Applicative m] (act : m (Option Event)) :
    pollIfM true act = act := rfl

theorem performM_prepare {m : Type → Type} [Monad m] (p : PortsM m) (cfg : Config) (s : State) :
    performM p cfg s .prepare = some <$> p.prepare := rfl

theorem performM_cleanup {m : Type → Type} [Monad m] (p : PortsM m) (cfg : Config) (s : State) :
    performM p cfg s .cleanup = some <$> p.cleanup := rfl

theorem performM_report {m : Type → Type} [Monad m] (p : PortsM m) (o : VbmWork.Outcome) (l : Option String) (cfg : Config) (s : State) :
    performM p cfg s (.report o l) = (do p.report o l; pure none) := rfl

theorem performM_validate {m : Type → Type} [Monad m] (p : PortsM m) (c : String) (cfg : Config) (s : State) :
    performM p cfg s (.validate c) = some <$> p.validate c := rfl

theorem performM_push {m : Type → Type} [Monad m] (p : PortsM m) (c : String) (cfg : Config) (s : State) :
    performM p cfg s (.push c) = some <$> p.push c := rfl

theorem performM_review {m : Type → Type} [Monad m] (p : PortsM m) (c : String) (cfg : Config) (s : State) :
    performM p cfg s (.review c) = some <$> p.review cfg.reviewers s c := rfl

theorem runM_eq {m : Type → Type} [Monad m]
    (refuse : m State) (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) :
    runM refuse monoMsNow cfg p = driveM refuse monoMsNow cfg p start.1 start.2 := rfl

theorem refuseTwoM_eq {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m] :
    (refuseTwoM : m State) = throw refuseTwoErr := rfl

theorem refuseTwoM_except :
    (refuseTwoM : Except IO.Error State) = .error refuseTwoErr := rfl

theorem driveWithM_eq {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) (s : State) (acts : List Action) :
    driveWithM monoMsNow cfg p s acts = driveM refuseTwoM monoMsNow cfg p s acts := rfl

theorem runWithM_eq {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) :
    runWithM monoMsNow cfg p = runM refuseTwoM monoMsNow cfg p := rfl

theorem runWithM_driveWithM {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (monoMsNow : m Nat) (cfg : Config) (p : PortsM m) :
    runWithM monoMsNow cfg p = driveWithM monoMsNow cfg p start.1 start.2 := rfl

/-- `fold` runs the case of the move it is given (one theorem per case; each is its own witness, the left side is a concrete move). -/
theorem fold_stop {β : Type} (f₁ : State → β) (f₂ : β) (f₃ : Action → Event → State → List Action → β) (f₄ : Action → β) (s : State) :
    (Next.stop s).fold f₁ f₂ f₃ f₄ = f₁ s := rfl
theorem fold_refuse {β : Type} (f₁ : State → β) (f₂ : β) (f₃ : Action → Event → State → List Action → β) (f₄ : Action → β) :
    Next.refuse.fold f₁ f₂ f₃ f₄ = f₂ := rfl
theorem fold_preempted {β : Type} (f₁ : State → β) (f₂ : β) (f₃ : Action → Event → State → List Action → β) (f₄ : Action → β)
    (a : Action) (e : Event) (s' : State) (acts' : List Action) : (Next.preempted a e s' acts').fold f₁ f₂ f₃ f₄ = f₃ a e s' acts' := rfl
theorem fold_call {β : Type} (f₁ : State → β) (f₂ : β) (f₃ : Action → Event → State → List Action → β) (f₄ : Action → β) (a : Action) :
    (Next.call a).fold f₁ f₂ f₃ f₄ = f₄ a := rfl

/-! ## Non-vacuity: each hypothesis can hold -/

example : (Next.call .prepare).fold (fun _ => 0) 1 (fun _ _ _ _ => 2) (fun _ => 3) = 3 := fold_call _ _ _ _ _
example : (Next.stop start.1).fold (fun _ => 0) 1 (fun _ _ _ _ => 2) (fun _ => 3) = 0 := fold_stop _ _ _ _ _
example : Next.refuse.fold (fun _ => 0) 1 (fun _ _ _ _ => 2) (fun _ => 3) = 1 := fold_refuse _ _ _ _
example : (Next.preempted .prepare .cleaned start.1 []).fold (fun _ => 0) 1 (fun _ _ _ _ => 2) (fun _ => 3) = 2 := fold_preempted _ _ _ _ _ _ _ _
example : needsWorld [] = false := rfl
example : needsWorld [Action.prepare, Action.cleanup] = false := rfl
example : needsWorld [Action.prepare] = true := rfl
example : (start.2 = [Action.prepare]) ∧ needsWorld start.2 = true := ⟨rfl, rfl⟩
/-- The world's lease loss meets the machine's first call: `prepare` is pre-empted, not called. -/
example : ∃ s' acts', next ⟨1, []⟩ start.1 start.2 (some .leaseLost) = .preempted .prepare .leaseLost s' acts' :=
  ⟨_, _, rfl⟩
example : next ⟨1, []⟩ start.1 start.2 none = .call .prepare := rfl
example : ∃ a, next ⟨1, []⟩ start.1 start.2 none = .call a := ⟨_, rfl⟩
example : next ⟨1, []⟩ start.1 [] none = .stop start.1 := rfl
example : ∃ s' acts', next ⟨1, []⟩ start.1 start.2 (some .deadline) = .preempted .prepare .deadline s' acts' ∧ (s', acts') = step ⟨1, []⟩ start.1 .deadline :=
  ⟨_, _, rfl, rfl⟩
example : afterCall ⟨1, []⟩ start.1 none = (start.1, []) := rfl
example : refuseTwoMsg = "the machine asked for more than one action at once" := rfl
example : (refuseTwoM : Except IO.Error State) = .error (IO.userError refuseTwoMsg) := rfl
example : tryCatch (refuseTwoM : Except IO.Error State) (fun _ => pure start.1) = .ok start.1 := rfl

end LungSpec.OrchestrateDrive
