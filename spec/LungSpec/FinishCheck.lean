module
/-! # What may finish: the checks behind the gate, as a spec (decision 0007: the deciding leaves the handler)

`LungSpec.Verifier` (the gate laws) says *when* the verifier is asked and what a pass or a refusal does to the loop. What it asks was
`Lung.Verifier.check`, an I/O handler that also decided: which checks a configuration means, in what order they run, what counts as a
failure (a silent success is not one), and what the refusal says. All of that is here, pure and total. The handler now only answers
questions (wait for the members, ask whether the workspace changed, run the verify command in the jail, excerpt an output out of line).

* **A check** is one of five questions (`Check`); `plan` turns a configuration into the ordered list of the checks it names.
* A check has a typed answer (`Check.Ans`), and `Check.failed` decides from the answer alone whether it refuses; `Check.feedback` is what
  the agent is told. Nothing else decides.
* `runM` asks the checks in plan order, **stopping at the first refusal** (a check after it is never asked: no verify command is run for a
  reply whose pattern is already missing). It is generic over the monad, so the handler runs the very function the theorems are about, in `IO`;
  `runM_id` ties it to the pure `run` that the theorems are stated on.

**Refusal by construction** (`run_none_iff`): a finish passes if and only if every configured check, as answered, did not fail; and
`run_some` says a refusal is the first failing check's feedback, with every check before it passed. `silent_success_passes` and
`not_run_refuses` pin the one reading that once went wrong: a bare `[exit 0]` is a success, a command that could not run is a failure.
Not proved: that the answers are true (the jail ran the command, `git status` said what it said); that the feedback wording persuades. The
golden test `impl/Lung/FinishCheck.lean` pins every string and the order of the questions byte for byte. -/

@[expose] public section

namespace LungSpec.FinishCheck

/-- What a configuration asks for (the handler's `Cfg` less the means of answering). -/
structure Cfg where
  members : Bool := false          -- a steward's or chief's members: open work refuses a finish
  pattern : Option String := none  -- the final answer must contain this
  verify : Option String := none   -- a command, run in the jail, that must pass
  requireChange : Bool := false    -- the workspace must differ from its last commit

/-- One question the finish gate can ask. -/
inductive Check
  | finished              -- members that finished while we waited: what they reported goes back to the agent
  | open_                 -- work still open
  | pattern (pat : String)
  | change
  | verify (cmd : String)
  deriving DecidableEq

/-- The answer to a question, typed by the question. -/
abbrev Check.Ans : Check → Type
  | .finished => List String
  | .open_ => List String
  | .pattern _ => Unit
  | .change => Bool
  | .verify _ => Bool × String      -- did it run, and its rendered output

/-- The checks a configuration names, in the order they are asked. -/
def plan (c : Cfg) : List Check :=
  (if c.members then [Check.finished, Check.open_] else []) ++
  (match c.pattern with | some p => [Check.pattern p] | none => []) ++
  (if c.requireChange then [Check.change] else []) ++
  (match c.verify with | some v => [Check.verify v] | none => [])

/-- The guest prints `[exit N]` before the output of a failed command, and a bare `[exit 0]` for a command that succeeded with no
output (a reading that once made every silent success look like a failure). -/
def verifyFailed (out : String) (ok : Bool) : Bool := (out.startsWith "[exit " && out != "[exit 0]") || !ok

/-- Does the answer refuse the finish? `text` is the reply that would finish. -/
def Check.failed (text : String) : (c : Check) → c.Ans → Bool
  | .finished, fin => !fin.isEmpty
  | .open_, o => !o.isEmpty
  | .pattern p, _ => !text.contains p
  | .change, changed => !changed
  | .verify _, (ok, out) => verifyFailed out ok

/-- The output the refusal carries (excerpted out of line by the handler); only a verify command has one. -/
def Check.shown : (c : Check) → c.Ans → Option String
  | .verify _, (_, out) => some out
  | _, _ => none

/-- The excerpt of the shown output, `""` when the check shows none (and then nothing is excerpted). -/
def Check.shownEx (ex : String → String) (c : Check) (a : c.Ans) : String :=
  match c.shown a with | some o => ex o | none => ""

/-- What the agent is told when the check refuses, between the brackets; `ex` is the excerpt of `shown`. -/
def Check.body : (c : Check) → c.Ans → String → String
  | .finished, fin, _ => "members finished; act on what they reported before you finish:\n" ++ "\n".intercalate fin
  | .open_, o, _ => "you may not finish yet: " ++ ", ".intercalate o ++ ". Call a tool to settle it; do not just say what you will do."
  | .pattern p, _, _ => "your answer must contain '" ++ p ++ "'. If you still need to check something, call the tool; otherwise finish your answer with it."
  | .change, _, _ => "you have not changed any file yet. The task is to modify the workspace; make the change and then finish."
  | .verify cmd, _, ex => "verifier failed: `" ++ cmd ++ "`. You may not finish until it passes. Output:\n" ++ ex

/-- What the agent is told: always a bracketed statement, which is how the model tells the tool's words from content. -/
def Check.feedback (c : Check) (a : c.Ans) (ex : String) : String := "[" ++ c.body a ex ++ "]"

/-- The pure verdict: the first failing check's feedback, none when every check passed. `obs` answers every question, `ex` excerpts. -/
def run (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) (cs : List Check) : Option String :=
  cs.findSome? fun c =>
    if c.failed text (obs c) then some (c.feedback (obs c) (c.shownEx ex (obs c)))
    else none

/-- The same, asked one question at a time in any monad: a question is asked only when every earlier check passed, and the excerpt only
when the check shows an output and refused. The handler runs this in `IO`. -/
def runM {m : Type → Type} [Monad m] (text : String) (observe : (c : Check) → m c.Ans) (excerpt : String → m String)
    (cs : List Check) : m (Option String) :=
  cs.findSomeM? fun c => do
    let a ← observe c
    if c.failed text a then
      let ex ← match c.shown a with
        | some o => excerpt o
        | none => pure ""
      pure (some (c.feedback a ex))
    else pure none

/-- **`runM` is `run`** (in the identity monad: the questions are answered by a function, the excerpt is pure). -/
theorem runM_id (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) (cs : List Check) :
    Id.run (runM (m := Id) text (fun c => pure (obs c)) (fun s => pure (ex s)) cs) = run text obs ex cs := by
  induction cs with
  | nil => simp [runM, run, List.findSomeM?_nil]
  | cons c t ih =>
    simp only [runM, run, List.findSomeM?_cons, List.findSome?] at *
    by_cases h : c.failed text (obs c) = true
    · cases hs : c.shown (obs c) <;> simp [h, hs, Check.shownEx, Id.run, pure, bind]
    · have h' : c.failed text (obs c) = false := by simpa using h
      simpa [h', Id.run, pure, bind] using ih

/-! ## Refusal by construction -/

/-- A check is configured exactly when the configuration names it. -/
theorem mem_plan (c : Cfg) (k : Check) :
    k ∈ plan c ↔ (c.members = true ∧ (k = .finished ∨ k = .open_)) ∨ (∃ p, c.pattern = some p ∧ k = .pattern p) ∨
      (c.requireChange = true ∧ k = .change) ∨ (∃ v, c.verify = some v ∧ k = .verify v) := by
  unfold plan
  cases hm : c.members <;> cases hp : c.pattern <;> cases hr : c.requireChange <;> cases hv : c.verify <;> simp [or_assoc]

/-- **A finish passes if and only if every configured check, as answered, did not fail.** -/
theorem run_none_iff (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) (c : Cfg) :
    run text obs ex (plan c) = none ↔ ∀ k ∈ plan c, k.failed text (obs k) = false := by
  unfold run
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h k hk
    have := h k hk
    by_cases hf : k.failed text (obs k) = true
    · simp [hf] at this
    · simpa using hf
  · intro h k hk
    simp [h k hk]

theorem run_cons (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) (x : Check) (t : List Check) :
    run text obs ex (x :: t) =
      if x.failed text (obs x) then some (x.feedback (obs x) (x.shownEx ex (obs x))) else run text obs ex t := by
  unfold run
  rw [List.findSome?_cons]
  by_cases h : x.failed text (obs x) = true <;> simp [h]

/-- **A refusal is the first failing check's feedback**, and every check before it passed. -/
theorem run_some (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) (cs : List Check) (msg : String)
    (h : run text obs ex cs = some msg) :
    ∃ pre k post, cs = pre ++ k :: post ∧ (∀ j ∈ pre, j.failed text (obs j) = false) ∧ k.failed text (obs k) = true ∧
      msg = k.feedback (obs k) (k.shownEx ex (obs k)) := by
  induction cs generalizing msg with
  | nil => simp [run] at h
  | cons x t ih =>
    rw [run_cons] at h
    by_cases hx : x.failed text (obs x) = true
    · simp only [hx, ite_true, Option.some.injEq] at h
      exact ⟨[], x, t, rfl, by simp, hx, h.symm⟩
    · have hx' : x.failed text (obs x) = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, ite_false] at h
      obtain ⟨pre, k, post, e, hp, hk, hm⟩ := ih msg h
      refine ⟨x :: pre, k, post, by simp [e], ?_, hk, hm⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hx'
      · exact hp j hj

/-- **Nothing configured, nothing refused.** -/
theorem run_default (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) :
    run text obs ex (plan {}) = none := by
  simp [plan, run]

/-- **A refusal needs a configured check that failed**: with nothing failing, the answer is a pass, whatever is configured. -/
theorem run_pass (text : String) (obs : (c : Check) → c.Ans) (ex : String → String) (cs : List Check)
    (h : ∀ k ∈ cs, k.failed text (obs k) = false) : run text obs ex cs = none := by
  induction cs with
  | nil => rfl
  | cons x t ih =>
    rw [run_cons, h x (by simp)]
    simpa using ih (fun k hk => h k (by simp [hk]))

/-! ## The readings that once went wrong -/

/-- **A silent success is a success**: the bare `[exit 0]` a succeeded command prints is not a failure. -/
theorem silent_success_passes : verifyFailed "[exit 0]" true = false := by
  simp [verifyFailed]

/-- **A command that could not run refuses**, whatever it printed. -/
theorem not_run_refuses (out : String) : verifyFailed out false = true := by
  simp [verifyFailed]

/-- A command that ran fails exactly when it printed `[exit N]` with anything but the bare `[exit 0]`. -/
theorem verifyFailed_ran (out : String) :
    verifyFailed out true = true ↔ (out.startsWith "[exit " = true ∧ out ≠ "[exit 0]") := by
  simp [verifyFailed]

/-- A verify command shows its output; no other check shows one (so only it is excerpted, and only when it refused). -/
theorem shown_verify (cmd : String) (a : (Check.verify cmd).Ans) : (Check.verify cmd).shown a = some a.2 := by
  rcases a with ⟨_, _⟩; rfl

theorem shown_other (k : Check) (a : k.Ans) (h : ∀ cmd, k ≠ .verify cmd) : k.shown a = none := by
  cases k <;> first | rfl | exact absurd rfl (h _)

/-! ## The feedback is a statement that names its reason -/

/-- Every refusal is bracketed `[...]`. -/
theorem feedback_bracketed (k : Check) (a : k.Ans) (ex : String) : k.feedback a ex = "[" ++ k.body a ex ++ "]" := rfl

/-- The refusal for a missing pattern names the pattern. -/
theorem pattern_feedback_names (p : String) (a : (Check.pattern p).Ans) (ex : String) :
    ∃ x y, (Check.pattern p).feedback a ex = x ++ p ++ y :=
  ⟨"[" ++ "your answer must contain '", "'. If you still need to check something, call the tool; otherwise finish your answer with it." ++ "]", by
    simp only [Check.feedback, Check.body, String.append_assoc]⟩

/-- The refusal for a failing verify command names the command and carries its excerpt. -/
theorem verify_feedback_names (cmd : String) (a : (Check.verify cmd).Ans) (ex : String) :
    (∃ x y, (Check.verify cmd).feedback a ex = x ++ cmd ++ y) ∧ (∃ x y, (Check.verify cmd).feedback a ex = x ++ ex ++ y) :=
  ⟨⟨"[" ++ "verifier failed: `", "`. You may not finish until it passes. Output:\n" ++ ex ++ "]", by simp only [Check.feedback, Check.body, String.append_assoc]⟩,
   ⟨"[" ++ "verifier failed: `" ++ cmd ++ "`. You may not finish until it passes. Output:\n", "]", by simp only [Check.feedback, Check.body, String.append_assoc]⟩⟩

/-- The refusal for finished members carries what they reported, and the one for open work lists it. -/
theorem members_feedback_carry (fin : List String) (ex : String) (o : List String) :
    (∃ x y, Check.finished.feedback fin ex = x ++ "\n".intercalate fin ++ y) ∧
    (∃ x y, Check.open_.feedback o ex = x ++ ", ".intercalate o ++ y) := by
  exact ⟨⟨"[" ++ "members finished; act on what they reported before you finish:\n", "]", by simp only [Check.feedback, Check.body, String.append_assoc]⟩,
         ⟨"[" ++ "you may not finish yet: ", ". Call a tool to settle it; do not just say what you will do." ++ "]", by simp only [Check.feedback, Check.body, String.append_assoc]⟩⟩

/-! ## Non-vacuity witnesses -/

private def wCfg : Cfg := { members := true, pattern := some "OK", verify := some "test", requireChange := true }

private def wObsPass : (c : Check) → c.Ans
  | .finished => []
  | .open_ => []
  | .pattern _ => ()
  | .change => true
  | .verify _ => (true, "[exit 0]")

private def wObsFail : (c : Check) → c.Ans
  | .finished => []
  | .open_ => ["task-1"]
  | .pattern _ => ()
  | .change => false
  | .verify _ => (false, "err")

/-- Non-vacuity for `runM_id` and `mem_plan`: `runM` in `Id` matches `run`, and `Check.verify "test"` is in `plan wCfg`. -/
example :
    Id.run (runM (m := Id) "OK" (fun c => pure (wObsPass c)) (fun s => pure s) (plan wCfg)) =
      run "OK" wObsPass (fun s => s) (plan wCfg) ∧
    (Check.verify "test" ∈ plan wCfg ↔
      (wCfg.members = true ∧ (Check.verify "test" = .finished ∨ Check.verify "test" = .open_)) ∨
      (∃ p, wCfg.pattern = some p ∧ Check.verify "test" = .pattern p) ∨
      (wCfg.requireChange = true ∧ Check.verify "test" = .change) ∨
      (∃ v, wCfg.verify = some v ∧ Check.verify "test" = .verify v)) :=
  ⟨runM_id "OK" wObsPass (fun s => s) (plan wCfg), mem_plan wCfg (.verify "test")⟩

/-- Non-vacuity for `run_none_iff` and `run_pass`: all checks in `plan wCfg` pass under `wObsPass` and `run` returns `none`. -/
example :
    (∀ k ∈ plan wCfg, k.failed "OK" (wObsPass k) = false) ∧
    run "OK" wObsPass (fun s => s) (plan wCfg) = none := by
  have hall : ∀ k ∈ plan wCfg, k.failed "OK" (wObsPass k) = false := by
    intro k hk
    simp [wCfg, plan] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [Check.failed, wObsPass, verifyFailed]
  exact ⟨hall, run_pass "OK" wObsPass (fun s => s) (plan wCfg) hall⟩

/-- Non-vacuity for `run_cons`, `run_some`, and `run_default`: `run` skips passing `finished`, stops at failing `open_`, and passes on empty `plan {}`. -/
example :
    run "OK" wObsFail (fun s => s) (Check.finished :: [Check.open_]) =
      run "OK" wObsFail (fun s => s) [Check.open_] ∧
    (∃ pre k post, plan wCfg = pre ++ k :: post ∧ (∀ j ∈ pre, j.failed "OK" (wObsFail j) = false) ∧
      k.failed "OK" (wObsFail k) = true ∧
      "[you may not finish yet: task-1. Call a tool to settle it; do not just say what you will do.]" =
        k.feedback (wObsFail k) (k.shownEx (fun s => s) (wObsFail k))) ∧
    run "OK" wObsFail (fun s => s) (plan {}) = none := by
  have hr : run "OK" wObsFail (fun s => s) (plan wCfg) =
      some "[you may not finish yet: task-1. Call a tool to settle it; do not just say what you will do.]" := by
    simp [run, wCfg, plan, Check.failed, wObsFail, Check.feedback, Check.body, Check.shownEx, Check.shown]
  exact ⟨run_cons "OK" wObsFail (fun s => s) Check.finished [Check.open_],
    run_some "OK" wObsFail (fun s => s) (plan wCfg) _ hr,
    run_default "OK" wObsFail (fun s => s)⟩

/-- Non-vacuity for `silent_success_passes`, `not_run_refuses`, `verifyFailed_ran`, `shown_verify`, and `shown_other`. -/
example :
    verifyFailed "[exit 0]" true = false ∧
    verifyFailed "anything" false = true ∧
    verifyFailed "[exit 1] boom" true = true ∧
    (Check.verify "t").shown (true, "out") = some "out" ∧
    Check.open_.shown ["a"] = none :=
  ⟨silent_success_passes, not_run_refuses "anything",
   (verifyFailed_ran "[exit 1] boom").mpr ⟨by simp, by decide⟩,
   shown_verify "t" (true, "out"),
   shown_other Check.open_ ["a"] (fun _ h => by cases h)⟩

/-- Non-vacuity for `feedback_bracketed`, `pattern_feedback_names`, `verify_feedback_names`, and `members_feedback_carry`. -/
example :
    Check.change.feedback true "" = "[" ++ Check.change.body true "" ++ "]" ∧
    (∃ x y, (Check.pattern "OK").feedback () "" = x ++ "OK" ++ y) ∧
    (∃ x y, (Check.verify "t").feedback (false, "err") "err" = x ++ "t" ++ y) ∧
    (∃ x y, (Check.verify "t").feedback (false, "err") "err" = x ++ "err" ++ y) ∧
    (∃ x y, Check.finished.feedback ["done"] "" = x ++ "\n".intercalate ["done"] ++ y) ∧
    (∃ x y, Check.open_.feedback ["t1"] "" = x ++ ", ".intercalate ["t1"] ++ y) :=
  ⟨feedback_bracketed Check.change true "",
   pattern_feedback_names "OK" () "",
   (verify_feedback_names "t" (false, "err") "err").1,
   (verify_feedback_names "t" (false, "err") "err").2,
   (members_feedback_carry ["done"] "" ["t1"]).1,
   (members_feedback_carry ["done"] "" ["t1"]).2⟩

end LungSpec.FinishCheck

end
