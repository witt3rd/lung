import LungSpec.FinishCheck
import LungSpec.VerifierRead
/-! # The verifier port: the checks behind the finish gate (decision 0007)

The policy (when to ask, how often, what a refusal does) is the machine's and is proved (`LungSpec.System.gate_*`), and so is the check
itself (`LungSpec.FinishCheck`: which checks a configuration names, in what order, what fails, what is said; a finish passes only if every
configured check passed). This is the handler that answers the questions that check asks (wait for the members, run the command in the
jail, ask git) and returns the feedback if the finish is refused. The contract:
no checks configured passes; a pattern that is absent refuses and names the pattern; a workspace that did not change refuses when a
change is required; a verify command that fails refuses with its output, one that succeeds passes **including a silent success**;
the first failing check is the one reported. `selfTest` is the suite every implementation of the port must pass. -/
namespace Lung.Verifier

/-- A steward's or chief's members (crew, validators, stewards): the verifier may not let it finish past work still open. -/
structure Members where
  awaitAll  : IO (List String)           -- wait for every running member; the messages they finished with
  unsettled : IO (List String)           -- the work still open, one line each

structure Cfg where
  members : Option Members := none       -- open work refuses a finish (after waiting for running members to report)
  pattern : Option String := none        -- the final answer must contain this
  verify  : Option String := none        -- a command, run in the jail, that must pass
  requireChange : Bool := false          -- the workspace must differ from its last commit
  workdir : String := "."

/-- The configuration as the spec reads it (`LungSpec.FinishCheck.plan` decides which checks it names, and in what order). -/
def Cfg.spec (g : Cfg) : LungSpec.FinishCheck.Cfg :=
  { members := g.members.isSome, pattern := g.pattern, verify := g.verify, requireChange := g.requireChange }

/-- Answer one question the spec asks: wait for the members, list the open work, ask whether the workspace changed, run the command.
No policy here: whether the answer refuses, and what is said, is `LungSpec.FinishCheck`. -/
def observe (g : Cfg) (strike : String → IO (Bool × String)) (changed : IO Bool) : (c : LungSpec.FinishCheck.Check) → IO c.Ans :=
  LungSpec.FinishCheck.Senses.observe
    { finished := do match g.members with | some m => m.awaitAll | none => pure []
      open_ := do match g.members with | some m => m.unsettled | none => pure []
      change := changed
      verify := strike }

/-- Some feedback when the finish is refused, none when it passes: `LungSpec.FinishCheck.runM` over the checks `plan` names. `strike`
runs a command (in the jail) and returns whether it ran and its rendered output; `changed` asks whether the workspace differs from its
last commit; `excerpt` keeps a long output out of line. -/
def check (g : Cfg) (text : String) (strike : String → IO (Bool × String)) (changed : IO Bool) (excerpt : String → IO String) :
    IO (Option String) :=
  LungSpec.FinishCheck.runM text (observe g strike changed) excerpt (LungSpec.FinishCheck.plan g.spec)

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[verifier conformance] FAILED: {what}"
    pure c
  let ex (s : String) : IO String := pure s
  let run (g : Cfg) (text : String) (strike : (Bool × String)) (changed : Bool) : IO (Option String) :=
    check g text (fun _ => pure strike) (pure changed) ex
  ok := (← chk "no checks passes" ((← run {} "x" (true, "") false).isNone)) && ok
  let pat : Cfg := { pattern := some "VERDICT:" }
  ok := (← chk "an absent pattern refuses and names it" (match ← run pat "done" (true, "") false with | some f => f.contains "VERDICT:" | none => false)) && ok
  ok := (← chk "a present pattern passes" ((← run pat "VERDICT: PASS" (true, "") false).isNone)) && ok
  let ch : Cfg := { requireChange := true }
  ok := (← chk "no change refuses when a change is required" ((← run ch "x" (true, "") false).isSome)) && ok
  ok := (← chk "a change passes" ((← run ch "x" (true, "") true).isNone)) && ok
  let vf : Cfg := { verify := some "make test" }
  ok := (← chk "a failing command refuses with its output" (match ← run vf "x" (true, "[exit 1]\nboom") false with | some f => f.contains "boom" | none => false)) && ok
  ok := (← chk "a command that could not run refuses" ((← run vf "x" (false, "")  false).isSome)) && ok
  ok := (← chk "a command that succeeds with output passes" ((← run vf "x" (true, "all tests passed") false).isNone)) && ok
  ok := (← chk "a silent success passes (the bare [exit 0] is not a failure)" ((← run vf "x" (true, "[exit 0]") false).isNone)) && ok
  let both : Cfg := { pattern := some "OK", verify := some "make test" }
  ok := (← chk "the first failing check is the one reported" (match ← run both "no" (true, "[exit 1]\nboom") false with | some f => f.contains "'OK'" && !f.contains "boom" | none => false)) && ok
  -- members: running members are waited for and reported; open work refuses; nothing open passes
  let ms (fin open_ : List String) : Cfg := { members := some { awaitAll := pure fin, unsettled := pure open_ } }
  ok := (← chk "a member that finished is reported back, not ignored" (match ← run (ms ["task 1: done"] []) "x" (true, "") false with | some f => f.contains "task 1: done" | none => false)) && ok
  ok := (← chk "open work refuses and names it" (match ← run (ms [] ["task 2 is 'active'"]) "x" (true, "") false with | some f => f.contains "task 2" | none => false)) && ok
  ok := (← chk "no open work and nothing running passes" ((← run (ms [] []) "x" (true, "") false).isNone)) && ok
  if ok then IO.println "verifier conformance: pattern, change and verify checks keep the contract (including a silent success): ok"; return 0
  else return 1

end Lung.Verifier
