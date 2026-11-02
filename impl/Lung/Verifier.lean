/-! # The verifier port: the checks behind the finish gate (decision 0007)

The policy (when to ask, how often, what a refusal does) is the machine's and is proved (`LungSpec.System.gate_*`). This is the
handler that answers the question the machine asks: *may this reply be a finish?* It returns the feedback if not. The contract:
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

/-- The guest prints `[exit N]` before the output of a failed command, and a bare `[exit 0]` for a command that succeeded with no
output (a reading that once made every silent success look like a failure). -/
def verifyFailed (out : String) (ok : Bool) : Bool := (out.startsWith "[exit " && out != "[exit 0]") || !ok

/-- Some feedback when the finish is refused, none when it passes. `strike` runs a command (in the jail) and returns whether it ran
and its rendered output; `changed` asks whether the workspace differs from its last commit. -/
def check (g : Cfg) (text : String) (strike : String → IO (Bool × String)) (changed : IO Bool) (excerpt : String → IO String) :
    IO (Option String) := do
  if let some m := g.members then
    -- a finish waits for the members still running: what they report goes back to the agent, which must act on it
    let fin ← m.awaitAll
    if !fin.isEmpty then
      return some ("[members finished; act on what they reported before you finish:\n" ++ "\n".intercalate fin ++ "]")
    let open_ ← m.unsettled
    if !open_.isEmpty then
      return some s!"[you may not finish yet: {", ".intercalate open_}. Call a tool to settle it; do not just say what you will do.]"
  if let some pat := g.pattern then
    if !text.contains pat then
      return some s!"[your answer must contain '{pat}'. If you still need to check something, call the tool; otherwise finish your answer with it.]"
  if g.requireChange then
    if !(← changed) then
      return some "[you have not changed any file yet. The task is to modify the workspace; make the change and then finish.]"
  if let some vcmd := g.verify then
    let (ok, out) ← strike vcmd
    if verifyFailed out ok then
      return some s!"[verifier failed: `{vcmd}`. You may not finish until it passes. Output:\n{← excerpt out}]"
  return none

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
