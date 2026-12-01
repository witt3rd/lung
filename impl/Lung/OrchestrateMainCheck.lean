import LeanJson.Compat
import Lung.OrchestrateMain
import Lung.OrchestrateWorkspaceCheck
/-! # The entry point's run spec, and the entry point itself on a task that cannot start

The spec decodes, and every way it can be wrong is refused by name (a missing field, an environment value that is neither a string nor null, a command that is not a list of strings): never defaulted. `main` on a
spec whose worktree does not exist drives the real machine through its real ports (no network, no money): the machine closes the task, asks for cleanup and reports, and the trace records each of the three steps.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateMainCheck
open LeanJson.Compat Lung.OrchestrateMain Lung.OrchestrateWorkspaceCheck

def good (workdir : String) (scratch : String) : Json :=
  Json.mkObj [("fuse", 5000000000000), ("reviewers", Json.arr #[]), ("deadlineMs", Json.null), ("workdir", workdir), ("journal", s!"{scratch}/j"), ("scratch", scratch),
    ("taskId", "t-1"), ("prompt", "do it"), ("lander", Json.arr #["mise", "exec", "--", ".land/land-direct"]),
    ("agent", Json.mkObj [("command", Json.arr #["bash", "-c", "true"]), ("cwd", "/"), ("session", true), ("env", Json.mkObj [("A", "1"), ("B", Json.null)])])]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[orchestrate-main] {m}"
  -- decoding
  match RunSpec.ofJson (good "/w" "/s") with
  | .error e => fail s!"a good spec did not decode: {e}"; bad := bad + 1
  | .ok s =>
    if s.cfg.fuse != 5000000000000 || s.agent.taskId != "t-1" || s.lander != #["mise", "exec", "--", ".land/land-direct"] || s.agent.env != #[("A", some "1"), ("B", none)] || s.agent.command != #["bash", "-c", "true"] || s.deadlineMs.isSome then
      fail "a good spec decoded to the wrong values"; bad := bad + 1
  let drop (k : String) (j : Json) : Json := match j with | .obj o => Json.mkObj (o.toList.filter (·.1 ≠ k)) | x => x
  for k in ["fuse", "reviewers", "lander", "workdir", "journal", "scratch", "taskId", "prompt", "agent"] do
    if (RunSpec.ofJson (drop k (good "/w" "/s"))).toOption.isSome then fail s!"a spec with no {k} decoded"; bad := bad + 1
  let badEnv := (good "/w" "/s").setObjVal! "agent" (Json.mkObj [("command", Json.arr #["x"]), ("cwd", "/"), ("session", true), ("env", Json.mkObj [("A", (3 : Nat))])])
  if (RunSpec.ofJson badEnv).toOption.isSome then fail "an environment value that is a number decoded"; bad := bad + 1
  -- main on a worktree that does not exist: prepare fails, the machine cleans up and reports; the trace has the three steps
  let tmp := (← IO.FS.createTempDir).toString
  try
    let scratch := s!"{tmp}/scratch"
    IO.FS.writeFile s!"{tmp}/spec.json" (good s!"{tmp}/no-worktree" scratch).compress
    let rc ← Lung.OrchestrateMain.main [s!"{tmp}/spec.json"]
    if rc != 0 then fail s!"main exited {rc}"; bad := bad + 1
    let trace ← (IO.FS.readFile s!"{scratch}/trace.jsonl") <|> pure ""
    let lines := (trace.splitOn "\n").filter (· ≠ "")
    unless lines.length == 3 && has trace "preparedFailed" && has trace "cleaned" do fail s!"the trace of a task that could not start is not prepare, cleanup, report: {trace}"; bad := bad + 1
    if (← Lung.OrchestrateMain.main []) != 2 || (← Lung.OrchestrateMain.main [s!"{tmp}/nope.json"]).toNat == 0 then fail "main accepted no spec, or a missing file"; bad := bad + 1
  catch e => fail s!"threw: {e}"; bad := bad + 1
  IO.FS.removeDirAll tmp
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateMainCheck
