import Lung.OrchestrateAgent
import Lung.OrchestrateEndCheck
import Lung.OrchestrateWorkspaceCheck
/-! # The agent port against a fake agent and real journals

The agent is a shell script that records the arguments and environment it was given, prints a line on stdout and one on stderr, and exits with a code the test sets; the journals are written by the journal's
own writer (as `Lung.OrchestrateEndCheck` does) before it runs, so the port reads real records; the worktree is a real git repository. Checked: a first run gets the prompt and the environment, and its output
(both streams) is in `agent.out`; a resume gets `--continue JOURNAL --message-file F` with the feedback whole in F, and its cost is the DELTA of the journal's spend; a done end commits the change and reports
the sha; a blocked end commits nothing; a journal with no end is the typed `noFinish`; a commit that fails is `runFailed`; under the session switch the last round end is the end. The suite shows it can fail:
a launcher that ignores the resume mode and one that reports the cumulative spend are each caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateAgentCheck
open VbmOrchestrator Lung.OrchestrateAgent Lung.OrchestrateWorkspace Lung.OrchestrateEndCheck Lung.OrchestrateWorkspaceCheck
open LungSpec.CallNumbers (Rec)
open VbmWork (Outcome)

def same (a b : Event) : Bool := toString (repr a) == toString (repr b)

def body (tmp : String) (run : Lung.OrchestrateAgent.Spec → IO.Ref Nat → Nat → AgentMode → IO Event) : IO (List String) := do
  let mut bad : List String := []
  let fake := s!"{tmp}/fake-agent"
  IO.FS.writeFile fake "#!/bin/sh\nprintf '%s\\n' \"$@\" > \"$FAKE_DIR/args\"\nprintf '%s\\n' \"$FAKE_DIR\" > \"$FAKE_DIR/env\"\necho out-line\necho err-line >&2\nexit ${FAKE_EXIT:-0}\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights fake { user := rwx, group := rwx, other := rwx }
  -- the worktree: a real repository with one commit
  let wt := s!"{tmp}/wt"
  IO.FS.createDirAll wt
  let _ ← exec "git" #["init", "-q", "-b", "main", wt]
  must wt #["config", "user.name", "t"]
  must wt #["config", "user.email", "t@t"]
  IO.FS.writeFile s!"{wt}/a.txt" "one\n"
  must wt #["add", "a.txt"]
  must wt #["commit", "-q", "-m", "init"]
  let head : IO String := do pure ((← git wt #["rev-parse", "HEAD"]).toOption.map trimmed |>.getD "")
  let mk (journal : String) (exit : Nat := 0) (session := false) : Lung.OrchestrateAgent.Spec :=
    { bin := fake, cwd := tmp, env := #[("FAKE_DIR", some tmp), ("FAKE_EXIT", some (toString exit))], workdir := wt, journal, scratch := s!"{tmp}/scratch",
      prompt := "do the thing", session, taskId := "t-1", subject := "do the thing\nsecond line", agentRun := some "kept/t-1" }
  let doneO := Outcome.done []
  -- (a) a first run: the prompt and the environment arrive, both streams are kept, a done end commits the change and reports the sha and the round's cost
  let ja ← writeJournal tmp "a" [Rec.toEntry (call true (some 7)), Rec.toEntry (call true (some 5)), LungSpec.Outcome.record doneO]
  IO.FS.writeFile s!"{wt}/a.txt" "two\n"
  let prev ← IO.mkRef 0
  let ea ← run (mk ja) prev 1 .first
  let sha ← head
  if !same ea (.agentFinished doneO (some sha) 12) then bad := bad ++ [s!"(a) a done run reported {repr ea}, not the done outcome, the HEAD {sha} and 12 picodollars"]
  if sha.isEmpty || (← git wt #["log", "--format=%B", "-1"]).toOption.map (has · "Task-ID: t-1") != some true then bad := bad ++ ["(a) the commit lacks its Task-ID trailer"]
  if (← (IO.FS.readFile s!"{tmp}/args") <|> pure "") != "do the thing\n" then bad := bad ++ ["(a) the agent did not get the prompt as its only argument"]
  if (← (IO.FS.readFile s!"{tmp}/env") <|> pure "") != s!"{tmp}\n" then bad := bad ++ ["(a) the agent did not get the environment"]
  let out ← (IO.FS.readFile s!"{tmp}/scratch/agent.out") <|> pure ""
  unless has out "out-line" && has out "err-line" do bad := bad ++ [s!"(a) agent.out lacks a stream: {out}"]
  let stale ← run (mk ja 2) prev 2 (.resume (.checks "failed"))
  if !same stale (.agentFinished (LungSpec.AgentEnd.noEnd 2) none 0) then bad := bad ++ [s!"stale direct end: {repr stale}"]
  -- (b) a resume: the SAME session continued with the failure whole in a file; the cost is this round's, not the journal's total; nothing new to commit is a typed `none`
  let jb ← writeJournal tmp "b" [Rec.toEntry (call true (some 7)), Rec.toEntry (call true (some 5)), Rec.toEntry (call true (some 3)), LungSpec.Outcome.record doneO]
  let fb := Feedback.checks "tests failed: X\nsecond line"
  let prevB ← IO.mkRef 12
  let next := s!"{tmp}/continued.journal"
  let b := mk next
  let eb ← run { b with launch := #["sh", "-ec", "cp \"$1\" \"$2\"; cp \"$1.sig\" \"$2.sig\"; shift 2; exec \"$@\"", "_", jb, next] } prevB 2 (.resume fb)
  if !same eb (.agentFinished doneO none 3) then bad := bad ++ [s!"(b) a resumed round reported {repr eb}, not done, no new commit and the 3 picodollars of this round"]
  let args := (← (IO.FS.readFile s!"{tmp}/args") <|> pure "")
  if args != s!"--continue\n{next}\n--message-file\n{tmp}/scratch/feedback-2.txt\n" then bad := bad ++ [s!"(b) a resume was started with {args.replace "\n" " "}"]
  if (← (IO.FS.readFile s!"{tmp}/scratch/feedback-2.txt") <|> pure "") != LungSpec.OrchestrateAgentRead.framed fb then bad := bad ++ ["(b) the feedback file is not the framed failure"]
  -- (c) a blocked end commits nothing, even with a change in the worktree
  let jc ← writeJournal tmp "c" [Rec.toEntry (call true (some 1)), LungSpec.Outcome.record (.blocked .budget "spent" [])]
  IO.FS.writeFile s!"{wt}/a.txt" "three\n"
  let h0 ← head
  let ec ← run (mk jc) (← IO.mkRef 0) 1 .first
  if !same ec (.agentFinished (.blocked .budget "spent" []) none 1) then bad := bad ++ [s!"(c) a blocked run reported {repr ec}"]
  if (← head) != h0 then bad := bad ++ ["(c) a blocked end was committed"]
  -- (d) a journal with no end: the typed `noFinish`, the exit code carried as a number, nothing committed
  let jd ← writeJournal tmp "d" []
  let ed ← run (mk jd 3) (← IO.mkRef 0) 1 .first
  if !same ed (.agentFinished (LungSpec.AgentEnd.noEnd 3) none 0) then bad := bad ++ [s!"(d) a run that left no end reported {repr ed}"]
  -- (e) a commit that fails: the typed `runFailed`, no commit
  let ee ← run { mk ja with workdir := s!"{tmp}/not-a-repo" } (← IO.mkRef 0) 1 .first
  match ee with
  | .agentFinished (.blocked .runFailed _ _) none _ => pure ()
  | other => bad := bad ++ [s!"(e) a failing commit reported {repr other}"]
  -- (f) under the session switch the LAST round end is the run's end
  let r2 := Outcome.blocked .noFinish "the final call made no valid finish" []
  let jf ← writeJournal tmp "f" [LungSpec.Session.roundRecord doneO, LungSpec.Session.roundRecord r2]
  let ef ← run (mk jf 0 true) (← IO.mkRef 0) 1 .first
  if !same ef (.agentFinished r2 none 0) then bad := bad ++ [s!"(f) a session's end reported {repr ef}, not its last round end"]
  -- (g) the output is kept WHILE the agent runs: a line it printed is in agent.out before it exits (a reader that waits for a full buffer shows nothing until the end)
  let slow := s!"{tmp}/slow-agent"
  IO.FS.writeFile slow "#!/bin/sh\necho first-line\ni=0\nwhile [ ! -e \"$FAKE_DIR/go\" ] && [ $i -lt 150 ]; do sleep 0.1; i=$((i+1)); done\necho second-line\n"
  IO.setAccessRights slow { user := rwx, group := rwx, other := rwx }
  let jg ← writeJournal tmp "g" [LungSpec.Outcome.record doneO]
  let task ← IO.asTask (run { mk jg with bin := slow, scratch := s!"{tmp}/scratch-g" } (← IO.mkRef 0) 1 .first)
  let mut seen := false
  for _ in List.range 100 do
    unless seen do
      if has ((← (IO.FS.readFile s!"{tmp}/scratch-g/agent.out") <|> pure "")) "first-line" then seen := true
      else IO.sleep 100
  IO.FS.writeFile s!"{tmp}/go" "1"
  let _ ← IO.wait task
  unless seen do bad := bad ++ ["(g) a line the agent printed was not in agent.out while it ran"]
  pure bad

def checks (run : Lung.OrchestrateAgent.Spec → IO.Ref Nat → Nat → AgentMode → IO Event) : IO (List String) := do
  let tmp := (← IO.FS.createTempDir).toString
  try body tmp run finally IO.FS.removeDirAll tmp

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← checks runPort
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-agent] {l}"
    bad := bad + 1
  let ignoresMode (sp : Lung.OrchestrateAgent.Spec) (prev : IO.Ref Nat) (r : Nat) (_ : AgentMode) : IO Event := runPort sp prev r .first
  if (← checks ignoresMode).isEmpty then IO.eprintln "[orchestrate-agent] a launcher that ignores the resume mode passes (the suite cannot fail)"; bad := bad + 1
  let cumulative (sp : Lung.OrchestrateAgent.Spec) (prev : IO.Ref Nat) (r : Nat) (m : AgentMode) : IO Event := do prev.set 0; runPort sp prev r m
  if (← checks cumulative).isEmpty then IO.eprintln "[orchestrate-agent] a port that reports the cumulative spend passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateAgentCheck
