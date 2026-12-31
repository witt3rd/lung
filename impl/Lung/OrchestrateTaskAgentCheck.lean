import Lung.OrchestrateTaskAgent
import Lung.OrchestrateEndCheck
import Lung.OrchestrateWorkspaceCheck
/-! # The first deployment's agent port against a fake `scripts/task` and real journals

The command is a shell script standing in for `scripts/task`: it records its arguments and, when told, commits in the worktree. The journals are written by the journal's own writer, the worktree is a real git
repository. Checked: a first round gets `ID PROMPT`; a resume gets `--continue ID FILE` with the failure whole in FILE; a round whose commit moved HEAD reports it and one that did not reports none (also after an
earlier round's commit); the cost is the round's delta; no typed end is `noFinish`; a blocked end reports no commit. The suite shows it can fail: a port that reports a commit when there was none and one that reports
the cumulative spend are each caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateTaskAgentCheck
open VbmOrchestrator Lung.OrchestrateTaskAgent Lung.OrchestrateWorkspace Lung.OrchestrateEndCheck Lung.OrchestrateWorkspaceCheck
open LungSpec.CallNumbers (Rec)
open VbmWork (Outcome)

def same (a b : Event) : Bool := toString (repr a) == toString (repr b)

def body (tmp : String) (run : Lung.OrchestrateTaskAgent.Spec → IO.Ref Nat → Nat → AgentMode → IO Event) : IO (List String) := do
  let mut bad : List String := []
  let fake := s!"{tmp}/fake-task"
  IO.FS.writeFile fake "#!/bin/sh\nprintf '%s\\n' \"$@\" > \"$FAKE_DIR/args\"\nif [ -n \"$FAKE_COMMIT\" ]; then echo x >> \"$FAKE_WT/a.txt\"; git -C \"$FAKE_WT\" -c user.name=t -c user.email=t@t commit -qam work; fi\nexit 0\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights fake { user := rwx, group := rwx, other := rwx }
  let wt := s!"{tmp}/wt"
  IO.FS.createDirAll wt
  let _ ← exec "git" #["init", "-q", "-b", "main", wt]
  must wt #["config", "user.name", "t"]
  must wt #["config", "user.email", "t@t"]
  IO.FS.writeFile s!"{wt}/a.txt" "one\n"
  must wt #["add", "a.txt"]
  must wt #["commit", "-q", "-m", "init"]
  let head : IO String := do pure ((← git wt #["rev-parse", "HEAD"]).toOption.map trimmed |>.getD "")
  let mk (journal : String) (commit : Bool) : Lung.OrchestrateTaskAgent.Spec :=
    { command := #[fake], cwd := tmp, env := #[("FAKE_DIR", some tmp), ("FAKE_WT", some wt), ("FAKE_COMMIT", if commit then some "1" else none)], workdir := wt, journal,
      scratch := s!"{tmp}/scratch", taskId := "t-1", prompt := "do the thing\nsecond line", session := false }
  let doneO := Outcome.done []
  -- (a) a first round: `ID PROMPT`; the round committed, so HEAD is reported; the cost is the journal's spend
  let ja ← writeJournal tmp "a" [Rec.toEntry (call true (some 7)), Rec.toEntry (call true (some 5)), LungSpec.Outcome.record doneO]
  let prev ← IO.mkRef 0
  let ea ← run (mk ja true) prev 1 .first
  let h1 ← head
  if !same ea (.agentFinished doneO (some h1) 12) then bad := bad ++ [s!"(a) a committing round reported {repr ea}"]
  if (← (IO.FS.readFile s!"{tmp}/args") <|> pure "") != "t-1\ndo the thing\nsecond line\n" then bad := bad ++ ["(a) scripts/task was not given ID and PROMPT"]
  -- (b) a resume: `--continue ID FILE`, the failure framed and whole in the file; nothing was committed THIS round, so the branch head is reported (HEAD is still the earlier round's commit: the orchestrator validates it again); the cost is the delta
  let jb ← writeJournal tmp "b" [Rec.toEntry (call true (some 7)), Rec.toEntry (call true (some 5)), Rec.toEntry (call true (some 3)), LungSpec.Outcome.record doneO]
  let fb := Feedback.checks "tests failed: X\nsecond line"
  let stale ← run { mk ja false with command := #["sh", "-c", "exit 2"] } prev 2 (.resume fb)
  if !same stale (.agentFinished (LungSpec.AgentEnd.noEnd 2) none 0) || (← prev.get) != 12 then
    bad := bad ++ [s!"failed repair inherited success or lost spend: {repr stale}"]
  let fresh (name : String) (commit : Bool) :=
    let next := s!"{tmp}/{name}.journal"
    { mk next commit with command := #["sh", "-ec", "cp \"$1\" \"$2\"; cp \"$1.sig\" \"$2.sig\"; shift 2; exec \"$@\"", "_", jb, next, fake] }
  let eb ← run (fresh "continued" false) (← IO.mkRef 12) 2 (.resume fb)
  if !same eb (.agentFinished doneO (some h1) 3) then bad := bad ++ [s!"(b) a resumed round that committed nothing must report the branch head, reported {repr eb}"]
  if (← (IO.FS.readFile s!"{tmp}/args") <|> pure "") != s!"--continue\nt-1\n{tmp}/scratch/feedback-2.txt\n" then bad := bad ++ ["(b) a resume was not started with --continue ID FILE"]
  if (← (IO.FS.readFile s!"{tmp}/scratch/feedback-2.txt") <|> pure "") != LungSpec.OrchestrateAgentRead.framed fb then bad := bad ++ ["(b) the feedback file is not the framed failure"]
  -- (b2) a FIRST round that changed nothing reports none (nothing was ever delivered)
  let eb2 ← run (mk jb false) (← IO.mkRef 15) 1 .first
  if !same eb2 (.agentFinished doneO none 0) then bad := bad ++ [s!"(b2) a first round that changed nothing reported {repr eb2}"]
  -- (c) a repair round that commits again reports the NEW commit
  let ec ← run (fresh "repaired" true) (← IO.mkRef 12) 3 (.resume fb)
  let h2 ← head
  if h2 == h1 || !same ec (.agentFinished doneO (some h2) 3) then bad := bad ++ [s!"(c) a second committing round reported {repr ec}"]
  -- (d) no typed end: the typed `noFinish`; a blocked end: reported as it stands, no commit
  let jd ← writeJournal tmp "d" []
  let ed ← run (mk jd false) (← IO.mkRef 0) 1 .first
  if !same ed (.agentFinished (LungSpec.AgentEnd.noEnd 0) none 0) then bad := bad ++ [s!"(d) a run with no end reported {repr ed}"]
  let je ← writeJournal tmp "e" [LungSpec.Outcome.record (.blocked .budget "spent" [])]
  let ee ← run (mk je false) (← IO.mkRef 0) 1 .first
  if !same ee (.agentFinished (.blocked .budget "spent" []) none 0) then bad := bad ++ [s!"(d) a blocked run reported {repr ee}"]
  pure bad

def checks (run : Lung.OrchestrateTaskAgent.Spec → IO.Ref Nat → Nat → AgentMode → IO Event) : IO (List String) := do
  let tmp := (← IO.FS.createTempDir).toString
  try body tmp run finally IO.FS.removeDirAll tmp

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← checks runPort
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-task-agent] {l}"
    bad := bad + 1
  let alwaysCommit (sp : Lung.OrchestrateTaskAgent.Spec) (prev : IO.Ref Nat) (r : Nat) (m : AgentMode) : IO Event := do
    match ← runPort sp prev r m with
    | .agentFinished o none c => pure (.agentFinished o (some "deadbeef") c)
    | e => pure e
  if (← checks alwaysCommit).isEmpty then IO.eprintln "[orchestrate-task-agent] a port that reports a commit when there was none passes (the suite cannot fail)"; bad := bad + 1
  let cumulative (sp : Lung.OrchestrateTaskAgent.Spec) (prev : IO.Ref Nat) (r : Nat) (m : AgentMode) : IO Event := do prev.set 0; runPort sp prev r m
  if (← checks cumulative).isEmpty then IO.eprintln "[orchestrate-task-agent] a port that reports the cumulative spend passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateTaskAgentCheck
