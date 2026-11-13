import Lung.OrchestrateCommit
/-! # The harness commit against real git

A scratch repository with an identity configured (`git config user.name/user.email` in it, so the port itself passes no `-c user.name`) stands in for a run's worktree. `commitWork` returns `.ok none`
when nothing changed and leaves HEAD where it was; commits a tracked edit and an untracked file as one commit whose sha is the new HEAD, the message carrying `Task-ID:` and `Agent-Run:` only when a run
was named; honours an excludes file so a `*.o` never rides along; takes only the subject's FIRST LINE into the subject line; and returns git's own words when the directory is not a repository. The
suite shows it can fail: a commit that commits nothing and a commit that ignores the excludes file are each caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateCommitCheck
open Lung.OrchestrateCommit Lung.OrchestrateWorkspace

/-- Carried text compared for the suite's own assertions (test code, never a decision of the port). -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def must (dir : String) (args : Array String) : IO Unit := do
  match ← git dir args with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"git {args} in {dir}: {e}")

/-- A scratch repository at `dir` with one commit and an identity of its own. -/
def scratchRepo (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  must dir #["init", "-q"]
  must dir #["config", "user.name", "t"]
  must dir #["config", "user.email", "t@t"]
  IO.FS.writeFile s!"{dir}/a.txt" "one\n"
  must dir #["add", "a.txt"]
  must dir #["commit", "-q", "-m", "init"]

/-- Every expectation the port must meet, given a commit function; the lines it returns are the ones that failed. -/
def checks (commitFn : String → Option String → String → String → Option String → IO (Except String (Option String))) : IO (List String) := do
  let tmp := (← IO.FS.createTempDir).toString
  let mut bad : List String := []
  let head (dir : String) : IO (Option String) := do pure ((← git dir #["rev-parse", "HEAD"]).toOption.map trimmed)
  let tracked (dir : String) (f : String) : IO Bool := do pure ((← git dir #["ls-files", "--error-unmatch", f]).toOption.isSome)
  let lastMessage (dir : String) : IO String := do pure ((← git dir #["log", "-1", "--format=%B"]).toOption.getD "")
  let commitCount (dir : String) : IO Nat := do pure ((← git dir #["rev-list", "--count", "HEAD"]).toOption.map (fun s => (trimmed s).toNat?.getD 0) |>.getD 0)
  -- (a) nothing changed: .ok none, and no new commit
  let clean := s!"{tmp}/clean"
  scratchRepo clean
  let before ← head clean
  match ← commitFn clean none "t-a" "a subject" none with
  | .error e => bad := bad ++ [s!"a clean worktree was an error: {e}"]
  | .ok none => pure ()
  | .ok (some sha) => bad := bad ++ [s!"a clean worktree committed {sha}"]
  if (← head clean) != before then bad := bad ++ ["a clean worktree moved HEAD"]
  -- (b) a tracked edit and an untracked file: one commit, both files, the typed message
  let work := s!"{tmp}/work"
  scratchRepo work
  let base ← head work
  let n0 ← commitCount work
  IO.FS.writeFile s!"{work}/a.txt" "two\n"
  IO.FS.writeFile s!"{work}/new.txt" "n\n"
  match ← commitFn work none "t-b" "the first line\nthe second line" (some "kept/t-b") with
  | .error e => bad := bad ++ [s!"the commit failed: {e}"]
  | .ok none => bad := bad ++ ["the change was not committed (.ok none)"]
  | .ok (some sha) =>
    if (← head work) != some sha then bad := bad ++ [s!"the sha {sha} is not the repository's HEAD"]
    if sha == base.getD "" then bad := bad ++ ["the commit is the base commit"]
    if (← commitCount work) != n0 + 1 then bad := bad ++ ["the change is not exactly one commit"]
    unless ← tracked work "a.txt" do bad := bad ++ ["a.txt is not in the commit"]
    unless ← tracked work "new.txt" do bad := bad ++ ["new.txt is not in the commit"]
    let msg ← lastMessage work
    unless has msg "Task-ID: t-b" do bad := bad ++ ["the message has no Task-ID line"]
    unless has msg "Agent-Run: kept/t-b" do bad := bad ++ ["the message has no Agent-Run line when a run was named"]
  -- (b') the same, with no run named: no Agent-Run line
  IO.FS.writeFile s!"{work}/b.txt" "b\n"
  match ← commitFn work none "t-b2" "another subject" none with
  | .error e => bad := bad ++ [s!"the second commit failed: {e}"]
  | .ok none => bad := bad ++ ["the second change was not committed"]
  | .ok (some _) =>
    let msg ← lastMessage work
    unless has msg "Task-ID: t-b2" do bad := bad ++ ["the second message has no Task-ID line"]
    if has msg "Agent-Run:" then bad := bad ++ ["the message has an Agent-Run line when no run was named"]
  -- (c) an excludes file: the *.o never rides along
  let ex := s!"{tmp}/excludes"
  IO.FS.writeFile ex "*.o\n"
  IO.FS.writeFile s!"{work}/mod.o" "obj\n"
  IO.FS.writeFile s!"{work}/c.txt" "c\n"
  match ← commitFn work (some ex) "t-c" "an excludes file" none with
  | .error e => bad := bad ++ [s!"the commit with an excludes file failed: {e}"]
  | .ok none => bad := bad ++ ["a tracked-out change was not committed"]
  | .ok (some _) =>
    if ← tracked work "mod.o" then bad := bad ++ ["a file the excludes file matches was committed"]
    unless ← tracked work "c.txt" do bad := bad ++ ["a file the excludes file does not match was left out"]
  -- (d) a multi-line subject: the subject line is the first line alone
  IO.FS.writeFile s!"{work}/d.txt" "d\n"
  match ← commitFn work none "t-d" "the first line\nthe second line" none with
  | .error e => bad := bad ++ [s!"the multi-line subject failed: {e}"]
  | .ok none => bad := bad ++ ["the multi-line subject's change was not committed"]
  | .ok (some _) =>
    let msg ← lastMessage work
    unless has msg "the first line" do bad := bad ++ ["the subject line lacks the subject's first line"]
    if has msg "the second line" then bad := bad ++ ["the subject's second line reached the message"]
  -- (e) a directory that is not a repository: words, not a crash
  let plain := s!"{tmp}/plain"
  IO.FS.createDirAll plain
  match ← commitFn plain none "t-e" "a subject" none with
  | .ok _ => bad := bad ++ ["a directory that is not a repository was accepted"]
  | .error e => if e.isEmpty then bad := bad ++ ["the failure carried no words"]
  IO.FS.removeDirAll tmp
  pure bad

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← checks commitWork
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-commit] {l}"
    bad := bad + 1
  -- the suite can fail: a commit that commits nothing
  let nothing (_ : String) (_ : Option String) (_ : String) (_ : String) (_ : Option String) : IO (Except String (Option String)) := pure (.ok none)
  if (← checks nothing).isEmpty then IO.eprintln "[orchestrate-commit] a function that commits nothing passes (the suite cannot fail)"; bad := bad + 1
  -- the suite can fail: a commit that ignores the excludes file
  let ignores (work : String) (_ : Option String) (taskId : String) (subject : String) (run : Option String) : IO (Except String (Option String)) :=
    commitWork work none taskId subject run
  if (← checks ignores).isEmpty then IO.eprintln "[orchestrate-commit] a commit that ignores the excludes file passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateCommitCheck
