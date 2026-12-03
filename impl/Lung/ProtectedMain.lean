import LungSpec.ProtectedPlan
/-! # `lung-protected ROOT [REV]`: the crew jail's read-only set of one repository

Thin I/O boundary over `IO.Process.output`, `IO.FS.readFile`, `IO.eprint`, and `IO.print` driving
`LungSpec.ProtectedPlan.mainM`, `gitM`, `readAtM`, and `runM`.
It DECIDES nothing: every decision and orchestration step lives in `LungSpec.ProtectedPlan` and
`LungSpec.JailProtect`. -/
namespace Lung.ProtectedMain

private def runGitIO (args : List String) : IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd := "git", args := args.toArray }
  pure (o.exitCode, o.stdout)

private def readTreeIO (root path : String) : IO (Option String) := do
  let p : System.FilePath := root
  try pure (some (← IO.FS.readFile (p / path))) catch _ => pure none

/-- Run `git -C root args`: its stdout, or `none` when it exits non-zero. -/
def git (root : String) (args : List String) : IO (Option String) :=
  LungSpec.ProtectedPlan.gitM runGitIO root args

/-- A file of the repository: at `rev` when given, else in the working tree; `none` when absent (an empty file is `some ""`). -/
def readAt (root : String) (rev : Option String) (path : String) : IO (Option String) :=
  LungSpec.ProtectedPlan.readAtM runGitIO readTreeIO root rev path

/-- Write an outcome as the spec states it: stdout, stderr, the exit code. -/
def run (o : LungSpec.ProtectedPlan.Outcome) : IO UInt32 :=
  LungSpec.ProtectedPlan.runM IO.eprint IO.print o

def main (args : List String) : IO UInt32 :=
  LungSpec.ProtectedPlan.mainM runGitIO readTreeIO IO.eprint IO.print args

end Lung.ProtectedMain
