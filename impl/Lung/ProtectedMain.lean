import LungSpec.JailProtect
import LungSpec.ProtectedPlan
/-! # `lung-protected ROOT [REV]`: the crew jail's read-only set of one repository

Prints the paths colon-separated, the form `LUNG_JAIL_PROTECT` takes. `REV` reads the repository at that revision (`git show` / `git ls-tree`), else its working tree.
It DECIDES nothing: which list is used, which entries are optional, which glob matches which file is `LungSpec.JailProtect.protectedSet`'s (decision 0043; it replaced
`scripts/protected-jail.sh`). This reads the two files and the file list, the inputs the function takes, and prints its answer. Exit 2 on a usage error or when git cannot list the files; the paths, the lines and the codes are `ProtectedPlan.Outcome.out`'s. -/
namespace Lung.ProtectedMain

/-- Run `git -C root args`: its stdout, or `none` when it exits non-zero. -/
def git (root : String) (args : List String) : IO (Option String) := do
  let o ← IO.Process.output { cmd := "git", args := (LungSpec.ProtectedPlan.gitArgs root args).toArray }
  pure (LungSpec.ProtectedPlan.gitStdout o.exitCode o.stdout)

/-- A file of the repository: at `rev` when given, else in the working tree; `none` when absent (an empty file is `some ""`). -/
def readAt (root : String) (rev : Option String) (path : String) : IO (Option String) :=
  match rev with
  | some r => git root (LungSpec.ProtectedPlan.showArgs r path)
  | none => do
    let p : System.FilePath := root
    try pure (some (← IO.FS.readFile (p / path))) catch _ => pure none

/-- Write an outcome as the spec states it: stdout, stderr, the exit code. -/
def run (o : LungSpec.ProtectedPlan.Outcome) : IO UInt32 := do
  let out := o.out
  IO.eprint out.stderr
  IO.print out.stdout
  pure out.code

def main (args : List String) : IO UInt32 := do
  let some (root, rev) := LungSpec.ProtectedPlan.parseArgs args
    | run .usage
  let listing ← git root (LungSpec.ProtectedPlan.listArgs rev)
  let some text := listing | run (.listFailed root)
  let own ← readAt root rev LungSpec.ProtectedPlan.ownPath
  let scriptsConf ← readAt root rev LungSpec.ProtectedPlan.confPath
  let dotLandConf ← match scriptsConf with
    | some _ => pure none
    | none => readAt root rev LungSpec.ProtectedPlan.dotLandConfPath
  run (LungSpec.ProtectedPlan.printOutcome own scriptsConf dotLandConf text)

end Lung.ProtectedMain
