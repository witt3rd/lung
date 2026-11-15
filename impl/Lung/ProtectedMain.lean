import LungSpec.JailProtect
/-! # `lung-protected ROOT [REV]`: the crew jail's read-only set of one repository

Prints the paths colon-separated, the form `LUNG_JAIL_PROTECT` takes. `REV` reads the repository at that revision (`git show` / `git ls-tree`), else its working tree.
It DECIDES nothing: which list is used, which entries are optional, which glob matches which file is `LungSpec.JailProtect.protectedSet`'s (decision 0043; it replaced
`scripts/protected-jail.sh`). This reads the two files and the file list, the inputs the function takes, and prints its answer. Exit 2 on a usage error or when git cannot list the files. -/
namespace Lung.ProtectedMain

/-- Run `git -C root args`: its stdout, or `none` when it exits non-zero. -/
def git (root : String) (args : List String) : IO (Option String) := do
  let o ← IO.Process.output { cmd := "git", args := (["-C", root] ++ args).toArray }
  pure (if o.exitCode == 0 then some o.stdout else none)

/-- A file of the repository: at `rev` when given, else in the working tree; `none` when absent (an empty file is `some ""`). -/
def readAt (root : String) (rev : Option String) (path : String) : IO (Option String) :=
  match rev with
  | some r => git root ["show", r ++ ":" ++ path]
  | none => do
    let p : System.FilePath := root
    try pure (some (← IO.FS.readFile (p / path))) catch _ => pure none

def main (args : List String) : IO UInt32 := do
  let some (root, rev) := (match args with | [r] => some (r, none) | [r, v] => some (r, some v) | _ => none)
    | IO.eprintln "usage: lung-protected ROOT [REV]"; pure 2
  let listing ← match rev with
    | some v => git root ["ls-tree", "-r", "--name-only", v]
    | none => git root ["ls-files", "-co", "--exclude-standard"]
  let some text := listing | IO.eprintln s!"lung-protected: git cannot list the files of {root}"; pure 2
  let files := (text.splitOn "\n").filter (· ≠ "")
  let own ← readAt root rev "scripts/protected-paths.txt"
  let conf ← readAt root rev "scripts/land.conf"
  IO.print (":".intercalate (LungSpec.JailProtect.protectedSet own conf files))
  pure 0

end Lung.ProtectedMain
