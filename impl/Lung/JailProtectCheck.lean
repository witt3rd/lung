import LungSpec.JailProtect
import LungSpec.ProtectedPlan
/-! # `lung-protected` against `LungSpec.JailProtect`

`LungSpec.JailProtect.protectedSet` is the crew jail's read-only set as a pure function. `lung-protected ROOT [REV]` is the product binary that reads the two files and the file list and
prints it (it replaced `scripts/protected-jail.sh`, decision 0043). This suite builds real git repositories of three shapes and compares the binary's output (colon-separated, as it prints it)
against the spec over the repository's own file list, and, for the three fixed shapes, against the answers the deleted script gave (frozen below: the oracle that proved the equivalence)
(`git ls-files -co --exclude-standard`). Then it runs both on THIS repository, whose `scripts/protected-paths.txt` is the own-list branch.

The three shapes: an own `scripts/protected-paths.txt` (a plain file, a directory, a `?`-optional entry nothing has, a `?`-optional glob, a comment and a blank line); a
`scripts/land.conf` whose only list line is `LAND_PROTECTED=` (with a `.pub` file, matched by a key glob); and neither file (the default lander plus the key globs, which this repository
lacks). The binary is found relative to the repository this suite runs in (`.lake/build/bin/lung-protected`).

The suite can fail, and is shown to: two mutants of the spec — one that keeps the `?` prefix (so an optional entry becomes no file's name) and one whose `*` does not match `/` — must each
disagree with the binary on at least one shape, or the suite says so and fails. Test code: not part of `lung-agent`. -/
namespace Lung.JailProtectCheck
open LungSpec.JailProtect
open LungSpec.ShellGlob (globMatch)

/-- What the script printed, as a list (it prints nothing for the empty set). -/
def scriptList (s : String) : List String := if s = "" then [] else s.splitOn ":"

/-- The directory a file path is in. -/
def dirOf (p : String) : System.FilePath :=
  ((p.splitOn "/").dropLast.foldl (fun (acc : System.FilePath) (c : String) => acc / c) ".")

/-- Run a command in a directory; its stdout, or an error with the stderr. -/
def runIn (dir : String) (cmd : String) (args : List String) : IO String := do
  let out ← IO.Process.output { cmd, args := args.toArray, cwd := some dir }
  if out.exitCode != 0 then
    throw (IO.userError s!"`{cmd} {args}` in {dir} failed ({out.exitCode}): {out.stderr}")
  pure out.stdout

/-- A file under a repository, its directory made by the shell (`mkdir -p` and a write), so the shape's files are written by the same tools the script reads them with. -/
def put (root : String) (path : String) (content : String) : IO Unit := do
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "mkdir -p \"$(dirname \"$1\")\" && printf '%s' \"$2\" > \"$1\"", "_", root ++ "/" ++ path, content] }
  if out.exitCode != 0 then
    throw (IO.userError s!"writing {path} under {root} failed: {out.stderr}")

/-- A fresh git repository at `root`, with these files committed. -/
def gitRepo (root : String) (files : List (String × String)) : IO Unit := do
  IO.FS.createDirAll root
  let _ ← runIn root "git" ["init", "-q", "-b", "main"]
  for (p, c) in files do put root p c
  let _ ← runIn root "git" ["add", "-A"]
  let _ ← runIn root "git" ["-c", "user.email=t@t", "-c", "user.name=t", "commit", "-q", "-m", "base"]
  pure ()

/-- The repository's file list, as the script reads it. -/
def repoFiles (root : String) : IO (List String) := do
  let out ← runIn root "git" ["ls-files", "-co", "--exclude-standard"]
  pure ((out.splitOn "\n").filter (fun l => l ≠ ""))

/-- A file's text, or `none` when it is absent or empty (the script's `cat FILE 2>/dev/null`). -/
def fileOpt (root : String) (rel : String) : IO (Option String) := do
  let p ← IO.Process.output { cmd := "sh", args := #["-c", "if [ -e \"$1\" ] && [ -r \"$1\" ]; then cat \"$1\"; exit 0; else exit 1; fi", "_", root ++ "/" ++ rel] }
  pure (if p.exitCode == 0 then some p.stdout else none)

/-- A MUTANT that keeps the `?` prefix: an optional entry is then no file's name, so a plain optional entry is lost and a `?` glob is not a glob. -/
def mutantQuestion (protectedPaths landConf : Option String) (files : List String) : List String :=
  ((rawEntries protectedPaths landConf).map (fun e => String.ofList (stripSpace (commentless e)))).flatMap
    fun e => entryFiles (ownList protectedPaths) e files

/-- A MUTANT whose `*` does not match `/`: a glob yields only the files whose whole path holds no `/` (so a glob over a directory yields nothing). -/
def mutantNoSlash (protectedPaths landConf : Option String) (files : List String) : List String :=
  ((rawEntries protectedPaths landConf).map normalize).flatMap fun e =>
    if e.isEmpty then []
    else if isGlob e then files.filter (fun f => globMatch e.toList f.toList && !(f.contains '/'))
    else if ownList protectedPaths || !(plainHits e files).isEmpty then [plainPath e]
    else []

/-- One repository: its name, the script's answer, the spec's, and what each mutant says. -/
structure Shape where
  name   : String
  script : List String
  spec   : List String
  muts   : List (String × List String)
  deriving Inhabited

/-- Form one repository's record from what is on disk. -/
def shapeOf (sh : String) (root : String) (name : String) : IO Shape := do
  let out ← runIn root sh [root]
  let own ← fileOpt root LungSpec.ProtectedPlan.ownPath
  let scriptsConf ← fileOpt root LungSpec.ProtectedPlan.confPath
  let dotLandConf ← fileOpt root LungSpec.ProtectedPlan.dotLandConfPath
  let conf := LungSpec.ProtectedPlan.chooseConf scriptsConf dotLandConf
  let fl ← repoFiles root
  let muts : List (String × List String) :=
    [("keeps the ? prefix", mutantQuestion own conf fl), ("* does not match /", mutantNoSlash own conf fl)]
  pure { name := name, script := scriptList out, spec := protectedSet own conf fl, muts := muts }

/-- What `scripts/protected-jail.sh` printed for each of the three fixed shapes, captured before it was deleted. -/
def golden : List (String × List String) := [
  ("own", ["scripts/land-direct", "scripts/keys", "scripts/absent.pub", "keys/a.pub", "docs/notes.md", "impl/X.lean", "keys/a.pub", "scripts/keys/signing.key", "scripts/land-direct", "scripts/protected-paths.txt", "docs/notes.md"]),
  ("lander", ["scripts/land-direct"]),
  ("bare", ["keys/b.signers", "keys/a.pub"])]

/-- The three repository shapes the item names. -/
def shapeFiles : List (String × List (String × String)) := [
  -- 1. an own protected-paths.txt: a plain file, a directory, a `?`-optional entry no file has, a `?`-optional glob, a comment and a blank line
  ("own", [
    ("scripts/protected-paths.txt",
      "# the lander's own files\nscripts/land-direct\nscripts/keys/\n?scripts/absent.pub\n?*.pub\n*\n\ndocs/notes.md\n"),
    ("scripts/land-direct", "#!/usr/bin/env bash\n"), ("scripts/keys/signing.key", "k\n"),
    ("docs/notes.md", "n\n"), ("keys/a.pub", "p\n"), ("impl/X.lean", "x\n")]),
  -- 2. a land.conf whose only list line is LAND_PROTECTED=, and a .pub file (the value's second word is a `?`-optional entry)
  ("lander", [
    ("scripts/land.conf", "# settings\nLAND_BASE=main\nLAND_PROTECTED=.land/* ?scripts/absent.pub\n"),
    (".land/land-direct", "#!/usr/bin/env bash\n"), ("scripts/protected-paths.txt", "scripts/land-direct\n"),
    ("keys/a.pub", "p\n"), ("impl/X.lean", "x\n")]),
  -- 3. neither file: the default lander and the key globs (a .pub file and a .signers file are the ones the default protects)
  ("bare", [("scripts/task", "#!/usr/bin/env bash\n"), ("keys/a.pub", "p\n"), ("keys/b.signers", "s\n"), ("docs/notes.md", "n\n")]),
  -- 4. .land/land.conf when scripts/protected-paths.txt and scripts/land.conf are absent
  ("dotland", [
    (".land/land.conf", "# settings\nLAND_BASE=main\nLAND_PROTECTED=.land/* ?scripts/absent.pub\n"),
    (".land/land-direct", "#!/usr/bin/env bash\n"), ("keys/a.pub", "p\n"), ("impl/X.lean", "x\n")]),
  -- 5. scripts/land.conf wins over .land/land.conf when both are present and scripts/protected-paths.txt is absent
  ("scripts-wins", [
    ("scripts/land.conf", "LAND_PROTECTED=scripts/land-direct\n"),
    (".land/land.conf", "LAND_PROTECTED=.land/*\n"),
    ("scripts/land-direct", "#!/usr/bin/env bash\n"), (".land/land-direct", "#!/usr/bin/env bash\n")])]

/-- The suite: the script against the spec on the three shapes and on this repository, then the mutants. It fails when a shape disagrees, when this repository's own list does not come
out as the own-list branch (its lander files must be there), or when a mutant is not caught by any shape. -/
def selfTest : IO UInt32 := do
  let dir : System.FilePath := (← IO.getEnv "TMPDIR").getD "/tmp"
  let n ← IO.monoNanosNow
  let work : System.FilePath := dir / s!"lung-jailprotect-{n}"
  IO.FS.createDirAll work
  try
    let here ← IO.currentDir
    let sh := here.toString ++ "/.lake/build/bin/lung-protected"
    let shExists ← do
      let r ← IO.Process.output { cmd := "stat", args := #["-c", "%s", sh] }
      pure (r.exitCode == 0)
    if !shExists then
      IO.eprintln s!"[jail protect] FAILED: the binary is not built next to this suite ({sh})"
      return 1
    let mut bad : Nat := 0
    let mut shapes : List Shape := []
    for (name, files) in shapeFiles do
      let root := work.toString ++ "/" ++ name
      gitRepo root files
      shapes := shapes ++ [← shapeOf sh root name]
    shapes := shapes ++ [← shapeOf sh here.toString "this repository"]
    let mut caughtQ : Nat := 0
    let mut caughtS : Nat := 0
    for s in shapes do
      if s.script != s.spec then
        IO.eprintln s!"[jail protect] {s.name}: the binary says {repr s.script}, the spec says {repr s.spec}"
        bad := bad + 1
      if let some g := golden.lookup s.name then
        if g != s.script then
          IO.eprintln s!"[jail protect] {s.name}: the deleted script said {repr g}, the binary says {repr s.script}"
          bad := bad + 1
      for (mname, m) in s.muts do
        if m != s.script then
          if mname = "keeps the ? prefix" then caughtQ := caughtQ + 1 else caughtS := caughtS + 1
    let last := shapes.getLast!
    if !last.script.contains "scripts/land-direct" then
      IO.eprintln s!"[jail protect] this repository's own list did not come out: {repr last.script}"
      bad := bad + 1
    if caughtQ == 0 || caughtS == 0 then
      IO.eprintln s!"[jail protect] a mutant is caught nowhere (the ? mutant on {caughtQ}, the / mutant on {caughtS} shapes)"
      bad := bad + 1
    if bad == 0 then
      IO.println s!"jail protect: {shapes.length} repositories ({shapes.length - 1} shapes and this one), the binary, the spec and the deleted script's answers agree, and both mutants are caught ({caughtQ} and {caughtS} shapes)"
      return 0
    else
      IO.eprintln s!"[jail protect] FAILED: {bad} disagreement(s)"
      return 1
  finally
    IO.FS.removeDirAll work

end Lung.JailProtectCheck
