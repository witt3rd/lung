import LungSpec.JailProtect
/-! # The plan of `lung-protected ROOT [REV]`: what the interpreter reads, asks git and prints

`impl/Lung/ProtectedMain.lean` only moves bytes; every decision it used to make is here, total and pure: how the command line is read (`parseArgs`), which git command lists the files
(`listArgs`), how git's listing becomes the file list (`fileList`), and the printed answer (`render`, the `LUNG_JAIL_PROTECT` form of `JailProtect.protectedSet`).

Theorems: `parseArgs_one`, `parseArgs_two`, `parseArgs_none` (the usage cases), `listArgs_rev`, `listArgs_tree`, `mem_fileList` (a file of the list is a non-empty line of the listing), `fileList_of_mem` (the converse),
`fileList_empty`, `render_nil` (no file, no answer), and the sequence `main` runs: `inputPaths_eq` (the files it reads, in order), `chooseConf_scripts`, `chooseConf_dotLand`, `usage_out`, `listFailed_out` (both exit 2 and print nothing on stdout),
`print_out` (the printed answer is `render`, exit 0, nothing on stderr), `out_code_zero` (only a printed answer exits 0), with a witness for each.
-/
namespace LungSpec.ProtectedPlan

/-- The command line: `ROOT` alone (the working tree) or `ROOT REV`; anything else is a usage error (`none`). -/
def parseArgs : List String → Option (String × Option String)
  | [r] => some (r, none)
  | [r, v] => some (r, some v)
  | _ => none

/-- The git arguments (after `-C root`) that list the repository's files: at the revision, or the working tree. -/
def listArgs : Option String → List String
  | some v => ["ls-tree", "-r", "--name-only", v]
  | none => ["ls-files", "-co", "--exclude-standard"]

/-- The file list of git's listing: its non-empty lines, in order. -/
def fileList (text : String) : List String := (text.splitOn "\n").filter (· ≠ "")

/-- **The printed answer**: the protected set, colon-separated (the form `LUNG_JAIL_PROTECT` takes). -/
def render (own : Option String) (conf : Option String) (text : String) : String :=
  ":".intercalate (LungSpec.JailProtect.protectedSet own conf (fileList text))

/-- **One argument is the working tree of that root.** Rules out a revision being invented. -/
theorem parseArgs_one (r : String) : parseArgs [r] = some (r, none) := rfl

/-- **Two arguments are the root and the revision.** Rules out the revision being dropped. -/
theorem parseArgs_two (r v : String) : parseArgs [r, v] = some (r, some v) := rfl

/-- **No argument, or three or more, is a usage error.** Rules out a default root. -/
theorem parseArgs_none (a b c : String) (rest : List String) : parseArgs [] = none ∧ parseArgs (a :: b :: c :: rest) = none := by
  simp [parseArgs]

/-- **At a revision git lists that tree.** Rules out reading the working tree when a revision is named. -/
theorem listArgs_rev (v : String) : listArgs (some v) = ["ls-tree", "-r", "--name-only", v] := rfl

/-- **Without a revision git lists the tracked and untracked files that are not ignored.** Rules out `ls-tree` on a working tree. -/
theorem listArgs_tree : listArgs none = ["ls-files", "-co", "--exclude-standard"] := rfl

/-- **A listed file is a non-empty line of git's output.** Rules out an empty path in the set's input. -/
theorem mem_fileList (text f : String) (h : f ∈ fileList text) : f ≠ "" := by
  simp only [fileList, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

/-- **Every non-empty line of the listing is a file.** The converse of `mem_fileList`: rules out a path being dropped. -/
theorem fileList_of_mem (text f : String) (h : f ∈ text.splitOn "\n") (hne : f ≠ "") : f ∈ fileList text := by
  simp only [fileList, List.mem_filter, decide_eq_true_eq]
  exact ⟨h, hne⟩

/-- Non-vacuity of `mem_fileList`: the empty listing has no file, and `fileList_of_mem` gives the other direction: the empty listing has no file. -/
theorem fileList_empty : fileList "" = [] := by
  have h : "".splitOn "\n" = [""] := by
    unfold String.splitOn; rw [String.splitOnAux]; rfl
  simp [fileList, h]

/-- **The default list with no file named prints nothing but the default list's absent files**: with no files, the empty text prints the empty string. -/
theorem render_nil : render none none "" = "" := by
  rw [render, fileList_empty]
  decide +kernel

/-- The repository file naming its own read-only list. -/
def ownPath : String := "scripts/protected-paths.txt"

/-- The repository file whose lander setting is the list's fallback. -/
def confPath : String := "scripts/land.conf"

/-- The vendored-lander settings file read when `scripts/land.conf` is absent. -/
def dotLandConfPath : String := ".land/land.conf"

/-- **The files `main` reads, and only after git has listed the tree.** -/
def inputPaths : List String := [ownPath, confPath, dotLandConfPath]

/-- **Which `land.conf` is used**: `scripts/land.conf` when present, else `.land/land.conf`. -/
def chooseConf (scriptsConf dotLandConf : Option String) : Option String :=
  match scriptsConf with
  | some c => some c
  | none => dotLandConf

/-- The usage line (to stderr). -/
def usageLine : String := "usage: lung-protected ROOT [REV]\n"

/-- The line printed when git cannot list the files of `root` (to stderr). -/
def listFailedLine (root : String) : String := s!"lung-protected: git cannot list the files of {root}\n"

/-- What the run ends in: the three ways `main` can finish, as typed data. -/
inductive Outcome where
  | usage : Outcome
  | listFailed (root : String) : Outcome
  | print (own conf : Option String) (text : String) : Outcome

/-- What the interpreter writes: standard output, standard error, the exit code. -/
structure Out where
  stdout : String
  stderr : String
  code : UInt32
  deriving DecidableEq

/-- **The one total map from an outcome to what is written and the exit code.** -/
def Outcome.out : Outcome → Out
  | .usage => ⟨"", usageLine, 2⟩
  | .listFailed root => ⟨"", listFailedLine root, 2⟩
  | .print own conf text => ⟨render own conf text, "", 0⟩

/-- **The git arguments for a repository**: `-C root` followed by the subcommand arguments. -/
def gitArgs (root : String) (args : List String) : List String := ["-C", root] ++ args

/-- **Git's output**: `some stdout` when exit code is 0, else `none`. -/
def gitStdout (exitCode : UInt32) (stdout : String) : Option String :=
  if exitCode == 0 then some stdout else none

/-- **The git arguments to read a file at a revision.** -/
def showArgs (rev path : String) : List String := ["show", rev ++ ":" ++ path]

/-- **The print outcome assembled from the own list, both `land.conf` candidates, and the file listing.** -/
def printOutcome (own scriptsConf dotLandConf : Option String) (text : String) : Outcome :=
  .print own (chooseConf scriptsConf dotLandConf) text

/-- **The files read are the own list, then `scripts/land.conf`, then `.land/land.conf` when it is absent.** Rules out another path, or another order. -/
theorem inputPaths_eq : inputPaths = ["scripts/protected-paths.txt", "scripts/land.conf", ".land/land.conf"] := rfl

/-- **When `scripts/land.conf` is present, it wins over `.land/land.conf`.** Rules out `.land/land.conf` overriding `scripts/land.conf`. -/
theorem chooseConf_scripts (c : String) (d : Option String) : chooseConf (some c) d = some c := rfl

/-- **When `scripts/land.conf` is absent, `.land/land.conf` is used.** Rules out ignoring `.land/land.conf`. -/
theorem chooseConf_dotLand (d : Option String) : chooseConf none d = d := rfl

/-- Non-vacuity of `chooseConf_scripts` and `chooseConf_dotLand`. -/
example : chooseConf (some "LAND_PROTECTED=a\n") (some "LAND_PROTECTED=b\n") = some "LAND_PROTECTED=a\n" := rfl
example : chooseConf none (some "LAND_PROTECTED=.land/*\n") = some "LAND_PROTECTED=.land/*\n" := rfl

/-- **A usage error is exit 2 and prints nothing on stdout.** Rules out a half answer on a bad command line. -/
theorem usage_out : Outcome.usage.out = ⟨"", "usage: lung-protected ROOT [REV]\n", 2⟩ := rfl

/-- **A failed listing is exit 2, names the root on stderr and prints nothing on stdout.** Rules out an answer built from a listing git did not give. -/
theorem listFailed_out (root : String) :
    (Outcome.listFailed root).out = ⟨"", "lung-protected: git cannot list the files of " ++ root ++ "\n", 2⟩ := rfl

/-- **A listing that worked prints `render` and exits 0.** Rules out any other text, or a failure code, on success. -/
theorem print_out (own conf : Option String) (text : String) :
    (Outcome.print own conf text).out = ⟨render own conf text, "", 0⟩ := rfl

/-- **Only a printed answer exits 0.** Rules out a usage or listing failure that reports success. -/
theorem out_code_zero (o : Outcome) (h : o.out.code = 0) : ∃ own conf text, o = .print own conf text := by
  cases o with
  | usage => simp [Outcome.out] at h
  | listFailed root => simp [Outcome.out] at h
  | print own conf text => exact ⟨own, conf, text, rfl⟩

/-- Non-vacuity of `out_code_zero`: the empty listing prints the empty answer and exits 0. -/
example : (Outcome.print none none "").out.code = 0 := rfl

/-- Non-vacuity of `listFailed_out` and `print_out`: concrete values. -/
example : (Outcome.listFailed "/r").out.stderr = "lung-protected: git cannot list the files of /r\n" := by decide

example : (Outcome.print none none "").out = ⟨"", "", 0⟩ := by
  rw [print_out, render_nil]

/-- **Every `git` call targets `-C root` before `args`.** Rules out omitting `-C` or the root path. -/
theorem gitArgs_eq (root : String) (args : List String) : gitArgs root args = ["-C", root] ++ args := rfl

/-- **Git exit 0 returns `some stdout`.** Rules out dropping stdout on success. -/
theorem gitStdout_ok (stdout : String) : gitStdout 0 stdout = some stdout := rfl

/-- **Non-zero git exit returns `none`.** Rules out returning partial output on git failure. -/
theorem gitStdout_err (code : UInt32) (stdout : String) (h : code ≠ 0) : gitStdout code stdout = none := by
  simp [gitStdout, h]

/-- Non-vacuity of `gitStdout_err`. -/
example : gitStdout 1 "err" = none := rfl

/-- **At a revision, `showArgs` asks git for `rev:path`.** Rules out reading the working tree path at a revision. -/
theorem showArgs_eq (rev path : String) : showArgs rev path = ["show", rev ++ ":" ++ path] := rfl

/-- **`printOutcome` selects `scripts/land.conf` when present, ignoring `.land/land.conf`.** -/
theorem printOutcome_scripts (own : Option String) (c : String) (d : Option String) (text : String) :
    printOutcome own (some c) d text = .print own (some c) text := rfl

/-- **`printOutcome` falls back to `.land/land.conf` when `scripts/land.conf` is absent.** -/
theorem printOutcome_dotLand (own : Option String) (d : Option String) (text : String) :
    printOutcome own none d text = .print own d text := rfl

/-- **`printOutcome` always exits 0 with `render` on stdout.** -/
theorem printOutcome_out (own s d : Option String) (text : String) :
    (printOutcome own s d text).out = ⟨render own (chooseConf s d) text, "", 0⟩ := rfl

/-- Non-vacuity of `printOutcome_scripts`, `printOutcome_dotLand`, and `printOutcome_out`. -/
example : (printOutcome none (some "LAND_PROTECTED=a\n") (some "LAND_PROTECTED=b\n") "").out = ⟨"", "", 0⟩ := by
  simp [printOutcome_out, chooseConf_scripts, render, fileList_empty]; decide +kernel

end LungSpec.ProtectedPlan
