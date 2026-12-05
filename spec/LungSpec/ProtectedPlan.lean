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

/-- **Monadic git runner**: builds `{ cmd := "git", args := args.toArray }`, invokes `runProcess`, and returns `(exitCode, stdout)`. -/
def runGitM {m : Type → Type} [Monad m]
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (args : List String) : m (UInt32 × String) := do
  let o ← runProcess { cmd := "git", args := args.toArray }
  pure (o.exitCode, o.stdout)

/-- **Monadic working-tree reader**: reads `(root : System.FilePath) / path` via `readFile`, returning `none` if an exception is thrown. -/
def readTreeM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (root path : String) : m (Option String) := do
  let p : System.FilePath := root
  try pure (some (← readFile (p / path))) catch _ => pure none

/-- **Monadic git port**: runs `git -C root args` via `runGit` and maps the exit status and stdout with `gitStdout`. -/
def gitM {m : Type → Type} [Monad m]
    (runGit : List String → m (UInt32 × String))
    (root : String) (args : List String) : m (Option String) := do
  let (code, stdout) ← runGit (gitArgs root args)
  pure (gitStdout code stdout)

/-- **Monadic file reader**: reads `path` at `rev` via `gitM` when given, else from the working tree via `readTree`. -/
def readAtM {m : Type → Type} [Monad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (root : String) (rev : Option String) (path : String) : m (Option String) :=
  match rev with
  | some r => gitM runGit root (showArgs r path)
  | none => readTree root path

/-- **Monadic outcome writer**: emits `o.out` via `eprint` and `print` and returns its exit code. -/
def runM {m : Type → Type} [Monad m]
    (eprint print : String → m Unit)
    (o : Outcome) : m UInt32 := do
  let out := o.out
  eprint out.stderr
  print out.stdout
  pure out.code

/-- **Monadic `lung-protected` orchestration**: parses `args`, lists files, reads the own list and `land.conf` fallback, and writes the outcome. -/
def mainM {m : Type → Type} [Monad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (eprint print : String → m Unit)
    (args : List String) : m UInt32 := do
  let some (root, rev) := parseArgs args
    | runM eprint print .usage
  let listing ← gitM runGit root (listArgs rev)
  let some text := listing | runM eprint print (.listFailed root)
  let own ← readAtM runGit readTree root rev ownPath
  let scriptsConf ← readAtM runGit readTree root rev confPath
  let dotLandConf ← match scriptsConf with
    | some _ => pure none
    | none => readAtM runGit readTree root rev dotLandConfPath
  runM eprint print (printOutcome own scriptsConf dotLandConf text)

/-- **`gitM` forwards `gitArgs root args` and returns `some stdout` on exit 0.** -/
theorem gitM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : List String → m (UInt32 × String))
    (root : String) (args : List String) (stdout : String)
    (h : runGit (gitArgs root args) = pure (0, stdout)) :
    gitM runGit root args = pure (some stdout) := by
  simp [gitM, h, gitStdout]

/-- **`gitM` returns `none` on non-zero git exit.** -/
theorem gitM_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : List String → m (UInt32 × String))
    (root : String) (args : List String) (code : UInt32) (stdout : String)
    (hcode : code ≠ 0) (h : runGit (gitArgs root args) = pure (code, stdout)) :
    gitM runGit root args = pure none := by
  simp [gitM, h, gitStdout, hcode]

/-- **`readAtM` at a revision calls `gitM` with `showArgs r path` and never calls `readTree`.** -/
theorem readAtM_rev {m : Type → Type} [Monad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (root r path : String) :
    readAtM runGit readTree root (some r) path = gitM runGit root (showArgs r path) := rfl

/-- **`readAtM` without a revision reads the working tree via `readTree`.** -/
theorem readAtM_tree {m : Type → Type} [Monad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (root path : String) :
    readAtM runGit readTree root none path = readTree root path := rfl

/-- **`runM` writes `o.out.stderr`, `o.out.stdout`, and returns `o.out.code`.** -/
theorem runM_eq {m : Type → Type} [Monad m]
    (eprint print : String → m Unit) (o : Outcome) :
    runM eprint print o = (do
      eprint o.out.stderr
      print o.out.stdout
      pure o.out.code) := rfl

/-- **`mainM` on bad arguments writes usage and returns 2 without calling `runGit`.** -/
theorem mainM_usage {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (eprint print : String → m Unit)
    (args : List String) (h : parseArgs args = none) :
    mainM runGit readTree eprint print args = (do
      eprint usageLine
      print ""
      pure 2) := by
  simp [mainM, h, runM, Outcome.out]

/-- **`mainM` when git listing fails writes `listFailedLine root` and returns 2.** -/
theorem mainM_listFailed {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (eprint print : String → m Unit)
    (args : List String) (root : String) (rev : Option String)
    (code : UInt32) (stdout : String)
    (hargs : parseArgs args = some (root, rev))
    (hcode : code ≠ 0)
    (hgit : runGit (gitArgs root (listArgs rev)) = pure (code, stdout)) :
    mainM runGit readTree eprint print args = (do
      eprint (listFailedLine root)
      print ""
      pure 2) := by
  simp [mainM, hargs, gitM, hgit, gitStdout, hcode, runM, Outcome.out]

/-- **`mainM` skips reading `.land/land.conf` when `scripts/land.conf` is present.** -/
theorem mainM_scriptsConf_skips_dotLand {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (eprint print : String → m Unit)
    (root : String) (rev : Option String) (text c : String) (own : Option String)
    (hlist : runGit (gitArgs root (listArgs rev)) = pure (0, text))
    (hown : readAtM runGit readTree root rev ownPath = pure own)
    (hconf : readAtM runGit readTree root rev confPath = pure (some c)) :
    mainM runGit readTree eprint print (match rev with | some v => [root, v] | none => [root]) =
      runM eprint print (.print own (some c) text) := by
  cases rev <;> simp [mainM, parseArgs, gitM, hlist, gitStdout, hown, hconf, printOutcome, chooseConf]

/-- **`mainM` reads `.land/land.conf` when `scripts/land.conf` is absent.** -/
theorem mainM_dotLand_fallback {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : List String → m (UInt32 × String))
    (readTree : String → String → m (Option String))
    (eprint print : String → m Unit)
    (root : String) (rev : Option String) (text : String) (own d : Option String)
    (hlist : runGit (gitArgs root (listArgs rev)) = pure (0, text))
    (hown : readAtM runGit readTree root rev ownPath = pure own)
    (hconf : readAtM runGit readTree root rev confPath = pure none)
    (hdot : readAtM runGit readTree root rev dotLandConfPath = pure d) :
    mainM runGit readTree eprint print (match rev with | some v => [root, v] | none => [root]) =
      runM eprint print (.print own d text) := by
  cases rev <;> simp [mainM, parseArgs, gitM, hlist, gitStdout, hown, hconf, hdot, printOutcome, chooseConf]

/-- **`runGitM` invokes `runProcess` with `cmd := "git"` and `args.toArray`, returning `(o.exitCode, o.stdout)`.** -/
theorem runGitM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (args : List String) (o : IO.Process.Output)
    (h : runProcess { cmd := "git", args := args.toArray } = pure o) :
    runGitM runProcess args = pure (o.exitCode, o.stdout) := by
  simp [runGitM, h]

/-- **`readTreeM` returns `some s` when `readFile` succeeds on `(root : System.FilePath) / path` under `Except`.** -/
theorem readTreeM_ok {ε : Type} (readFile : System.FilePath → Except ε String)
    (root path s : String) (h : readFile ((root : System.FilePath) / path) = .ok s) :
    readTreeM readFile root path = .ok (some s) := by
  simp [readTreeM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- **`readTreeM` returns `none` when `readFile` throws under `Except`.** -/
theorem readTreeM_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (root path : String) (e : ε) (h : readFile ((root : System.FilePath) / path) = .error e) :
    readTreeM readFile root path = .ok none := by
  simp [readTreeM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- Non-vacuity witnesses for `runGitM`, `readTreeM`, `gitM`, `readAtM`, `runM`, and `mainM`. -/
example : Id.run (runGitM (m := Id) (fun _ => { exitCode := 0, stdout := "a\n", stderr := "" }) ["status"]) = (0, "a\n") := rfl
example : readTreeM (fun _ => (Except.ok "abc" : Except String String)) "/r" "f" = .ok (some "abc") :=
  readTreeM_ok _ "/r" "f" "abc" rfl
example : readTreeM (fun _ => (Except.error "enoent" : Except String String)) "/r" "f" = .ok none :=
  readTreeM_err _ "/r" "f" "enoent" rfl

/-- Non-vacuity witnesses for `gitM`, `readAtM`, `runM`, and `mainM`. -/
theorem mainM_witness :
    Id.run (mainM (m := Id) (fun _ => (0, "")) (fun _ _ => none) (fun _ => ()) (fun _ => ()) []) = 2 ∧
    Id.run (mainM (m := Id) (fun _ => (1, "")) (fun _ _ => none) (fun _ => ()) (fun _ => ()) ["/r"]) = 2 ∧
    Id.run (mainM (m := Id) (fun _ => (0, "a.pub\n")) (fun _ p => if p == confPath then some "LAND_PROTECTED=*.pub\n" else none)
      (fun _ => ()) (fun _ => ()) ["/r"]) = 0 := by
  decide

end LungSpec.ProtectedPlan
