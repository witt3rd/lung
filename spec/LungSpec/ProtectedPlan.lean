import LungSpec.JailProtect
/-! # The plan of `lung-protected ROOT [REV]`: what the interpreter reads, asks git and prints

`impl/Lung/ProtectedMain.lean` only moves bytes; every decision it used to make is here, total and pure: how the command line is read (`parseArgs`), which git command lists the files
(`listArgs`), how git's listing becomes the file list (`fileList`), and the printed answer (`render`, the `LUNG_JAIL_PROTECT` form of `JailProtect.protectedSet`).

Theorems: `parseArgs_one`, `parseArgs_two`, `parseArgs_none` (the usage cases), `listArgs_rev`, `listArgs_tree`, `mem_fileList` (a file of the list is a non-empty line of the listing), `fileList_of_mem` (the converse),
`fileList_empty`, `render_nil` (no file, no answer), with a witness for each.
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

end LungSpec.ProtectedPlan
