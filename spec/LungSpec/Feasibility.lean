import LungSpec.Delegation
/-! # Is this delegation feasible? And the first write that proves it is not (the refusal at delegation; unproductive-calls report, root cause 2, fix (c))

A crew that is handed a task it cannot do does not fail fast: it reads, searches and reports, and every call costs money (task #91: four files to edit, all of them
in the jail's read-only `scripts/` and in the protected set, and a finish gate that was red on the base: 82 model calls and no edit). Whether a task can be done at all is
decidable from facts the harness has, as early as the information exists:

* **At delegation, when files are named.** The delegate verb may carry the files the task will change (`files`). **Naming none is the normal case** (the agent discovers where to edit): it is
  *discover* mode, admitted and not checked here, and the same check runs at its first write (below). A task never has to guess files.
* **Each named path is judged alone** (`judge`): not a path inside the repository (`badPath`), under an entry of the crew jail's read-only set (`readOnly`, `scripts/task`'s `LUNG_JAIL_PROTECT`,
  by default `scripts/` and the other governance directories), or matched by the protected set (`protectedSet`, `scripts/protected-paths.txt`, matched as `scripts/protected-set.sh` matches it).
  **A directory is checked when a file under it is touched**: naming a directory that merely holds a protected file is fine; naming one that lies under a read-only entry is not.
* **A mixed set refuses only the bad paths, and says which** (`check_admit_sound`, `check_mixed_admits`): the good ones go ahead, the task is assigned and the reply names the excluded paths. A task is refused whole
  only when *every* path it names is blocked (`check_refuses_all_blocked`): there is nothing left a crew could do. A `read_only` task changes nothing and is admitted as it was.
* **A finish gate known red on the base refuses an editing task** (`baseRed`): the crew may not finish before the gate passes, so it can never finish. The verdict is a fact the handler reads (a probe, once
  per base); `unknown` (no probe, or it did not answer) is not a refusal: this check never invents a failure.
* **At the first write, for what delegation could not know** (`writeBlock`): the jail refuses a write under a read-only path with `Read-only file system`, and the refusal names the path. The harness reads it
  from a STRUCTURED failure only: the guest's uncaught exception (`errorCandidates`: the write tools raise it) or a shell command that exited non-zero (`shellCandidates`: the `[exit N]` header of the `sh` helper),
  never from text that merely quotes the words (a doc or a log that was read and printed); it judges the path by the same `jailHit` and ends the run with a typed, plain-words `blocked(readOnlyPath ...)` instead
  of letting the crew flail: no more model calls. It is the harness-authored `blocked(kind, paths)` of the typed-outcome design (`outcome-grading` report, section 3), the same shape whoever decides.

Every refusal is typed (`Why`, `Blocked`), decided here with no model call and no I/O; its consequence for the steward (a refused delegation starts no member, so no model call) is
`Steward.delegate_infeasible_starts_nothing`.

What is **not** proved: that the files the model named are the files the crew will change (the stop at the first write is the second wall, the jail's mount the third); that a symlink inside a
writable directory does not lead into a read-only one (the jail mounts the real path read-only, so the write fails there and the stop reads it); that the probe tells the truth (`Base.ofProbe` reads its
exit code and first line); that Python's and the shell's wording of a refused write is the two shapes `candidatesOfLine` reads; that a model cannot forge the `sh` helper's `[exit N]` header (it could only stop itself). A `[` in a protected entry is read literally (no entry has one). Locked specification. -/
namespace LungSpec.Feasibility
open LungSpec

/-! ### Paths (on character lists: structural, so the kernel can compute them in the theorems below) -/

/-- Split at every `/`. -/
def splitSlash (cs : List Char) : List (List Char) :=
  cs.foldr (fun c acc => if c == '/' then [] :: acc else match acc with | [] => [[c]] | h :: t => (c :: h) :: t) [[]]

/-- Blanks dropped from both ends. -/
def trimL (cs : List Char) : List Char := ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- One path component folded into the stack of a normalised path (reversed): empty and `.` vanish, `..` pops, and a `..` with nothing to pop leaves the repository. -/
def step : Option (List (List Char)) → List Char → Option (List (List Char))
  | none, _ => none
  | some acc, c =>
    if c.isEmpty || c == ['.'] then some acc
    else if c == ['.', '.'] then (match acc with | [] => none | _ :: t => some t)
    else some (c :: acc)

/-- The one spelling of a path named relative to the repository root, or `none` when it is not a path inside the repository: absolute, leaving it with `..`, or naming nothing
(`""`, `.`). Surrounding blanks are dropped. -/
def normalizeL (p : List Char) : Option (List Char) :=
  let q := trimL p
  if q.head? == some '/' then none
  else match (splitSlash q).foldl step (some []) with
    | none => none
    | some [] => none
    | some acc => some (List.intercalate ['/'] acc.reverse)

def normalize (p : String) : Option String := (normalizeL p.toList).map String.ofList

/-- `n` is `d` or lies under it. -/
def underDir (d n : String) : Bool := n.toList == d.toList || (d.toList ++ ['/']).isPrefixOf n.toList

/-! ### The crew jail's read-only set -/

/-- The paths `scripts/task` mounts read-only in the crew jail by default (its `LUNG_JAIL_PROTECT`): the governance surface. `scripts/test_feasibility.sh` pins it to the script. -/
def defaultJailReadOnly : List String := ["spec", "substrate", "CODEOWNERS", "AGENTS.md", "scripts", ".config", ".github"]

/-- Is the (normalised) path read-only in the jail: `d` or under an entry `d` of the set? Entries are normalised too; one that is not a path inside the repository (an absolute one) is dropped.
A directory that merely *holds* an entry is not hit: it is checked when a file under it is touched. -/
def jailHit (ro : List String) (n : String) : Bool :=
  ro.any fun e => match normalize e with
    | some d => underDir d n
    | none => false

/-! ### The protected set (`scripts/protected-paths.txt`, read as `scripts/protected-set.sh` reads it) -/

/-- The entries of the protected list's text: `#` starts a comment, blanks are removed, a leading `?` is dropped, and an empty line is no entry. -/
def entriesOf (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    let cs := ((line.splitOn "#").headD "").toList.filter fun c => !c.isWhitespace
    let cs := match cs with | '?' :: t => t | _ => cs
    if cs.isEmpty then none else some (String.ofList cs)

/-- Shell-glob matching as `case` does it: `*` is any string (it crosses `/`), `?` any one character, anything else itself. -/
def globMatch : List Char → List Char → Bool
  | [], s => s.isEmpty
  | '*' :: ps, s => globMatch ps s || (match s with | [] => false | _ :: t => globMatch ('*' :: ps) t)
  | '?' :: ps, s => (match s with | [] => false | _ :: t => globMatch ps t)
  | p :: ps, s => (match s with | [] => false | c :: t => p == c && globMatch ps t)
termination_by p s => p.length + s.length

def hasGlob (e : String) : Bool := e.toList.any fun c => c == '*' || c == '?'

/-- Does a (normalised) path fall in a protected entry: exactly, under a directory entry (trailing `/`), or by a glob pattern? (A directory that merely holds an entry is not hit.) -/
def entryHit (e n : String) : Bool :=
  n == e || (e.endsWith "/" && n.startsWith e) || (hasGlob e && globMatch e.toList n.toList)

def protHit (es : List String) (n : String) : Bool := es.any fun e => entryHit e n

/-- The dodges of a path name the same file. -/
theorem normalize_dodges :
    normalizeL "scripts/tier1.sh".toList = some "scripts/tier1.sh".toList ∧ normalizeL "./scripts/tier1.sh".toList = some "scripts/tier1.sh".toList ∧
    normalizeL "scripts//tier1.sh".toList = some "scripts/tier1.sh".toList ∧ normalizeL "impl/../scripts/tier1.sh".toList = some "scripts/tier1.sh".toList ∧
    normalizeL "  scripts/tier1.sh ".toList = some "scripts/tier1.sh".toList ∧ normalizeL "scripts/./sub/../tier1.sh".toList = some "scripts/tier1.sh".toList := by
  decide +kernel

/-- Not a path inside the repository: absolute, leaving it, or naming nothing. -/
theorem normalize_refuses :
    normalizeL "/etc/passwd".toList = none ∧ normalizeL "../x".toList = none ∧ normalizeL "a/../../x".toList = none ∧ normalizeL "".toList = none ∧
    normalizeL ".".toList = none ∧ normalizeL "a/..".toList = none := by
  decide +kernel

end LungSpec.Feasibility
