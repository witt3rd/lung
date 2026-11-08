/-! # The path guard: which paths a run may write, judged against the PROJECT's read-only and protected sets (its input)

Generic: the agent core's guard for any run that writes files. It names no repository's files; the sets are the project's. Moved from
`LungSpec.Feasibility` (names and namespace unchanged for now); the delegation check that uses it stays in the fleet. -/
namespace LungSpec.Feasibility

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

/-! ### The read-only set (the project's input) -/


/-- Is the (normalised) path read-only in the jail: `d` or under an entry `d` of the set? Entries are normalised too; one that is not a path inside the repository (an absolute one) is dropped.
A directory that merely *holds* an entry is not hit: it is checked when a file under it is touched. -/
def jailHit (ro : List String) (n : String) : Bool :=
  ro.any fun e => match normalize e with
    | some d => underDir d n
    | none => false

/-! ### The protected set (the project's protected list, as text) -/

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
    normalizeL "a/b.sh".toList = some "a/b.sh".toList ∧ normalizeL "./a/b.sh".toList = some "a/b.sh".toList ∧
    normalizeL "a//b.sh".toList = some "a/b.sh".toList ∧ normalizeL "c/../a/b.sh".toList = some "a/b.sh".toList ∧
    normalizeL "  a/b.sh ".toList = some "a/b.sh".toList ∧ normalizeL "a/./sub/../b.sh".toList = some "a/b.sh".toList := by
  decide +kernel

/-- Not a path inside the repository: absolute, leaving it, or naming nothing. -/
theorem normalize_refuses :
    normalizeL "/etc/passwd".toList = none ∧ normalizeL "../x".toList = none ∧ normalizeL "a/../../x".toList = none ∧ normalizeL "".toList = none ∧
    normalizeL ".".toList = none ∧ normalizeL "a/..".toList = none := by
  decide +kernel

/-- Why a path cannot be written by a crew: it is not a path inside the repository, the jail mounts it read-only, or it is in the protected set. -/
inductive PathKind
  | readOnly | protectedSet | badPath
  deriving DecidableEq

/-- The word of a kind in `blocked(kind: paths)` (the typed outcome's `blocked.kind`). -/
def PathKind.tag : PathKind → String
  | .readOnly => "readOnlyPath" | .protectedSet => "protectedPath" | .badPath => "badPath"

/-- A path a crew cannot write, and why (the path as normalised, or as sent when it is not a path). -/
structure Blocked where
  kind : PathKind
  path : String
  deriving DecidableEq

/-- The paths of one kind, in order. -/
def group (bs : List Blocked) (k : PathKind) : List String := (bs.filter fun b => b.kind == k).map (·.path)

/-- `readOnlyPath: a, b; protectedPath: c`: the blocked paths by kind, the kinds in a fixed order (what `blocked(...)` says). -/
def tagOf (bs : List Blocked) : String :=
  "; ".intercalate ([PathKind.readOnly, .protectedSet, .badPath].filterMap fun k =>
    let ps := group bs k
    if ps.isEmpty then none else some (k.tag ++ ": " ++ ", ".intercalate ps))


/-! ### The first write: what the jail's refusal says -/

/-- The quoted strings of a text (`'a' -> 'b'`: the odd pieces of a split at `'`). -/
def oddElems : List String → List String
  | _ :: q :: rest => q :: oddElems rest
  | _ => []

/-- The paths one line of a failed shell command's output names as refused for being on a read-only file system. The shell tools' wording (`cp: cannot create regular file 'path': Read-only file system`,
`bash: path: Read-only file system`: the text before the words, quoted strings if any, else the last word of its last `: ` piece) and Python's `OSError` (`[Errno 30] Read-only file system: 'path'`, the quoted strings after it)
when a script run by the command raised it. -/
def candidatesOfLine (line : String) : List String :=
  match line.splitOn "[Errno 30] Read-only file system: " with
  | _ :: rest :: _ => oddElems (rest.splitOn "'")
  | _ =>
    match line.splitOn ": Read-only file system" with
    | before :: _ :: _ =>
      let ps := before.splitOn "'"
      let qs := if ps.length % 2 == 1 then oddElems ps else []   -- balanced quotes only: an apostrophe in a word (`couldn't`) is not a path
      if qs.isEmpty then [(((((before.splitOn ": ").getLast?.getD before).trimAscii.toString).splitOn " ").getLast?.getD before)] else qs
    | _ => []

/-- The last non-empty line of a text. -/
def lastLine (s : String) : String := (((s.splitOn "\n").map (·.trimAscii.toString)).filter (· ≠ "")).getLast?.getD ""

/-- **Structure, not text (1): an uncaught exception.** The guest's answer carries the traceback of an exception that ended the strike in its own field (`error`); the write tools (`write`, `edit`, a bare `open`)
raise `OSError` there, and its last line says `OSError: [Errno 30] Read-only file system: 'path'`. Only that last line counts: the same words anywhere else in a result (a doc or a log that was read and printed) are data. -/
def errorCandidates (e : Option String) : List String :=
  match e with
  | none => []
  | some t =>
    match (lastLine t).splitOn "OSError: [Errno 30] Read-only file system: " with
    | "" :: rest :: _ => oddElems (rest.splitOn "'")
    | _ => []

/-- **Structure, not text (2): a shell command that failed.** The `sh` helper starts the text of a command that exited non-zero with `[exit N]`; only then are its lines read for the shell's refusal. A command that exited 0
(a `cat` or `grep` of a log that quotes the words) is not a refused write. -/
def shellFailed (out : String) : Bool := out.startsWith "[exit " && !out.startsWith "[exit 0]"

def shellCandidates (out : String) : List String :=
  if shellFailed out then (out.splitOn "\n").flatMap candidatesOfLine else []

/-- A path relative to the work tree: the work tree's prefix dropped from an absolute path inside it, anything else as it is. -/
def relPath (work p : String) : String :=
  if (work ++ "/").toList.isPrefixOf p.toList then String.ofList (p.toList.drop (work.length + 1)) else p

/-- **The first write that cannot be**: the paths a STRUCTURED write failure says the jail refused to write that lie under the jail's read-only set (`ro`: the entries as the jail has them, absolute under the work tree
`work`; a refusal elsewhere, e.g. the repository's own `.git`, is not this check's). The structure is the guest's: the uncaught exception of the strike (`error`) and the output texts that begin with a failed command's
`[exit N]` (`outs`: what the strike printed and the value it returned). Result: `readOnly` paths relative to the work tree, once each in order. -/
def writeBlock (ro : List String) (work : String) (error : Option String) (outs : List String) : List Blocked :=
  let roRel := ro.map (relPath work)
  ((errorCandidates error ++ outs.flatMap shellCandidates).filterMap fun p =>
    match normalize (relPath work p) with
    | some n => if jailHit roRel n then some ⟨.readOnly, n⟩ else none
    | none => none).eraseDups

/-- **Every path a first-write stop names is a read-only path** (never a protected-but-writable one, never one outside the repository). -/
theorem writeBlock_readOnly (ro : List String) (work : String) (error : Option String) (outs : List String) : ∀ b ∈ writeBlock ro work error outs, b.kind = .readOnly := by
  intro b hb
  simp only [writeBlock] at hb
  have := List.mem_eraseDups.1 hb
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.1 this
  cases hn : normalize (relPath work p) with
  | none => simp [hn] at hp
  | some n => simp [hn] at hp; obtain ⟨_, rfl⟩ := hp; rfl

end LungSpec.Feasibility

namespace LungSpec.Refusal

def phToDo := "What to do:"
def phJailRO := "read-only in the crew's jail"

/-- What a run stopped at its first write to a read-only path is told. -/
def writeStopReason : String :=
  "this run wrote to a path that is " ++ phJailRO ++ ", so it was stopped at its first write there and no further model call was made. " ++
  phToDo ++ " give the change to a lane that can write there; name only files the crew can write; or declare the task read_only if it changes nothing."

end LungSpec.Refusal
