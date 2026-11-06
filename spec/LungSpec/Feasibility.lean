import LungSpec.Delegation
/-! # Is this delegation feasible? And the first write that proves it is not (the refusal at delegation; unproductive-calls report, root cause 2, fix (c))

A crew that is handed a task it cannot do does not fail fast: it reads, searches and reports, and every call costs money (task #91: four files to edit, all of them
in the jail's read-only `scripts/` and in the protected set (then the whole governance surface; today only the lander's files), and a finish gate that was red on the base: 82 model calls and no edit). Whether a task can be done at all is
decidable from facts the harness has, as early as the information exists:

* **At delegation, when files are named.** The delegate verb may carry the files the task will change (`files`). **Naming none is the normal case** (the agent discovers where to edit): it is
  *discover* mode, admitted and not checked here, and the same check runs at its first write (below). A task never has to guess files.
* **Each named path is judged alone** (`judge`): not a path inside the repository (`badPath`), under an entry of the crew jail's read-only set (`readOnly`, `scripts/task`'s `LUNG_JAIL_PROTECT`,
  by default the lander's own files), or matched by the protected set (`protectedSet`, `scripts/protected-paths.txt`, matched as `scripts/protected-set.sh` matches it).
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
exit code and first line); that Python's and the shell's wording of a refused write is the two shapes `candidatesOfLine` reads; that a model cannot forge the `sh` helper's `[exit N]` header (it could only stop itself). A `[` in a protected entry is read literally (no entry has one). -/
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

/-- The paths `scripts/task` mounts read-only in the crew jail by default (its `LUNG_JAIL_PROTECT`): the lander's own files, the plain (non-glob) entries of `scripts/protected-paths.txt`
(the signing-key patterns there are globs the jail mounts when a file fits them). Nothing else is read-only: the crew edits the spec, the impl, the scripts, the docs and `AGENTS.md` like any other change.
`scripts/test_feasibility.sh` pins it to that file; the handler's judge reads the file itself (`World.facts`). -/
def defaultJailReadOnly : List String := ["scripts/land-direct", "scripts/land-revert", "scripts/protected-paths.txt", "scripts/protected-set.sh"]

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

/-! ### The finish gate on the base -/

/-- What is known of the finish gate (tier 1) on the base the crew would start from. -/
inductive Base
  | green
  | red (check : String)
  | unknown
  deriving DecidableEq

/-- The first non-empty line of a text. -/
def firstLine (s : String) : String := ((s.splitOn "\n").map (·.trimAscii.toString)).find? (· ≠ "") |>.getD ""

/-- **A probe's answer** (exit code, what it printed): 0 is green, 1 is red and its first line names the failing check (`tier1` when it printed none); any other answer is no answer. -/
def Base.ofProbe (rc : Nat) (out : String) : Base :=
  if rc = 0 then .green
  else if rc = 1 then .red (let l := firstLine out; if l = "" then "tier1" else l)
  else .unknown

/-! ### The check -/

/-- The facts the check reads: the jail's read-only set, the protected set's entries, the finish gate's state on the base. -/
structure Facts where
  jailRO           : List String := defaultJailReadOnly
  protectedEntries : List String := []
  base             : Base := .unknown

/-- What the handler reads from the world for a delegation: `LUNG_JAIL_PROTECT`, `LUNG_TASK_REPO`, the primary clone's path and the text of its `scripts/protected-paths.txt` (empty
when it cannot be read: such a file lists nothing). -/
structure World where
  jailEnv       : Option String
  taskRepo      : Option String
  repo          : String
  protectedText : String

/-- Does the crew work on another repository than this one (`LUNG_TASK_REPO` names one)? -/
def otherRepo (taskRepo : Option String) (repo : String) : Bool :=
  let t := (taskRepo.getD "").trimAscii.toString
  t ≠ "" && t ≠ repo

/-- **The facts from the world**: the jail's list (`LUNG_JAIL_PROTECT`, colon-separated, else `scripts/task`'s default: the protected list's plain entries) and the protected list's text, which apply only when the crew works
on this repository (`scripts/task` protects nothing in another repository unless `LUNG_JAIL_PROTECT` says so); `base`: the finish gate's verdict. -/
def World.facts (w : World) (base : Base) : Facts :=
  { jailRO := match w.jailEnv with
      | some v => (v.splitOn ":").filter (· ≠ "")
      | none => if otherRepo w.taskRepo w.repo then [] else (entriesOf w.protectedText).filter fun e => !hasGlob e
    protectedEntries := if otherRepo w.taskRepo w.repo then [] else entriesOf w.protectedText
    base }

/-! ### The probe of the finish gate on the base (the handler runs it; every decision about it is here) -/

/-- The operator's probe command (`LUNG_BASE_PROBE`); an empty or unset one is none: the base is then `unknown`, which never refuses. -/
def probeCmd (env : Option String) : Option String := env.filter (· ≠ "")

/-- The probe is run by `timeout`, 900 seconds, under `bash -c`, in the primary clone. -/
def probeArgv (cmd : String) : List String := ["900", "bash", "-c", cmd]

/-- The base commit the probe stands for: what `git rev-parse HEAD` printed when it succeeded, else none (`""`: an unknown base is never cached). -/
def headOf (rc : Nat) (out : String) : String := if rc = 0 then out.trimAscii.toString else ""

/-- A verdict is kept for the commit it was read at, and only a real one (green or red) for a known commit. -/
def toCache (head : String) (b : Base) : Option (String × Base) := if head ≠ "" ∧ b ≠ .unknown then some (head, b) else none

/-- The kept verdict, if it is for this commit: the probe runs once per base. -/
def cached (c : Option (String × Base)) (head : String) : Option Base :=
  c.bind fun (h, b) => if head ≠ "" ∧ h = head then some b else none

/-- **The probe runs once per base**: a verdict kept for a commit is found again for that commit, and for no other. -/
theorem cached_toCache (head : String) (b : Base) (c : String × Base) (h : toCache head b = some c) : cached (some c) head = some b := by
  unfold toCache at h
  by_cases hc : head ≠ "" ∧ b ≠ .unknown
  · simp [hc] at h
    subst h; simp [cached, hc.1]
  · simp [hc] at h

theorem cached_other_commit (head h' : String) (b : Base) (hne : h' ≠ head) : cached (some (h', b)) head = none := by
  have : ¬ h' = head := hne
  simp [cached, this]

/-- **An unknown verdict is never kept** (so a probe that did not answer is asked again, and never turns into a refusal later). -/
theorem toCache_unknown (head : String) : toCache head .unknown = none := by simp [toCache]

/-- The probe's answers. -/
theorem ofProbe_green (out : String) : Base.ofProbe 0 out = .green := by simp [Base.ofProbe]
theorem ofProbe_unknown (rc : Nat) (out : String) (h0 : rc ≠ 0) (h1 : rc ≠ 1) : Base.ofProbe rc out = .unknown := by simp [Base.ofProbe, h0, h1]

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

/-- Why a delegation is refused: every path it names is blocked, or the finish gate is known red on the base. -/
inductive Why
  | paths (bs : List Blocked)
  | baseRed (check : String)
  deriving DecidableEq

/-- What the check answers: allow (the task is assigned; `excluded`: the named paths a crew cannot write, told to the steward), or refuse. -/
inductive Verdict
  | allow (excluded : List Blocked)
  | refuse (why : Why)
  deriving DecidableEq

/-- **One named path, judged alone**: none when a crew may write it (as far as the lists know), else why not. -/
def judge (f : Facts) (p : String) : Option Blocked :=
  match normalize p with
  | none => some ⟨.badPath, p⟩
  | some n => if jailHit f.jailRO n then some ⟨.readOnly, n⟩ else if protHit f.protectedEntries n then some ⟨.protectedSet, n⟩ else none

/-- The checks that need only the call and the lists (no probe). No file named is discover mode: admitted, nothing to check yet. A mixed set is admitted with its bad paths excluded; a set of which *every* path is
blocked is refused (nothing is left that a crew could do). A `read_only` task changes nothing. -/
def staticCheck (f : Facts) (a : Autonomy) (files : List String) : Verdict :=
  match a with
  | .readOnly => .allow []
  | _ =>
    let bs := files.filterMap (judge f)
    if !bs.isEmpty && bs.length == files.length then .refuse (.paths bs) else .allow bs

/-- The finish gate is known red on the base. -/
def baseCheck (f : Facts) (a : Autonomy) : Option Why :=
  match a, f.base with
  | .readOnly, _ => none
  | _, .red c => some (.baseRed c)
  | _, _ => none

/-- **The check**: the static reasons first, then the base. -/
def check (f : Facts) (a : Autonomy) (files : List String) : Verdict :=
  match staticCheck f a files with
  | .refuse w => .refuse w
  | .allow bs => match baseCheck f a with
    | some w => .refuse w
    | none => .allow bs

/-- Does the handler need the base's verdict (a probe) to decide? Only when nothing static refuses and the task edits: a refused task never costs a probe. -/
def needsProbe (f : Facts) (a : Autonomy) (files : List String) : Bool :=
  decide (a ≠ .readOnly) && (match staticCheck f a files with | .allow _ => true | .refuse _ => false)

/-- The files a call names: comma- or newline-separated, blanks dropped. -/
def parseFiles (s : String) : List String :=
  (((s.splitOn "\n").flatMap (·.splitOn ",")).map (·.trimAscii.toString)).filter (· ≠ "")

/-! ### The pool's check: an item that names a path no crew can write is refused when it is enqueued, before any model call

The pool's `enqueue` reads the item's `files:` and asks the same `judge` the delegation does (no second list): a crew would burn a prebuild and calls and stop at its first write there. Unlike a delegation, which
assigns a mixed set with its bad paths excluded, an item is a whole brief a human wrote with its `done-when`, so one path no crew can write is enough: the item goes to a lane that can write there. -/

/-- The named paths no crew can write, and why. -/
def itemBlocked (f : Facts) (files : List String) : List Blocked := files.filterMap (judge f)

/-- The words of the refusal: which paths, and what to do. -/
def itemRefusal (bs : List Blocked) : String :=
  s!"refused: the item names a path no crew can write ({tagOf bs}): the crew jail keeps it read-only, it is protected, or it is not a path in the repository, so a crew run would spend a build and model calls and stop at its first write there. " ++
  "What to do: give the item to a human lane that can write there, or name only files the crew can write."

/-- A path an item names is refused exactly when `judge` blocks it. -/
theorem itemBlocked_sound (f : Facts) (files : List String) (b : Blocked) (h : b ∈ itemBlocked f files) : ∃ p ∈ files, judge f p = some b := by
  simpa [itemBlocked, List.mem_filterMap] using h

/-- An item that names nothing (discover mode), or only writable paths, is not refused. -/
theorem itemBlocked_discover (f : Facts) : itemBlocked f [] = [] := rfl

/-- **A read-only task is never refused here**: it changes nothing. -/
theorem check_readOnly_admits (f : Facts) (files : List String) : check f .readOnly files = .allow [] := by
  simp [check, staticCheck, baseCheck]

/-- **Naming nothing is discover mode: admitted** (the base permitting): a task never has to guess files. -/
theorem check_discover_admits (f : Facts) (a : Autonomy) (hb : ∀ c, f.base ≠ .red c) : check f a [] = .allow [] := by
  cases a <;> simp [check, staticCheck, baseCheck] <;> (cases hb' : f.base <;> simp_all)

/-- A probe is needed only for a task nothing static refuses. -/
theorem needsProbe_iff (f : Facts) (a : Autonomy) (files : List String) :
    needsProbe f a files = true ↔ a ≠ .readOnly ∧ ∃ bs, staticCheck f a files = .allow bs := by
  unfold needsProbe
  cases hs : staticCheck f a files <;> simp

/-- A `filterMap` keeps every element exactly when `f` answers `some` for each. -/
theorem filterMap_len_iff {α β : Type} (f : α → Option β) : ∀ l : List α, (l.filterMap f).length = l.length ↔ ∀ x ∈ l, (f x).isSome = true
  | [] => by simp
  | x :: xs => by
    have ih := filterMap_len_iff f xs
    have hle := List.length_filterMap_le f xs
    cases hx : f x <;> simp [hx, ih] <;> omega

/-- Some named path is writable, or every one is blocked. -/
theorem some_good_or_all_blocked (f : Facts) (files : List String) : (∃ p ∈ files, judge f p = none) ∨ ∀ p ∈ files, (judge f p).isSome = true := by
  cases hfind : files.find? (fun p => (judge f p).isNone) with
  | some p =>
    refine Or.inl ⟨p, List.mem_of_find?_eq_some hfind, ?_⟩
    have := List.find?_some hfind
    simpa using this
  | none =>
    refine Or.inr fun p hp => ?_
    have := List.find?_eq_none.1 hfind p hp
    cases hj : judge f p <;> simp_all

/-- What a static admission says: only the named paths that `judge` blocks are excluded, each once and in order, and (when something is named) something good is left. -/
theorem static_admit (f : Facts) (a : Autonomy) (files : List String) (bs : List Blocked) (ha : a ≠ .readOnly) (h : staticCheck f a files = .allow bs) :
    bs = files.filterMap (judge f) ∧ (files ≠ [] → ∃ p ∈ files, judge f p = none) := by
  have hb : bs = files.filterMap (judge f) ∧ ¬ (!(files.filterMap (judge f)).isEmpty && (files.filterMap (judge f)).length == files.length) = true := by
    cases a with
    | readOnly => exact absurd rfl ha
    | edit | editAndCommit =>
      all_goals
        unfold staticCheck at h
        simp only [] at h
        by_cases hc : (!(files.filterMap (judge f)).isEmpty && (files.filterMap (judge f)).length == files.length) = true
        · simp [hc] at h
        · simp only [hc, Bool.false_eq_true, ite_false, Verdict.allow.injEq] at h
          exact ⟨h.symm, hc⟩
  obtain ⟨h1, h2⟩ := hb
  refine ⟨h1, fun hne => ?_⟩
  rcases some_good_or_all_blocked f files with hg | hall
  · exact hg
  · exfalso
    apply h2
    have hl : (files.filterMap (judge f)).length = files.length := (filterMap_len_iff (judge f) files).2 hall
    have hne' : (files.filterMap (judge f)).isEmpty = false := by
      cases hh : files.filterMap (judge f) with
      | nil => rw [hh] at hl; cases files with | nil => exact absurd rfl hne | cons x xs => simp at hl
      | cons x xs => rfl
    simp [hne', hl]

/-- **What passing means.** A task that edits and is admitted has a base not known red; its excluded paths are exactly the named paths a crew cannot write (`judge`); and if it named anything, something it
named is writable (each of the rest is either writable or excluded by name). -/
theorem check_admit_sound (f : Facts) (a : Autonomy) (files : List String) (bs : List Blocked) (ha : a ≠ .readOnly) (h : check f a files = .allow bs) :
    (∀ c, f.base ≠ .red c) ∧ bs = files.filterMap (judge f) ∧ (files ≠ [] → ∃ p ∈ files, judge f p = none) ∧
    (∀ p ∈ files, judge f p = none ∨ ∃ b ∈ bs, judge f p = some b) := by
  have hsb : staticCheck f a files = .allow bs ∧ baseCheck f a = none := by
    unfold check at h
    cases hh : staticCheck f a files with
    | refuse w => simp [hh] at h
    | allow e =>
      simp only [hh] at h
      cases hb : baseCheck f a with
      | some w => simp [hb] at h
      | none => simp [hb] at h; exact ⟨by rw [h], rfl⟩
  obtain ⟨hs, hb⟩ := hsb
  obtain ⟨k1, k2⟩ := static_admit f a files bs ha hs
  refine ⟨?_, k1, k2, ?_⟩
  · intro c hc; cases a <;> simp_all [baseCheck]
  · intro p hp
    cases hj : judge f p with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b, by rw [k1]; exact List.mem_filterMap.2 ⟨p, hp, hj⟩, rfl⟩

/-- **A mixed set is admitted; only its bad paths are excluded, and they are named**: when something named is writable and the base is not red, the task is assigned with exactly the blocked paths excluded. -/
theorem check_mixed_admits (f : Facts) (a : Autonomy) (files : List String) (ha : a ≠ .readOnly) (hb : ∀ c, f.base ≠ .red c) (p : String) (hp : p ∈ files) (hg : judge f p = none) :
    check f a files = .allow (files.filterMap (judge f)) := by
  have hbase : baseCheck f a = none := by cases a <;> simp_all [baseCheck] <;> (cases hh : f.base <;> simp_all)
  have hs : staticCheck f a files = .allow (files.filterMap (judge f)) := by
    cases a with
    | readOnly => exact absurd rfl ha
    | edit | editAndCommit =>
      all_goals
        unfold staticCheck
        simp only []
        have hlt : (files.filterMap (judge f)).length ≠ files.length := by
          intro hl
          have := ((filterMap_len_iff (judge f) files).1 hl) p hp
          simp [hg] at this
        simp [hlt]
  simp [check, hs, hbase]

/-- **A task is refused whole only when every path it names is blocked**, and the refusal names them all. -/
theorem check_refuses_all_blocked (f : Facts) (a : Autonomy) (files : List String) (ha : a ≠ .readOnly) (hne : files ≠ [])
    (hall : ∀ p ∈ files, (judge f p).isSome = true) : check f a files = .refuse (.paths (files.filterMap (judge f))) := by
  have hl : (files.filterMap (judge f)).length = files.length := (filterMap_len_iff (judge f) files).2 hall
  have hne' : (files.filterMap (judge f)).isEmpty = false := by
    cases hh : files.filterMap (judge f) with
    | nil => rw [hh] at hl; cases files with | nil => exact absurd rfl hne | cons x xs => simp at hl
    | cons x xs => rfl
  cases a with
  | readOnly => exact absurd rfl ha
  | edit | editAndCommit => all_goals simp [check, staticCheck, hne', hl]

/-- **A red base refuses an editing task that nothing static refuses.** -/
theorem check_refuses_red (f : Facts) (a : Autonomy) (files : List String) (bs : List Blocked) (ha : a ≠ .readOnly) (c : String) (hb : f.base = .red c)
    (hs : staticCheck f a files = .allow bs) : check f a files = .refuse (.baseRed c) := by
  cases a with
  | readOnly => exact absurd rfl ha
  | edit | editAndCommit => all_goals simp [check, hs, baseCheck, hb]

/-- **The #91 shape, now on the lander's own files**: a task that names only the lander's files is refused, naming every one of them; a task that names one among a writable file is assigned with exactly it excluded;
the spec, the impl, the scripts, the docs and `AGENTS.md` are writable (the old governance surface is no longer read-only); naming nothing is admitted (discover mode: the first write decides); a directory is not hit for what it holds. -/
theorem task91_shapes :
    check {} .editAndCommit ["scripts/land-direct", "scripts/protected-set.sh"] = .refuse (.paths [⟨.readOnly, "scripts/land-direct"⟩, ⟨.readOnly, "scripts/protected-set.sh"⟩]) ∧
    check {} .edit ["./scripts//land-revert"] = .refuse (.paths [⟨.readOnly, "scripts/land-revert"⟩]) ∧
    check {} .edit ["docs/limits.md", "scripts/protected-paths.txt"] = .allow [⟨.readOnly, "scripts/protected-paths.txt"⟩] ∧
    check {} .edit ["docs/limits.md"] = .allow [] ∧
    check {} .edit [] = .allow [] ∧
    check {} .edit ["impl", "docs", "scripts"] = .allow [] ∧
    check {} .edit ["spec/LungSpec/Feasibility.lean", "impl/Lung/Check.lean", "scripts/tier1.sh", "docs/worktrees.md", "AGENTS.md"] = .allow [] ∧
    check {} .readOnly ["scripts/land-direct"] = .allow [] := by
  decide +kernel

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
