
import LungSpec.ShellGlob
/-! # LungSpec.JailProtect: the crew jail's read-only set, as the shell computes it

`scripts/protected-jail.sh ROOT [REV]` prints the set of paths a crew's jail keeps read-only for ONE repository: that repository's own lander files and signing keys, nothing else. The
script is the definition; this module is the same decision as a pure function, over the text of the two files it reads and the repository's file list, so that the set can be proved about
(`protectedSet`) instead of only run. Nothing imports it yet: it is the spec of the script, unwired (branch by abstraction).

What the script decides, in order:
1. **Which list.** The repository's own `scripts/protected-paths.txt` when it has one: its plain entries are all kept, because the list is this repository's own. Else the LAST
   `LAND_PROTECTED=` line of its `scripts/land.conf`, whose value is space separated, plus the two signing-key globs `*.signers` and `*.pub` (an empty value counts as none: the default
   branch runs). Else `scripts/land-direct` plus those two globs.
2. **The entry grammar.** Everything after a `#` is a comment; all whitespace is removed from what is left; a leading `?` is dropped; an empty entry is skipped.
3. **A glob entry** (one containing `*`, `?` or `[`) yields the files that match it (`LungSpec.ShellGlob.globMatch`, the matcher checked against bash), in the file list's order. A
   **plain entry** has its trailing `/` dropped and is kept when the list is the repository's own, or when some file equals it or lies under it (the script's own test:
   `f = e` or `f` starts with `e` followed by `/`).

The output keeps the order of the entries, and a file two entries yield appears twice: the script does not de-duplicate. The result is the list the script prints joined with `:`.

**Where the shell's own semantics are NOT reproduced** (each is a fact of the script, not of this spec; the suite's three repository shapes avoid them): the script's entry filter is
`tr -s ' \t' '\n\n'`, which squeezes runs of space and tab only, so a CR is kept in an entry and a line of only CRs is not empty; the `?` dropped is the leading one only, so `??x` stays;
and the `mapfile`/`read` split loses a final newline, so a last line with no newline is still read. A whitespace character here is a space, a tab, a CR or an LF; the entry helpers are on
characters (`List Char`) so that their lemmas are plain list facts. `LungSpec.ShellGlob.globMatch` is the only matcher. Two facts stay UNPROVED and are the script's own reading, not this
spec's: that its `while read` loop makes the same entries of the same lines (`words`, `lines`), and that its `${f#"${l%/}"/}` prefix test is `covers`; the suite in
`impl/Lung/JailProtectCheck.lean` checks both against the real script. -/
namespace LungSpec.JailProtect

open LungSpec.ShellGlob (globMatch)

/-! ## The line split -/

/-- A character list split on `\n`: each break ends a line, and a trailing break adds no empty line. -/
def splitLines : List Char → List (List Char)
  | [] => [[]]
  | '\n' :: rest => [] :: splitLines rest
  | c :: rest => match splitLines rest with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls

/-- A text into its lines, on `\n` only (the shell's `read`): a final newline ends the last line and adds no empty one. A `\r` ending a line is dropped. -/
def lines (s : String) : List String :=
  let ls := splitLines s.toList
  let ls := if s.toList.reverse.head? = some '\n' then ls.dropLast else ls
  ls.map fun l => String.ofList ((l.reverse.dropWhile (fun c => c = '\r')).reverse)

/-! ## The choice of the list -/

/-- The two signing-key globs the lander's own list adds. -/
def keyGlobs : List String := ["*.signers", "*.pub"]

/-- The default list: the lander lung vendors, and the signing keys. -/
def defaultEntries : List String := "scripts/land-direct" :: keyGlobs

/-- The value of the LAST `LAND_PROTECTED=` line of a text, or `none` when there is none (the shell's `grep -E '^LAND_PROTECTED=' | tail -1`). -/
def landProtectedValue (lines : List String) : Option String :=
  (lines.filter (fun l => l.startsWith "LAND_PROTECTED=")).reverse.head?.map fun l => (l.drop "LAND_PROTECTED=".length).toString

/-- A space, a tab, a CR or an LF: what the shell's `tr -s ' \t' '\n\n'` and its `[[:space:]]` removal see. -/
def isBlank (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n'

/-- **Dropping while a predicate holds does not grow a list.** -/
theorem dropWhile_length_le {α} (p : α → Bool) : ∀ (l : List α), (l.dropWhile p).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.dropWhile]
    by_cases h : p x = true
    · simp [h]; omega
    · simp [h]

theorem afterFirst_length_lt (c : Char) (rest : List Char) (h : isBlank c = false) :
    ((c :: rest).dropWhile (fun d => !isBlank d) |>.dropWhile isBlank).length < (c :: rest).length := by
  have hwc : ((c :: rest).dropWhile (fun d => !isBlank d)).length ≤ rest.length := by
    rw [List.dropWhile_cons_of_pos (p := fun d => !isBlank d) (by simpa using h)]
    exact dropWhile_length_le _ _
  exact Nat.lt_of_le_of_lt (dropWhile_length_le _ _) (Nat.lt_succ_of_le hwc)

/-- A character list as words: every run of blanks is one break (so the value's spaces, tabs and the final newline are the same break), nothing else is. -/
def words : List Char → List (List Char)
  | [] => []
  | c :: rest => if isBlank c then words rest
    else (c :: rest).takeWhile (fun d => !isBlank d) :: words ((c :: rest).dropWhile (fun d => !isBlank d) |>.dropWhile isBlank)
termination_by cs => cs.length
decreasing_by
  simp_wf
  have hb : isBlank c = false := by
    cases hh : isBlank c with
    | false => rfl
    | true => exact absurd hh (by assumption)
  exact afterFirst_length_lt c rest hb

/-- The words of a text, on the head. -/
theorem words_cons (c : Char) (rest : List Char) :
    words (c :: rest) = if isBlank c then words rest
      else (c :: rest).takeWhile (fun d => !isBlank d) :: words ((c :: rest).dropWhile (fun d => !isBlank d) |>.dropWhile isBlank) := by
  rw [words.eq_def]

/-- **The lander's own list as the shell reads it**: the value's words, then the two key globs. -/
def landerEntries (value : String) : List String :=
  (words value.toList).map String.ofList ++ keyGlobs

/-- The entries of the chosen list, in the script's order. -/
def rawEntries (protectedPaths : Option String) (landConf : Option String) : List String :=
  match protectedPaths with
  | some p => lines p
  | none =>
    match landConf with
    | some conf =>
      match landProtectedValue (lines conf) with
      | some v => if v.isEmpty then defaultEntries else landerEntries v
      | none => defaultEntries
    | none => defaultEntries

/-- The chosen list is the repository's own (`protected-paths.txt`): its plain entries are kept whether or not a file has them. -/
def ownList (protectedPaths : Option String) : Bool := protectedPaths.isSome

/-! ## The entry grammar -/

/-- Everything after a `#` is a comment: the characters before the first `#`. -/
def commentlessChars (cs : List Char) : List Char := cs.takeWhile (fun c => c ≠ '#')

/-- Everything after a `#` is a comment: the entry's characters before the first `#`. -/
def commentless (s : String) : List Char := commentlessChars s.toList

/-- All whitespace removed. -/
def stripSpace (cs : List Char) : List Char := cs.filter (fun c => !isBlank c)

/-- A leading `?` dropped (the "optional" marker: the entry names a file the repository may lack). -/
def dropQuestion (cs : List Char) : List Char := cs.dropWhile (fun c => c = '?')

/-- An entry's characters as the script reads it: comment, whitespace and the leading `?` removed. -/
def normChars (s : String) : List Char := dropQuestion (stripSpace (commentless s))

/-- An entry as the script reads it. -/
def normalize (s : String) : String := String.ofList (normChars s)

/-- A plain entry's characters: its trailing `/`s dropped. -/
def plainChars (cs : List Char) : List Char := (cs.reverse.dropWhile (fun c => c = '/')).reverse

/-- A trailing `/` dropped: the path a plain entry names. -/
def plainPath (s : String) : String := String.ofList (plainChars s.toList)

/-- Whether the entry is a shell glob: it contains `*`, `?` or `[`. -/
def isGlob (s : String) : Bool := s.toList.any fun c => c = '*' || c = '?' || c = '['

theorem normalize_eq (s : String) : normalize s = String.ofList (normChars s) := rfl

/-- **A comment-only or blank line's entry is empty**: nothing to keep. The hypothesis says the line (before its `#`) has no character that survives the whitespace removal, which is
what the script's `${l%%#*}` and `${l//[[:space:]]/}` leave empty. -/
theorem normChars_of_blank (l : String) (h : (stripSpace (commentless l)).isEmpty = true) : normChars l = [] := by
  have h' : stripSpace (commentless l) = [] := by simpa using h
  simp only [normChars, dropQuestion, h']
  rfl

/-- A line without a `#` is all its own characters. -/
theorem commentless_of_no_hash (s : String) (h : s.toList.takeWhile (fun c => c ≠ '#') = s.toList) : commentless s = s.toList := by
  unfold commentless commentlessChars
  rw [h]

/-! ## The set -/

/-- The files a glob entry yields, in the file list's order: `globMatch` decides. -/
def globHits (pattern : String) (files : List String) : List String := files.filter fun f => globMatch pattern.toList f.toList

/-- Whether a plain entry `e` covers a file `f`: the file is `e`, or lies under it (`e` followed by `/`). -/
def covers (e f : String) : Bool := f == e || f.startsWith (e ++ "/")

/-- The files a plain entry covers, in the file list's order. -/
def plainHits (e : String) (files : List String) : List String := files.filter fun f => covers e f

/-- What one entry yields: its files (a glob), its own path (a plain entry of the repository's own list), or nothing. -/
def entryFiles (own : Bool) (e : String) (files : List String) : List String :=
  if e.isEmpty then []
  else if isGlob e then globHits e files
  else if own || !(plainHits e files).isEmpty then [plainPath e]
  else []

/-- **The set**: what `scripts/protected-jail.sh` prints, as a list. The order is the entries' order; a file two entries yield appears twice. -/
def protectedSet (protectedPaths : Option String) (landConf : Option String) (files : List String) : List String :=
  ((rawEntries protectedPaths landConf).map normalize).flatMap fun e => entryFiles (ownList protectedPaths) e files

/-! ## The theorems -/

/-- **The default list is the lander and the two key globs.** Rules out a default that names something else or omits a key glob. -/
theorem default_entries : rawEntries none none = ["scripts/land-direct", "*.signers", "*.pub"] := by
  simp [rawEntries, defaultEntries, keyGlobs]

/-- **An empty `LAND_PROTECTED=` value is no list**: the default branch runs. Rules out an empty value silencing the lander's file. -/
theorem empty_value_is_default (conf : String) (h : landProtectedValue (lines conf) = some "") :
    rawEntries none (some conf) = defaultEntries := by
  simp only [rawEntries, h]
  simp

/-- **The own list wins over `land.conf`**: a repository's own `protected-paths.txt` is the list, whatever its land.conf says. Rules out a land.conf list overriding the own one. -/
theorem own_list_wins (p conf : String) : rawEntries (some p) (some conf) = lines p := by
  simp only [rawEntries]

/-- **`land.conf` wins over the default**: a non-empty `LAND_PROTECTED=` value is the list (with the key globs). Rules out the default lander for a repository whose land.conf names its own. -/
theorem landconf_wins (conf v : String) (h : landProtectedValue (lines conf) = some v) (hv : v ≠ "") :
    rawEntries none (some conf) = landerEntries v := by
  simp only [rawEntries, h]
  rw [ite_eq_right (by simpa using hv)]

/-- **Every plain entry of an own list is in the result.** Rules out: an own list whose plain entries are dropped when no file has them (the "another's list" branch). -/
theorem plain_entry_of_own_list (p : String) (files : List String) (e : String)
    (hm : e ∈ ((lines p).map normalize).filter fun e => !isGlob e && e ≠ "") :
    plainPath e ∈ protectedSet (some p) none files := by
  show plainPath e ∈ ((lines p).map normalize).flatMap fun e => entryFiles true e files
  have h1 : e ∈ (lines p).map normalize := (List.mem_filter.mp hm).1
  have hg := (List.mem_filter.mp hm).2
  have hg0 : isGlob e = false := by simpa using (Bool.and_eq_true_iff.mp hg).1
  have hg2 : e ≠ "" := by simpa using (Bool.and_eq_true_iff.mp hg).2
  exact List.mem_flatMap.mpr ⟨e, h1, by
    simp only [entryFiles, hg0]
    simp [hg2]⟩

/-- **Every element of the result is either a plain entry or a file.** Rules out: a plain entry's path for a list that is not the repository's own, or a file its entries do not cover. -/
theorem plain_or_file_aux (l : List String) (own : Bool) (files : List String) (x : String)
    (hx : x ∈ l.flatMap fun m => entryFiles own (normalize m) files) :
    l.any (fun m => !isGlob (normalize m) && normalize m ≠ "" && plainPath (normalize m) = x) = true ∨ x ∈ files := by
  rw [List.mem_flatMap] at hx
  obtain ⟨m, hm, hxe⟩ := hx
  have hne0 : (normalize m).isEmpty = false := by
    cases hm' : (normalize m).isEmpty with
    | false => rfl
    | true =>
      unfold entryFiles at hxe
      rw [ite_eq_left hm'] at hxe
      exact absurd hxe (by simp)
  obtain ⟨hne, hxe⟩ : (normalize m).isEmpty = false ∧
      x ∈ (if isGlob (normalize m) = true then globHits (normalize m) files
        else if own || !(plainHits (normalize m) files).isEmpty then [plainPath (normalize m)] else []) :=
    ⟨hne0, by unfold entryFiles at hxe; rw [ite_eq_right (by simpa using hne0)] at hxe; exact hxe⟩
  by_cases hg : isGlob (normalize m) = true
  · rw [ite_eq_left hg] at hxe
    exact Or.inr (List.mem_filter.mp hxe).1
  · rw [ite_eq_right hg] at hxe
    by_cases ho : own || !(plainHits (normalize m) files).isEmpty
    · rw [ite_eq_left ho] at hxe
      have hxp : x = plainPath (normalize m) := by
        simpa using hxe
      have hpred : (!isGlob (normalize m) && (normalize m ≠ "") && (plainPath (normalize m) = x)) = true := by
        show (!isGlob (normalize m) && decide (normalize m ≠ "") && decide (plainPath (normalize m) = x)) = true
        have hgf : isGlob (normalize m) = false := by simpa using hg
        rw [hgf]
        rw [Bool.not_false, Bool.true_and, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · apply of_decide_eq_true
          simpa [String.isEmpty_iff] using hne
        · apply of_decide_eq_true
          simp only [decide_eq_true_eq]
          exact hxp.symm
      exact Or.inl (List.any_eq_true.mpr ⟨m, hm, hpred⟩)
    · rw [ite_eq_right ho] at hxe
      exact absurd hxe (by simp)

theorem result_plain_or_file (protectedPaths landConf : Option String) (files : List String) (x : String)
    (hx : x ∈ protectedSet protectedPaths landConf files) :
    (rawEntries protectedPaths landConf).any (fun m => !isGlob (normalize m) && normalize m ≠ "" && plainPath (normalize m) = x) = true
      ∨ x ∈ files := by
  have hx' : x ∈ (rawEntries protectedPaths landConf).flatMap
      fun m => entryFiles (ownList protectedPaths) (normalize m) files := by
    simpa only [protectedSet, List.flatMap_map] using hx
  exact plain_or_file_aux _ _ files x hx'

/-! ## Witnesses: each hypothesis above can hold (evaluated, not decided: the definitions recurse well-foundedly) -/

section witnesses

/-- **The own-list branch**: a plain entry no file has is kept, a comment and a blank line add nothing, a `?`-optional glob (here `k?pub`, free of `*`, which the matcher unfolds) yields its file, a directory its path (so the hypothesis of
`plain_entry_of_own_list` can hold). -/
theorem witness_own : protectedSet (some "scripts/land-direct\n# a comment\n\ndocs\n?k?pub\n") none
    ["scripts/land-direct", "docs/a.md", "k.pub"] = ["scripts/land-direct", "docs", "k.pub"] := by
  simp [protectedSet, rawEntries, ownList, entryFiles, lines, splitLines, normalize, normChars, commentless, commentlessChars, stripSpace, dropQuestion, isBlank, isGlob, plainHits, covers, globHits, globMatch, plainPath, plainChars, ShellGlob.tokens, ShellGlob.matchToks, ShellGlob.Tok.accepts]

end witnesses

end LungSpec.JailProtect
