/-! # Which verify command a task runs, and what the jail may read beyond the toolchain (`scripts/task`)

The harness that runs one task (`scripts/task`) chooses, before the agent starts, the command a finish is verified by (`LUNG_VERIFY`) and the
fast check that is read again outside the jail after it, and it widens the jail's read-only mounts for one repository's own checks. The choice is
fifteen lines of shell; this module states it as a pure function, so a theorem can say what it never does. The handler (`Lung.TaskVerifyCheck`)
compares the function with those very lines run as a process; nothing imports this module yet (an unwired spec, AGENTS.md "Features").

What the script does, in its own words:

```
jail_ro=
fast=
if [ "$target" = "$repo" ]; then
  verify=${LUNG_TASK_VERIFY:-python3 scripts/gate-finish.py --jail}     # the override, else the finish check
else
  fast=$(git -C "$work" show HEAD:scripts/land.conf 2>/dev/null | sed -n 's/^LAND_GATES_CMD=//p' | tail -1 || true)
  verify=${LUNG_TASK_VERIFY-$fast}                                     # the override when SET, else the fast check
  [ "$verify" = "$fast" ] || fast=
  [ -z "$fast" ] || { verify=$(printf '%q %q %q' "$repo/scripts/verify-committed" "$(git -C "$work" rev-parse HEAD)" "$fast"); jail_ro=":$repo/scripts/verify-committed"; }
fi
```

Three details decide cases and are easy to read past: `-` (not `:-`) in `${LUNG_TASK_VERIFY-$fast}`, so an override set to the empty string is
still an override (and then the fast check, differing from it, is dropped); `tail -1`, so the LAST `LAND_GATES_CMD=` line of the land.conf at the
base commit wins; and the extra mount is added only when a fast check remains, never for the override's own command.

Two places where this spec and the shell part company, recorded rather than hidden (the handler's fixtures pin both, `Lung.TaskVerifyCheck`):

* **An empty override on this repository's branch.** `${LUNG_TASK_VERIFY:-default}` gives the default for an empty value, so with
  `LUNG_TASK_VERIFY=` alone the shell chooses the finish check; `verifyOf true (some "")` chooses the empty command (`override_wins_own`).
  `scripts/task` and `pool/claim` never pass an empty override here (an empty `LUNG_TASK_VERIFY` is what makes `pool/claim` fall back itself),
  and nothing imports this module yet: settle it when the spec gets its handler.
* **An empty fast check against an empty land.conf value, for another repository.** The shell's `-` keeps an empty override set, and its own
  `[ -z "$fast" ]` then drops the check and prints no mount; `verifyOf` builds the mount whenever the command equals the fast check, so it would
  report `["verify-committed"]`. `extraRo_nonempty_has_fast` carries `f ≠ ""` as its hypothesis for exactly this, and the handler's one gap
  fixture asserts the two answers as they are.

`%q` (bash's "quote so the shell reads back what I wrote"). This module implements it for the characters a path, a commit id and a command can
hold and that bash 5.2 escapes: space, tab, newline, `'`, `"`, `` ` ``, `\`, `$`, `~`, `#`, `!`, `*`, `?`, `[`, `]`, `{`, `}`, `(`, `)`, `;`,
`&`, `|`, `<`, `>`, `^`, `,`. Every other character (letters, digits, `/`, `.`, `_`, `-`, `+`, `=`, `:`, `@`, `%`, and bytes at or above 128,
which bash 5.2 prints as they are) is left alone. Control characters other than tab and newline are NOT handled: bash 5.2 prints them inside
a `$'...'` string as a backslash escape (`\a`, `\001`, ...), which this function does not write. What is not proved: that this list is bash's
whole escape set (the handler checks the function against the shell's own `printf %q`, case by case, as text). -/
namespace LungSpec.TaskVerify

/-- What `scripts/task` decides: `verify` is the command a finish is verified by (`LUNG_VERIFY`; empty = no verifier), `fast` is the repository's
own fast check that is re-run outside the jail (empty = none), `extraRo` is what is added to the jail's read-only mounts (`":" ++ e` per entry; the
script's `jail_ro`, as a list). -/
structure Verify where
  verify  : String := ""
  fast    : String := ""
  extraRo : List String := []
  deriving DecidableEq, Repr

/-! ## `%q` -/

/-- The characters bash 5.2's `printf %q` escapes (see the module docstring: which, and which are left alone). -/
def recurseChars : List Char := [' ', '\t', '\n', '\'', '"', '`', '\\', '$', '~', '#', '!', '*', '?', '[', ']', '{', '}', '(', ')', ';', '&', '|', '<', '>', '^', ',']

/-- Every character needs a `\` in front of it. -/
def mustQuote (c : Char) : Bool := recurseChars.contains c

/-- `$'...'`: the tab and newline written inside bash's ANSI-C quoting (`\t`, `\n`), a backslash itself `\\`, everything else as it is. -/
def ansiBody (cs : List Char) : String :=
  String.ofList (cs.flatMap fun c =>
    if c = '\t' then ['\\', 't'] else if c = '\n' then ['\\', 'n'] else if c = '\\' then ['\\', '\\'] else [c])

/-- One character as `%q` writes it: alone, escaped, or (tab and newline) as a `$'...'` string of one character. -/
def piece (c : Char) : String :=
  if !mustQuote c then String.singleton c
  else if c = '\t' || c = '\n' then s!"$'{ansiBody [c]}'"
  else String.singleton '\\' ++ String.singleton c

/-- A safe character stands alone: it needs no escape. -/
theorem piece_free (c : Char) (h : !mustQuote c) : piece c = String.singleton c := by simp [piece, h]

/-- A tab or a newline is written as a `$'...'` string. -/
theorem piece_tab (c : Char) (h : c = '\t' ∨ c = '\n') : piece c = s!"$'{ansiBody [c]}'" := by
  rcases h with rfl | rfl <;> simp [piece, mustQuote, recurseChars]

/-- **Bash's `printf %q` of one string**, over the characters `recurseChars` names; the module docstring says what is not handled (control
characters other than tab and newline, and a run of the same escaped character, which bash writes with one backslash and this writes with one
per character: `!!` is written `\\!\\!` where bash writes `\\!`; `scripts/task` quotes a path, a commit id and a command). A safe character
stands as it is, a tab or a newline is a one-character `$'...'`, anything else in `recurseChars` takes a `\`, the empty string is `''`. -/
def q (s : String) : String :=
  match s.toList with
  | [] => "''"
  | cs => String.join (cs.map piece)

/-- `q` is the join of one piece per character, when there is a character. -/
theorem q_cons (c : Char) (cs : List Char) : q (String.ofList (c :: cs)) = String.join ((c :: cs).map piece) := by
  have h : (String.ofList (c :: cs)).toList = c :: cs := String.toList_ofList
  rw [q, h]

/-- A run of safe characters builds its own text: joining the singles is the string. -/
theorem join_singles (cs : List Char) (h : ∀ c ∈ cs, !mustQuote c) : String.join (cs.map (fun c => String.singleton c)) = String.ofList cs := by
  induction cs with
  | nil => rfl
  | cons c ds ih =>
    have ih' := ih (fun e he => h e (by simp [he]))
    have h1 : List.map (fun c => String.singleton c) (c :: ds) = String.singleton c :: List.map (fun c => String.singleton c) ds :=
      List.map_cons ..
    rw [h1, String.join_cons, ih', String.ofList_cons]

/-- **A run of safe characters is itself**: `%q` leaves a word it need not escape exactly as it was (the paths and commands `scripts/task`
quotes, the shell reading each back unchanged). -/
theorem q_safe (c : Char) (cs : List Char) (h : !mustQuote c) (hcs : ∀ d ∈ cs, !mustQuote d) :
    q (String.ofList (c :: cs)) = String.ofList (c :: cs) := by
  rw [q_cons]
  have hm : (c :: cs).map piece = (c :: cs).map (fun d => String.singleton d) := by
    apply List.map_congr_left
    intro d hd
    exact piece_free d (by cases hd with | head => exact h | tail _ h' => exact hcs d h')
  rw [hm, join_singles (c :: cs) (by intro d hd; cases hd with | head => exact h | tail _ h' => exact hcs d h')]

/-- **`%q` changes nothing it need not**: a string of characters none of which bash escapes (`scripts/tier1.sh`, a commit id, `make`) is
written as itself; the empty string is `''`. -/
theorem q_plain (s : String) (h : ∀ c ∈ s.toList, !mustQuote c) :
    (s ≠ "" → q s = s) ∧ (s = "" → q s = "''") := by
  refine ⟨fun hne => ?_, fun he => by subst he; rfl⟩
  obtain ⟨c, cs, hc⟩ : ∃ c cs, s.toList = c :: cs := by
    cases hs : s.toList with
    | nil => exact absurd (by simpa using hs) hne
    | cons c cs => exact ⟨c, cs, rfl⟩
  have h' : q (String.ofList (c :: cs)) = String.ofList (c :: cs) :=
    q_safe c cs (h c (by rw [hc]; simp)) (fun d hd => h d (by rw [hc]; simp [hd]))
  have hsc : s = String.ofList (c :: cs) := by rw [← hc]; exact (String.ofList_toList (s := s)).symm
  rw [hsc, h']

/-! ### Reading another repository's land.conf -/

/-- `key` and `=` start the line: it carries a value (a line with the key anywhere else, or commented out, does not). -/
def namesKey (key line : String) : Bool := (key ++ "=").isPrefixOf line

/-- The value a line carries: the text after its first `=`, byte for byte (no `\r` stripped, no trim). -/
def afterKey (key line : String) : String := (line.drop (key.length + 1)).toString

/-- The value of the LAST line of `text` that starts with `key ++ "="`, `none` when no line does. `sed -n 's/^LAND_GATES_CMD=//p' | tail -1`:
only a line that STARTS with the key, and only one substitution per line. -/
def lastValue (key text : String) : Option String :=
  ((text.splitOn "\n").filter (namesKey key)).getLast?.map (afterKey key)

/-- The land.conf's fast check: the last `LAND_GATES_CMD=` line's value, byte for byte after the first `=` (no `\r` stripped, no trim), or none
when the file was read and names none (or, given no text, when it cannot be read at all: the script's `2>/dev/null ... || true`). -/
def fastOf (landConf : Option String) : Option String := landConf.bind (lastValue "LAND_GATES_CMD")

/-! ### The choice -/

/-- **The verify command of a task** (`scripts/task`, the block quoted in the module docstring). For this repository (`own`): the override when
the variable is set (non-empty), else the finish check; no fast check, no extra mount. For another repository: its land.conf's last
`LAND_GATES_CMD=` value as the fast check; the verify command is the override whenever it is SET (an empty override counts as set) else the fast
check; a fast check that differs from the verify command is dropped; and while a fast check remains, the command is `verify-committed <head> <fast>`
with each of the three `%q`-quoted, and the extra mount is `verify-committed`. -/
def verifyOf (own : Bool) (override : Option String) (landConf : Option String) (head : String) (verifyCommitted : String) : Verify :=
  if own then
    { verify := override.getD "python3 scripts/gate-finish.py --jail" }
  else
    match fastOf landConf with
    | none => { verify := override.getD "" }
    | some f =>
      let verify := override.getD f
      if verify = f then
        { verify := s!"{q verifyCommitted} {q head} {q f}", fast := f, extraRo := [verifyCommitted] }
      else { verify }

/-! ### The theorems -/

/-- **This repository's own task never reads land.conf**: its result is the same for every land.conf, read or not (the script's branch for this
repository never evaluates the `git show ... land.conf` command that the other branch runs, so no land.conf can change what it chooses). -/
theorem own_ignores_landConf (override : Option String) (head vc : String) (c1 c2 : Option String) :
    verifyOf true override c1 head vc = verifyOf true override c2 head vc := by
  simp [verifyOf]

/-- **An override always wins for this repository's verify command**: whenever the variable is set — set to any value, an empty one included —
the command is exactly that value, never the finish check. (Bash's `${LUNG_TASK_VERIFY:-default}` gives the default for an empty value, so the
shell's own result for `LUNG_TASK_VERIFY=` alone is the finish check: the spec keeps the override, and the handler's fixtures show the two
records. The empty value alone is the case to settle when this spec is wired to a handler.) -/
theorem override_wins_own (landConf : Option String) (head vc : String) (o : String) :
    (verifyOf true (some o) landConf head vc).verify = o := by
  simp [verifyOf]

/-- **An override always wins for another repository's verify command**: when the land.conf names `f` and the override gives `v` (`v = f` is
bash's `[ "$verify" = "$fast" ]` coming out true), the command is the three `%q` words — and its last word is `v`'s text too, so `verify-committed
<vc> <head> <v>` is what the shell runs — or, when `v` differs from `f`, the command IS `v` and the land.conf's check is dropped. Either way the
command is the override's, never silently the land.conf's. -/
theorem override_wins_foreign (landConf : Option String) (head vc v : String) (f : String) (hf : fastOf landConf = some f)
    (ho : (some v).getD f = v) :
    (verifyOf false (some v) landConf head vc).verify = s!"{q vc} {q head} {q v}" ∨
    ((verifyOf false (some v) landConf head vc).verify = v ∧
     (verifyOf false (some v) landConf head vc).fast = "") := by
  by_cases heq : v = f
  · refine Or.inl ?_
    simp only [verifyOf, hf, Option.getD_some]
    rw [ite_eq_left heq]
    subst heq
    rfl
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [verifyOf, hf, Option.getD_some, ite_eq_right heq]
      rfl
    · simp only [verifyOf, hf, Option.getD_some, ite_eq_right heq]
      rfl

/-- **An override set to the empty string is an override**: for another repository, a verify command forced empty drops the fast check it differs
from (the shell's `-`, where `:-` would have kept the fast check instead). -/
theorem empty_override_is_set (landConf : Option String) (head vc : String) (f : String) (hf : fastOf landConf = some f) (hne : f ≠ "") :
    (verifyOf false (some "") landConf head vc).verify = "" ∧ (verifyOf false (some "") landConf head vc).fast = "" := by
  simp only [verifyOf, hf]
  have hsf : ¬ (("" : String) = f) := fun h => hne h.symm
  rw [ite_eq_right (show ¬ (false = true) from by decide)]
  have hsf' : ¬ ((some "" : Option String).getD f = f) := hsf
  rw [ite_eq_right hsf']
  exact ⟨rfl, rfl⟩

/-- **A fast check absent from land.conf is never invented**: when the land.conf names none (or is not read at all), the fast check is empty and
nothing is added to the jail's read-only mounts; for this repository, in every case. -/
theorem no_fast_without_landConf (override : Option String) (head vc : String) (landConf : Option String)
    (h : fastOf landConf = none) :
    (verifyOf false override landConf head vc).fast = "" ∧
    (verifyOf false override landConf head vc).extraRo = [] ∧
    (verifyOf true override landConf head vc).fast = "" ∧
    (verifyOf true override landConf head vc).extraRo = [] := by
  simp [verifyOf, h]

/-- The result of this repository's own branch, as data: the override when it is set (non-empty), else the finish check; nothing else. -/
theorem own_shape (override : Option String) (head vc : String) :
    verifyOf true override none head vc = { verify := override.getD "python3 scripts/gate-finish.py --jail" } := by
  simp [verifyOf]

/-- The result of the other repository's branch as data: with a fast check `f` and a verify command equal to it, the three quoted words and
`f` (and the mount); with any other verify command, the command alone. -/
theorem foreign_shape (override : Option String) (landConf : Option String) (head vc : String) (f : String)
    (hf : fastOf landConf = some f) :
    (verifyOf false override landConf head vc =
        (if override.getD f = f then
           { verify := s!"{q vc} {q head} {q f}", fast := f, extraRo := [vc] }
         else { verify := override.getD f })) := by
  simp only [verifyOf, hf]
  by_cases heq : override.getD f = f
  · rw [ite_eq_left heq]
    rfl
  · rw [ite_eq_right heq]
    rfl

/-- **The extra mount is added only for a fast check that remains**: on the branch that sets the mount, the shell has already passed its
`[ -z "$fast" ]` test with a nonempty check (`f`, the land.conf's own), so a result whose mount is the quoted path carries a fast check that is
not the empty string. Without that hypothesis the empty value is the case `-z` removed before the mount's branch is ever reached: the spec builds
the mount for `verify = fast` alone, so the shell's `-z` is carried here by this hypothesis, and the handler's fixtures show it is the record the
two disagree on. -/
theorem extraRo_nonempty_has_fast (own : Bool) (override : Option String) (landConf : Option String) (head : String) (vc : String)
    (f : String) (hf : fastOf landConf = some f) (hne : f ≠ "")
    (hm : (verifyOf own override landConf head vc).extraRo = [vc]) :
    (verifyOf own override landConf head vc).fast ≠ "" := by
  cases own with
  | true => rw [show (verifyOf true override landConf head vc).extraRo = [] from rfl] at hm; exact absurd hm (by simp)
  | false =>
    by_cases hsame : override.getD f = f
    · rw [show verifyOf false override landConf head vc =
          { verify := s!"{q vc} {q head} {q f}", fast := f, extraRo := [vc] } from by
            rw [foreign_shape override landConf head vc f hf, ite_eq_left hsame]]
      exact hne
    · rw [show verifyOf false override landConf head vc = { verify := override.getD f } from by
            rw [foreign_shape override landConf head vc f hf, ite_eq_right hsame]] at hm
      exact absurd hm (by simp)

/-- **The extra mount is the script's**: when it is not empty, its only entry is the `verify-committed` path the script mounts (met or not). -/
theorem extraRo_mount_shape (own : Bool) (override : Option String) (landConf : Option String) (head : String) (vc : String)
    (f : String) (hf : fastOf landConf = some f) :
    (verifyOf own override landConf head vc).extraRo = [] ∨ (verifyOf own override landConf head vc).extraRo = [vc] := by
  cases own with
  | true => exact Or.inl rfl
  | false =>
    by_cases hsame : override.getD f = f
    · exact Or.inr (by rw [foreign_shape override landConf head vc f hf, ite_eq_left hsame])
    · exact Or.inl (by rw [foreign_shape override landConf head vc f hf, ite_eq_right hsame])

/-- **A text that never starts a line with the key names no fast check**: `lastValue` reads only lines that begin with `key ++ "="`, so a land.conf
whose every line misses the key (a commented-out setting, another setting, a blank) gives `none` — a fast check is never invented. -/
theorem lastValue_none_of_no_key (text : String) (h : ∀ l ∈ text.splitOn "\n", ¬ (("K=" : String).isPrefixOf l)) :
    lastValue "K" text = none := by
  unfold lastValue namesKey
  cases hf : (text.splitOn "\n").filter (fun l => ("K" ++ "=").isPrefixOf l) with
  | nil => rfl
  | cons x xs =>
    have hm : x ∈ (text.splitOn "\n").filter (fun l => ("K" ++ "=").isPrefixOf l) := by
      rw [hf]; exact List.mem_cons_self
    exact absurd (List.mem_filter.mp hm).2 (h x (List.mem_filter.mp hm).1)

/-- **A line that does not start at the first column with the key is not read**: after a blank (and by the same rule after any other first
character, or under a `#`), so a commented-out `LAND_GATES_CMD=` never runs. -/
theorem lastValue_needs_column_zero : namesKey "K" " K=make" = false ∧ namesKey "K" "#K=make" = false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **A line that starts with the key and its `=` is read**: the key is tested with its `=` (`LAND_GATES_CMD=`), so the value begins right after
it (`scripts/land.conf`'s one setting). -/
theorem namesKey_equals : namesKey "K" "K=make check" = true ∧ namesKey "K" "K2=make" = false := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end LungSpec.TaskVerify
