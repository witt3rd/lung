import Std.Data.String.ToNat
/-! # LungSpec.WorkPrompt: the worker's prompt and a dollar amount in picodollars

Two small pure functions of the worker's preparation (decision 0043, slice 3), UNWIRED: nothing imports this module yet; `Lung.WorkPromptCheck` compares it with the real bash and jq of `pool/claim`.

## `prompt`
`pool/claim` (the variable `prompt=` after the comment "PREBUILD (S1 finding)") writes the intent, a blank line, `Done when: ` and the done-when text, a line `Files: ` and the files list (or the word `discover`),
a blank line and a fixed closing paragraph. Each of the three values comes from a bash COMMAND SUBSTITUTION `$(jq -r ...)`, which STRIPS EVERY TRAILING NEWLINE of the value (and only newlines: trailing spaces stay).
`strip` is that. `.files // "discover"` in jq is `discover` for null, absent and false, and the string itself otherwise (an empty string stays empty): the caller maps null, absent and false to `none`.

## `picoOfUsd`
An EXACT decimal parse of a dollar amount (1 USD = 10^12 picodollars): digits, optionally a dot and 1 to 12 digits; anything else (empty, a sign, an exponent, a second dot, a missing integer or fraction part,
13 fractional digits) is `none`, which the caller must treat as a refusal. TODAY `pool/claim` does `jq -nr --argjson u "$fuse_usd" '$u * 1000000000000 | floor'`, which is FLOATING POINT: for some decimals it is ONE
PICODOLLAR LOW (`4.35` gives `4349999999999`, `1.005` gives `1004999999999`). That is an INTENDED difference: the spec is exact, and money is what it protects: a fuse that is computed from a float can be
a picodollar under what the owner wrote, and a ledger that adds such numbers drifts. Other differences: jq also accepts forms the spec refuses (an exponent `1e3`, a trailing dot `1.`); the spec refuses them (`none`), and a refusal can never raise a fuse above what the string says.

Both are structural recursions on `List Char` (never well-founded recursion, which does not reduce under `decide`).

What is proved: `prompt_contains` (the stripped intent, the stripped done-when and the files text appear in order), `prompt_trailer` (the prompt ends with the fixed trailer), `files_none_is_discover`,
`strip_idempotent`, `picoOfUsd_integer` (digits `d` give `d.toNat? * 10^12`) and `picoOfUsd_frac` (`A.B` gives `A * 10^12 + B * 10^(12 - len B)`), each beside a non-vacuity witness. -/
namespace LungSpec.WorkPrompt

/-- The characters with every trailing newline removed (the bash `$(...)` rule): a newline is dropped when nothing but newlines follows it. -/
def stripL : List Char → List Char
  | [] => []
  | c :: cs =>
    match stripL cs with
    | [] => if c = '\n' then [] else [c]
    | r :: rs => c :: r :: rs

/-- `$(...)` on a value: every trailing `'\n'` removed, nothing else (spaces stay). -/
def strip (s : String) : String := String.ofList (stripL s.toList)

/-- The fixed closing paragraph of the prompt, byte for byte as `pool/claim` has it. -/
def trailer : String :=
  "You created it, you destroy it: before you finish, destroy every worktree, tmp dir, venv, cache and container you created, in your own trap; say so in your last status line."

/-- The files text: the word `discover` for no list (jq's `// "discover"` on null, absent or false), else the list with its trailing newlines stripped. -/
def filesText : Option String → String
  | none => "discover"
  | some f => strip f

/-- **The prompt**: intent, a blank line, `Done when: ` and the done-when, a line `Files: ` and the files text, a blank line, the trailer; each value stripped as `$(jq -r ...)` strips it. -/
def prompt (intent doneWhen : String) (files : Option String) : String :=
  strip intent ++ "\n\nDone when: " ++ strip doneWhen ++ "\nFiles: " ++ filesText files ++ "\n\n" ++ trailer

theorem stripL_cons (c : Char) (cs : List Char) :
    stripL (c :: cs) = if c = '\n' ∧ stripL cs = [] then [] else c :: stripL cs := by
  cases h : stripL cs with
  | nil => by_cases hc : c = '\n' <;> simp [stripL, h, hc]
  | cons r rs => simp [stripL, h]

theorem stripL_idempotent (l : List Char) : stripL (stripL l) = stripL l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = '\n' ∧ stripL cs = []
    · obtain ⟨h1, h2⟩ := h
      simp [h1, h2, stripL]
    · have h' : ¬ (c = '\n' ∧ stripL (stripL cs) = []) := by rw [ih]; exact h
      have e1 : stripL (c :: cs) = c :: stripL cs := by rw [stripL_cons]; simp [h]
      rw [e1, stripL_cons c (stripL cs)]
      simp [ih, h]

/-- **Stripping twice is stripping once.** -/
theorem strip_idempotent (s : String) : strip (strip s) = strip s := by
  unfold strip
  rw [String.toList_ofList, stripL_idempotent]

/-- **The prompt carries the three values in order**: the stripped intent, then the stripped done-when, then the files text, with fixed text between and after them. -/
theorem prompt_contains (intent doneWhen : String) (files : Option String) :
    ∃ p1 p2 p3 : String, prompt intent doneWhen files = strip intent ++ p1 ++ strip doneWhen ++ p2 ++ filesText files ++ p3 := by
  exact ⟨"\n\nDone when: ", "\nFiles: ", "\n\n" ++ trailer, by simp [prompt, String.append_assoc]⟩

/-- **The prompt ends with the fixed trailer.** -/
theorem prompt_trailer (intent doneWhen : String) (files : Option String) :
    ∃ p : String, prompt intent doneWhen files = p ++ trailer :=
  ⟨strip intent ++ "\n\nDone when: " ++ strip doneWhen ++ "\nFiles: " ++ filesText files ++ "\n\n", by simp [prompt]⟩

/-- **No list means `discover`.** -/
theorem files_none_is_discover (intent doneWhen : String) :
    filesText none = "discover" ∧ prompt intent doneWhen none = strip intent ++ "\n\nDone when: " ++ strip doneWhen ++ "\nFiles: " ++ "discover" ++ "\n\n" ++ trailer :=
  ⟨rfl, rfl⟩

/-! ## Non-vacuity of the prompt theorems -/

example : strip "a\n\n\n" = "a" := by decide +kernel
example : strip "a \n" = "a " := by decide +kernel
example : strip "\n\n" = "" := by decide +kernel
example : strip "a\nb\n" = "a\nb" := by decide +kernel
example : prompt "i\n" "d" none = "i\n\nDone when: d\nFiles: discover\n\n" ++ trailer := by decide +kernel
example : prompt "i" "d\n" (some "") = "i\n\nDone when: d\nFiles: \n\n" ++ trailer := by decide +kernel
example : prompt "i" "d" (some "a,b\n") = "i\n\nDone when: d\nFiles: a,b\n\n" ++ trailer := by decide +kernel

/-! ## Picodollars -/

/-- Splits at the first dot: the characters before it and, when there is a dot, the characters after it. -/
def splitDot : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: cs => if c = '.' then ([], some cs) else ((c :: (splitDot cs).1), (splitDot cs).2)

/-- A non-empty run of ASCII digits. -/
def okDigits (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

/-- The number a digit run writes. -/
def val (l : List Char) : Nat := Nat.ofDigitChars 10 l 0

/-- The number of picodollars in one dollar. -/
def picoPerUsd : Nat := 1000000000000

/-- **The exact parse**: `A` or `A.B` (`A` non-empty digits, `B` 1 to 12 digits) as `A * 10^12 + B * 10^(12 - len B)` picodollars; anything else `none`. -/
def picoOfUsd (usd : String) : Option Nat :=
  match splitDot usd.toList with
  | (a, none) => if okDigits a then some (val a * picoPerUsd) else none
  | (a, some b) => if okDigits a && okDigits b && decide (b.length ≤ 12) then some (val a * picoPerUsd + val b * 10 ^ (12 - b.length)) else none

theorem splitDot_none (a : List Char) (h : '.' ∉ a) : splitDot a = (a, none) := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    have ht : '.' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp [splitDot, hc, ih ht]

theorem splitDot_some (a b : List Char) (h : '.' ∉ a) : splitDot (a ++ '.' :: b) = (a, some b) := by
  induction a with
  | nil => simp [splitDot]
  | cons c cs ih =>
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self)
    have ht : '.' ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    simp [splitDot, hc, ih ht]

theorem digits_no_dot (l : List Char) (h : ∀ c ∈ l, c.isDigit = true) : '.' ∉ l := by
  intro hm
  have := h '.' hm
  simp [Char.isDigit] at this

theorem okDigits_iff (l : List Char) : okDigits l = true ↔ l ≠ [] ∧ ∀ c ∈ l, c.isDigit = true := by
  cases l with
  | nil => simp [okDigits]
  | cons c cs => simp [okDigits, List.all_eq_true]

theorem val_of_toNat? (s : String) (hne : s ≠ "") (hd : ∀ c ∈ s.toList, c.isDigit = true) :
    s.toNat? = some (val s.toList) := by
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hd)]
  have : s.toList.filter (· != '_') = s.toList := by
    rw [List.filter_eq_self]
    intro c hc
    have := hd c hc
    have hne : c ≠ '_' := by
      intro e; subst e; simp [Char.isDigit] at this
    simpa using hne
  rw [this]; rfl

theorem toList_ne_nil (s : String) (h : s ≠ "") : s.toList ≠ [] := by
  intro e; apply h; rw [← String.ofList_toList (s := s), e]

/-- **A whole number of dollars**: a non-empty string of digits `d` (no dot) is `d.toNat? * 10^12` picodollars. -/
theorem picoOfUsd_integer (d : String) (hne : d ≠ "") (hd : ∀ c ∈ d.toList, c.isDigit = true) :
    ∃ n, d.toNat? = some n ∧ picoOfUsd d = some (n * 10 ^ 12) := by
  refine ⟨val d.toList, val_of_toNat? d hne hd, ?_⟩
  have hok : okDigits d.toList = true := (okDigits_iff _).2 ⟨toList_ne_nil d hne, hd⟩
  unfold picoOfUsd
  rw [splitDot_none _ (digits_no_dot _ hd)]
  simp [hok, picoPerUsd]

/-- **A fraction**: `A.B` with `A` non-empty digits and `B` 1 to 12 digits is `A * 10^12 + B * 10^(12 - len B)` picodollars, exactly. -/
theorem picoOfUsd_frac (A B : String) (hA : A ≠ "") (hB : B ≠ "") (hAd : ∀ c ∈ A.toList, c.isDigit = true)
    (hBd : ∀ c ∈ B.toList, c.isDigit = true) (hlen : B.length ≤ 12) :
    ∃ a b, A.toNat? = some a ∧ B.toNat? = some b ∧ picoOfUsd (A ++ "." ++ B) = some (a * 10 ^ 12 + b * 10 ^ (12 - B.length)) := by
  refine ⟨val A.toList, val B.toList, val_of_toNat? A hA hAd, val_of_toNat? B hB hBd, ?_⟩
  have hoa : okDigits A.toList = true := (okDigits_iff _).2 ⟨toList_ne_nil A hA, hAd⟩
  have hob : okDigits B.toList = true := (okDigits_iff _).2 ⟨toList_ne_nil B hB, hBd⟩
  have hs : (A ++ "." ++ B).toList = A.toList ++ '.' :: B.toList := by simp
  unfold picoOfUsd
  rw [hs, splitDot_some _ _ (digits_no_dot _ hAd)]
  simp [hoa, hob, hlen, picoPerUsd, String.length_toList]

/-! ## Non-vacuity and the refusals -/

example : picoOfUsd "2" = some 2000000000000 := by decide +kernel
example : picoOfUsd "0" = some 0 := by decide +kernel
example : picoOfUsd "0.5" = some 500000000000 := by decide +kernel
example : picoOfUsd "0.35" = some 350000000000 := by decide +kernel
example : picoOfUsd "4.35" = some 4350000000000 := by decide +kernel
example : picoOfUsd "0.000000000001" = some 1 := by decide +kernel
example : picoOfUsd "123.0078125" = some 123007812500000 := by decide +kernel
example : picoOfUsd "" = none := by decide +kernel
example : picoOfUsd "abc" = none := by decide +kernel
example : picoOfUsd "1.2.3" = none := by decide +kernel
example : picoOfUsd "1." = none := by decide +kernel
example : picoOfUsd ".5" = none := by decide +kernel
example : picoOfUsd "-1" = none := by decide +kernel
example : picoOfUsd "1e3" = none := by decide +kernel
example : picoOfUsd "0.0000000000001" = none := by decide
example : ∃ n, "12".toNat? = some n ∧ picoOfUsd "12" = some (n * 10 ^ 12) :=
  picoOfUsd_integer "12" (by decide) (by decide)
example : ∃ a b, "3".toNat? = some a ∧ "25".toNat? = some b ∧ picoOfUsd ("3" ++ "." ++ "25") = some (a * 10 ^ 12 + b * 10 ^ (12 - "25".length)) :=
  picoOfUsd_frac "3" "25" (by decide) (by decide) (by decide) (by decide) (by decide)

end LungSpec.WorkPrompt
