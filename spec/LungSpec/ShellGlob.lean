/-! # LungSpec.ShellGlob: the shell's `case` pattern matching

What `case "$subject" in $pattern) ...` decides when the pattern is an UNQUOTED word: the shell's pattern matching, not file-name expansion. Two functions, so that each proof is short: `tokens` reads the pattern into tokens (total, by the pattern's
length) and `matchToks` matches tokens against the subject (by the pair of the two lengths). The parser tests characters with decidable equality (`if c = '*'`), never with literal `match` arms: a `split` over a `Char` literal replaces the
character by its case variable and loses the hypotheses (a Lean 4.35 gotcha).

`*` matches any string, INCLUDING the empty string, `/` and a leading `.`; `?` one character; `[...]` one character of a set (a leading `!` or `^` negates it; `a-z` is a range; a `]` that is FIRST in the set is a member; a `[` with no closing `]`
is a literal `[`); `\` quotes the next character (a trailing `\` is a literal backslash); every other character matches itself. NOT implemented: `[:alpha:]`, `[=x=]` and `[.x.]` classes: their characters are read as the plain members they would
be in a set without them, which is not what bash does for them (the suite does not use them). Ranges compare code points (the C locale). -/
namespace LungSpec.ShellGlob

inductive Member where
  | single (c : Char)
  | range (lo hi : Char)
  deriving DecidableEq, Repr

inductive Tok where
  | lit (c : Char)
  | any
  | star
  | cls (neg : Bool) (ms : List Member)
  deriving DecidableEq, Repr

def Member.has : Member → Char → Bool
  | .single d, c => c == d
  | .range lo hi, c => decide (lo.val ≤ c.val ∧ c.val ≤ hi.val)

/-- Read the members of a bracket expression up to its closing `]`. `first` is true until one member has been read: a `]` then is a member, not the end. `none` when there is no closing `]`. -/
def readMembers : Bool → List Char → Option (List Member × List Char)
  | _, [] => none
  | first, c :: rest =>
    if c = ']' ∧ first = false then some ([], rest)
    else
      match rest with
      | x :: d :: rest' =>
        if x = '-' ∧ d ≠ ']' then (readMembers false rest').map fun (ms, r) => (.range c d :: ms, r)
        else (readMembers false (x :: d :: rest')).map fun (ms, r) => (.single c :: ms, r)
      | [] => none
      | [x] => (readMembers false [x]).map fun (ms, r) => (.single c :: ms, r)
termination_by _ xs => xs.length

/-- **What is left after the closing `]` is strictly shorter than what was read**: the parser's termination. -/
theorem readMembers_shorter : ∀ (n : Nat) (f : Bool) (xs : List Char) (ms : List Member) (r : List Char),
    xs.length ≤ n → readMembers f xs = some (ms, r) → r.length < xs.length := by
  intro n
  induction n with
  | zero =>
    intro f xs ms r hl h
    cases xs with
    | nil => simp [readMembers] at h
    | cons c rest => simp at hl
  | succ n ih =>
    intro f xs ms r hl h
    cases xs with
    | nil => simp [readMembers] at h
    | cons c rest =>
      rw [readMembers.eq_def] at h
      by_cases hc : c = ']' ∧ f = false
      · simp [hc] at h
        obtain ⟨-, rfl⟩ := h; simp
      · simp [hc] at h
        cases rest with
        | nil => simp at h
        | cons x tl =>
          cases tl with
          | nil =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨ms', r'⟩, h', hr⟩ := h
            simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr
            have := ih false [x] ms' r' (by simp only [List.length_cons, List.length_nil] at hl ⊢; omega) h'
            simp only [List.length_cons, List.length_nil] at this ⊢; omega
          | cons d rest' =>
            by_cases hx : x = '-' ∧ d ≠ ']'
            · obtain ⟨h1, h2⟩ := hx
              simp [h1, h2, Option.map_eq_some_iff] at h
              obtain ⟨ms', h', -⟩ := h
              have := ih false rest' ms' r (by simp only [List.length_cons] at hl ⊢; omega) h'
              simp only [List.length_cons] at this ⊢; omega
            · simp [hx, Option.map_eq_some_iff] at h
              obtain ⟨ms', h', -⟩ := h
              have := ih false (x :: d :: rest') ms' r (by simp only [List.length_cons] at hl ⊢; omega) h'
              simp only [List.length_cons] at this ⊢; omega

/-- A leading `!` or `^` negates the set; what follows is the set's body. -/
def negOf : List Char → Bool × List Char
  | [] => (false, [])
  | x :: r => if x = '!' ∨ x = '^' then (true, r) else (false, x :: r)

theorem negOf_length (xs : List Char) : (negOf xs).2.length ≤ xs.length := by
  cases xs with
  | nil => simp [negOf]
  | cons x r => by_cases hx : x = '!' ∨ x = '^' <;> simp [negOf, hx]

/-- **The parser**: a pattern into tokens. Characters are tested with decidable equality. -/
def tokens : List Char → List Tok
  | [] => []
  | c :: rest =>
    if c = '*' then .star :: tokens rest
    else if c = '?' then .any :: tokens rest
    else if c = '\\' then
      (match rest with
       | [] => [.lit '\\']
       | d :: rest' => .lit d :: tokens rest')
    else if c = '[' then
      match _h : readMembers true (negOf rest).2 with
      | some (ms, after) => .cls (negOf rest).1 ms :: tokens after
      | none => .lit '[' :: tokens rest
    else .lit c :: tokens rest
termination_by p => p.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have h1 := readMembers_shorter _ true _ _ _ (Nat.le_refl _) _h
       have h2 := negOf_length rest
       omega)

def Tok.accepts : Tok → Char → Bool
  | .lit c, d => c == d
  | .any, _ => true
  | .star, _ => false
  | .cls neg ms, d => ms.any (fun m => m.has d) != neg

/-- **The matcher**: tokens against the subject. `star` matches any string; every other token consumes exactly one character. -/
def matchToks : List Tok → List Char → Bool
  | [], s => s.isEmpty
  | .star :: ts, s =>
      matchToks ts s || (match s with | [] => false | _ :: s' => matchToks (.star :: ts) s')
  | t :: ts, c :: s => t.accepts c && matchToks ts s
  | _ :: _, [] => false
termination_by ts s => (ts.length, s.length)

/-- What `case "$subject" in $pattern) ...` decides. -/
def globMatch (pattern subject : List Char) : Bool := matchToks (tokens pattern) subject

/-! ## The matcher -/

/-- **`*` alone matches every subject**: the empty string, strings with `/`, strings with a leading `.`. -/
theorem star_matches_every (s : List Char) : matchToks [.star] s = true := by
  induction s with
  | nil => simp [matchToks]
  | cons c s ih => rw [matchToks]; simp [matchToks, ih]

/-- **Literal tokens match exactly their own string**: nothing longer, nothing shorter, nothing different. -/
theorem lits_iff (cs s : List Char) : matchToks (cs.map Tok.lit) s = true ↔ s = cs := by
  induction cs generalizing s with
  | nil => simp [matchToks]
  | cons c cs ih =>
    cases s with
    | nil => simp [matchToks]
    | cons d s =>
      simp [matchToks, Tok.accepts, ih]
      intro _
      exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **`?` matches exactly the one-character subjects.** -/
theorem any_iff (s : List Char) : matchToks [.any] s = true ↔ s.length = 1 := by
  cases s with
  | nil => simp [matchToks]
  | cons c s => cases s <;> simp [matchToks, Tok.accepts]

/-- **Without a `*` every token consumes exactly one character**: a match has the subject's length equal to the number of tokens. -/
theorem no_star_length (ts : List Tok) (h : ∀ t ∈ ts, t ≠ .star) (s : List Char) (hm : matchToks ts s = true) : s.length = ts.length := by
  induction ts generalizing s with
  | nil => simp [matchToks] at hm; simp [hm]
  | cons t ts ih =>
    cases s with
    | nil =>
      cases t with
      | star => exact absurd rfl (h _ (by simp))
      | _ => simp [matchToks] at hm
    | cons c s =>
      have ht : t ≠ .star := h t (by simp)
      have hts : ∀ u ∈ ts, u ≠ .star := fun u hu => h u (by simp [hu])
      cases t with
      | star => exact absurd rfl ht
      | lit d => simp [matchToks, Tok.accepts] at hm; simp [ih hts s hm.2]
      | any => simp [matchToks, Tok.accepts] at hm; simp [ih hts s hm]
      | cls neg ms => simp [matchToks, Tok.accepts] at hm; simp [ih hts s hm.2]

/-- **A class and its negation partition the one-character subjects**: exactly one of them matches any given character. -/
theorem class_partition (ms : List Member) (c : Char) : matchToks [.cls true ms] [c] = !matchToks [.cls false ms] [c] := by
  simp [matchToks, Tok.accepts]

/-! ## The pattern -/

/-- A pattern with no special character is its own literal tokens. -/
theorem tokens_plain (cs : List Char) (h : ∀ c ∈ cs, c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '\\' ∧ c ≠ '[') : tokens cs = cs.map Tok.lit := by
  induction cs with
  | nil => simp [tokens]
  | cons c cs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h c (by simp)
    have hcs : ∀ d ∈ cs, d ≠ '*' ∧ d ≠ '?' ∧ d ≠ '\\' ∧ d ≠ '[' := fun d hd => h d (by simp [hd])
    rw [tokens.eq_def]
    simp [h1, h2, h3, h4, ih hcs]

/-- **A pattern with no special character matches exactly itself.** -/
theorem glob_plain_iff (cs s : List Char) (h : ∀ c ∈ cs, c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '\\' ∧ c ≠ '[') : globMatch cs s = true ↔ s = cs := by
  unfold globMatch; rw [tokens_plain cs h]; exact lits_iff cs s

theorem tokens_star : tokens ['*'] = [.star] := by simp [tokens]
theorem tokens_any : tokens ['?'] = [.any] := by simp [tokens]
theorem tokens_escaped_star : tokens ['\\', '*'] = [.lit '*'] := by simp [tokens]

/-- **The pattern `*` matches every subject.** -/
theorem glob_star (s : List Char) : globMatch ['*'] s = true := by unfold globMatch; rw [tokens_star]; exact star_matches_every s

/-- **The pattern `?` matches exactly the one-character subjects.** -/
theorem glob_any_iff (s : List Char) : globMatch ['?'] s = true ↔ s.length = 1 := by unfold globMatch; rw [tokens_any]; exact any_iff s

/-- **`\*` matches exactly the string `*`**: the backslash quotes it. -/
theorem glob_escaped_star_iff (s : List Char) : globMatch ['\\', '*'] s = true ↔ s = ['*'] := by
  unfold globMatch; rw [tokens_escaped_star]; exact lits_iff ['*'] s

/-! ## Witnesses: each hypothesis above can hold -/

section witnesses
-- one shared simp set for every witness: a witness that does not need all of it is not an error
set_option linter.unusedSimpArgs false

example : globMatch ['*'] "scripts/a.sh".toList = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch ['*'] [] = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch "ab".toList "ab".toList = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch "ab".toList "abc".toList = false := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch ['?'] ['x'] = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch ['?'] ['x', 'y'] = false := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch "a*b".toList "a/x/b".toList = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch ['\\', '*'] ['*'] = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch ['\\', '*'] ['x'] = false := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch "*.pub".toList "keys/a.pub".toList = true := by simp (config := { decide := true }) [globMatch, tokens, readMembers, negOf, matchToks, Tok.accepts, Member.has]
example : globMatch "a".toList "a".toList = true := (glob_plain_iff "a".toList "a".toList (by decide)).2 rfl

-- the bracket expressions at the token level: the matcher's class semantics (the parser's reading of `[...]` is checked against bash itself by the suite)
example : matchToks [.cls false [.single 'a', .single 'b']] ['b'] = true := by simp (config := { decide := true }) [matchToks, Tok.accepts, Member.has]
example : matchToks [.cls true [.single 'a', .single 'b']] ['b'] = false := by simp (config := { decide := true }) [matchToks, Tok.accepts, Member.has]
example : matchToks [.cls false [.range 'a' 'c']] ['b'] = true := by simp (config := { decide := true }) [matchToks, Tok.accepts, Member.has]
example : matchToks [.cls false [.range 'a' 'c']] ['z'] = false := by simp (config := { decide := true }) [matchToks, Tok.accepts, Member.has]
example : readMembers true ['a', 'b', ']'] = some ([.single 'a', .single 'b'], []) := by simp (config := { decide := true }) [readMembers.eq_def]
example : readMembers true [']', 'a', ']'] = some ([.single ']', .single 'a'], []) := by simp (config := { decide := true }) [readMembers.eq_def]
example : readMembers true ['a', '-', 'c', ']'] = some ([.range 'a' 'c'], []) := by simp (config := { decide := true }) [readMembers.eq_def]
example : readMembers true ['a'] = none := by simp (config := { decide := true }) [readMembers.eq_def]

end witnesses

end LungSpec.ShellGlob
