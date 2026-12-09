module

/-! # LungSpec.TurnMeter: pure cache-coherent per-turn self-awareness `[meter]` formatter

UNWIRED specification (branch by abstraction, decision 0081): formats a compact single-line
per-turn self-awareness meter injected into the **ephemeral tail** of each model request (never
into the append-only context history, so the prompt cache prefix stays byte-for-byte intact,
decision 0002).

Displayed fields:
* `turn` — current turn number (1-based or caller-supplied `Nat`)
* `ctx%` — current context utilization percentage (`ctxTokens * 100 / ctxWindow`, clamped to 100, `0` when `ctxWindow = 0`)
* `cached%` — previous call's prompt cache hit percentage (`cachedTokens * 100 / promptTokens`, clamped to 100, `0` when `promptTokens = 0`)
* `spend/fuse` — exact dollar spend vs. hard fuse (`picoToDecimal spentPico` / `picoToDecimal fusePico`, matching `LungSpec.Money.toDecimal`, or `"unconfigured"` when unconfigured)
* `elapsed` — elapsed wall time since run start, formatted deterministically from milliseconds (`<N>s`, `<M>m<SS>s`, or `<H>h<MM>m<SS>s`)

Pure: no I/O, no clock read, no float, no heuristic, no hardcoded cap.

Proved properties (each conditional theorem paired with a concrete non-vacuity witness):
* `meterLine_single_line`: `formatMeter m` never contains a newline (`'\n'`) or carriage return (`'\r'`).
* `meterLine_prefix`: `formatMeter m` always starts with `"[meter] "`.
* `meterLine_deterministic`: equal `MeterInput` values produce identical `[meter]` lines.
* `pct_le_100`: `pct num den ≤ 100` for all `num den : Nat`.
* `pct_zero_den`: `pct num 0 = 0` for all `num : Nat`.
* `pct_mono`: `num₁ ≤ num₂ → pct num₁ den ≤ pct num₂ den`.
* `formatSpend_unconfigured`: when both `spentPico = none` and `fusePico = none`, `formatSpend` renders `"unconfigured"`.
* `formatSpend_no_fuse`: when `fusePico = none` and `spentPico = some s`, `formatSpend` renders `"$" ++ picoToDecimal s` without a `"/"` fuse suffix.
* `formatElapsed_zero`: `formatElapsed 0 = "0s"`.
* `cachePrefix_preserved`: appending the ephemeral meter tail to a rendered message list leaves every prefix message byte-for-byte unchanged (`List.isPrefixOf`).
-/

@[expose] public section

namespace LungSpec.TurnMeter

/-- Pure typed inputs for the per-turn `[meter]` self-awareness line. -/
structure MeterInput where
  /-- Current turn number (e.g. 1, 2, ...). -/
  turn : Nat
  /-- Current context token estimate. -/
  ctxTokens : Nat
  /-- Context window size in tokens (`0` fails closed to `0%`). -/
  ctxWindow : Nat
  /-- Prompt tokens reported by the previous call (`0` on turn 1). -/
  promptTokens : Nat
  /-- Cached prompt tokens reported by the previous call. -/
  cachedTokens : Nat
  /-- Cumulative spend in picodollars (`none` when spend accounting is off). -/
  spentPico : Option Nat
  /-- Hard fuse ceiling in picodollars (`none` when no fuse is configured). -/
  fusePico : Option Nat
  /-- Elapsed wall time in milliseconds since run start. -/
  elapsedMs : Nat
  deriving DecidableEq, Repr

/-- Number of picodollars in one USD (`10 ^ 12`), matching `LungSpec.Money.picoPerDollar`. -/
def picoPerDollar : Nat := 1000000000000

/-- Kernel-reducible decimal digit list for `Nat` (base 10). -/
def natDigitsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, n + 1, acc =>
    let q := (n + 1) / 10
    let r := (n + 1) % 10
    let c := if r = 0 then '0' else if r = 1 then '1' else if r = 2 then '2' else if r = 3 then '3' else if r = 4 then '4' else if r = 5 then '5' else if r = 6 then '6' else if r = 7 then '7' else if r = 8 then '8' else '9'
    if q = 0 then c :: acc else natDigitsAux fuel q (c :: acc)

/-- Decimal representation of a natural number (kernel-reducible, no opaque primitives). -/
def natDec (n : Nat) : String :=
  if n = 0 then "0" else String.ofList (natDigitsAux (n + 1) n [])

def padLeft (w n : Nat) : String :=
  let s := natDec n
  if s.length < w then String.ofList (List.replicate (w - s.length) '0') ++ s else s

/-- Exact decimal dollar formatter for picodollars (trailing fractional zeros trimmed),
    matching `LungSpec.Money.toDecimal`. -/
def picoToDecimal (p : Nat) : String :=
  let d := p / picoPerDollar
  let f := p % picoPerDollar
  if f = 0 then natDec d
  else
    let s := (padLeft 12 f).toList.reverse.dropWhile (· = '0')
    natDec d ++ "." ++ String.ofList s.reverse

/-- Whole percentage `min num den * 100 / den`, returning `0` when `den = 0` and never exceeding `100`. -/
def pct (num den : Nat) : Nat :=
  if den = 0 then 0 else min num den * 100 / den

/-- Format `spentPico` and optional `fusePico` using exact decimal dollars (`picoToDecimal`). -/
def formatSpend (spentPico fusePico : Option Nat) : String :=
  match spentPico, fusePico with
  | some s, some f => "$" ++ picoToDecimal s ++ "/$" ++ picoToDecimal f
  | some s, none => "$" ++ picoToDecimal s
  | none, some f => "-/$" ++ picoToDecimal f
  | none, none => "unconfigured"

def twoDigits (n : Nat) : String :=
  if n < 10 then "0" ++ natDec n else natDec n

/-- Format elapsed milliseconds into a compact human-readable duration (`0s`, `42s`, `3m05s`, `1h02m09s`). -/
def formatElapsed (elapsedMs : Nat) : String :=
  let totalS := elapsedMs / 1000
  let s := totalS % 60
  let m := (totalS / 60) % 60
  let h := totalS / 3600
  if h > 0 then natDec h ++ "h" ++ twoDigits m ++ "m" ++ twoDigits s ++ "s"
  else if m > 0 then natDec m ++ "m" ++ twoDigits s ++ "s"
  else natDec s ++ "s"

/-- Format the single-line `[meter]` self-awareness tail from `MeterInput`. -/
def formatMeter (m : MeterInput) : String :=
  let ctxPct := pct m.ctxTokens m.ctxWindow
  let cachedPct := pct m.cachedTokens m.promptTokens
  "[meter] turn " ++ natDec m.turn ++
    " | ctx " ++ natDec ctxPct ++ "%" ++
    " | cached " ++ natDec cachedPct ++ "%" ++
    " | spend " ++ formatSpend m.spentPico m.fusePico ++
    " | elapsed " ++ formatElapsed m.elapsedMs

/-- Append the ephemeral `[meter]` tail to a message list without modifying any existing prefix message.
    Because it is never pushed into the persistent context history, the cached prefix remains byte-identical. -/
def attachEphemeralTail {α : Type} (prefixMsgs : List α) (mkTail : String → α) (m : MeterInput) : List α :=
  prefixMsgs ++ [mkTail (formatMeter m)]

/-! ## Proved properties -/

/-- `pct` returns `0` when the denominator is `0`. -/
theorem pct_zero_den (num : Nat) : pct num 0 = 0 := by
  simp [pct]

/-- `pct` never exceeds `100` for any numerator and denominator. -/
theorem pct_le_100 (num den : Nat) : pct num den ≤ 100 := by
  unfold pct
  split
  · omega
  · rename_i hne
    have hpos : 0 < den := Nat.pos_of_ne_zero hne
    have hmin : min num den ≤ den := Nat.min_le_right num den
    have hmul : min num den * 100 ≤ den * 100 := Nat.mul_le_mul_right 100 hmin
    exact (Nat.div_le_iff_le_mul_add_pred hpos).2 (by omega)

/-- `pct` is monotone in the numerator. -/
theorem pct_mono {num₁ num₂ : Nat} (den : Nat) (h : num₁ ≤ num₂) :
    pct num₁ den ≤ pct num₂ den := by
  unfold pct
  split
  · exact Nat.le_refl 0
  · apply Nat.div_le_div_right
    apply Nat.mul_le_mul_right
    omega

/-- `formatElapsed 0` is `"0s"`. -/
theorem formatElapsed_zero : formatElapsed 0 = "0s" := by
  decide +kernel

/-- `formatSpend` with `spentPico = none` and `fusePico = none` renders `"unconfigured"`. -/
theorem formatSpend_unconfigured : formatSpend none none = "unconfigured" := rfl

/-- `formatSpend` with `spentPico = some s` and `fusePico = none` renders `"$" ++ picoToDecimal s`. -/
theorem formatSpend_no_fuse (s : Nat) : formatSpend (some s) none = "$" ++ picoToDecimal s := rfl

/-- `formatMeter` is deterministic: equal inputs yield equal strings. -/
theorem meterLine_deterministic (m₁ m₂ : MeterInput) (h : m₁ = m₂) :
    formatMeter m₁ = formatMeter m₂ := by
  rw [h]

private theorem string_startsWith_prefix (p s : String) :
    (p ++ s).startsWith p = true := by
  simp

/-- `formatMeter` always starts with `"[meter] "`. -/
theorem meterLine_prefix (m : MeterInput) :
    (formatMeter m).startsWith "[meter] " = true := by
  unfold formatMeter
  dsimp only
  have h : ("[meter] turn " ++ natDec m.turn ++
      " | ctx " ++ natDec (pct m.ctxTokens m.ctxWindow) ++ "%" ++
      " | cached " ++ natDec (pct m.cachedTokens m.promptTokens) ++ "%" ++
      " | spend " ++ formatSpend m.spentPico m.fusePico ++
      " | elapsed " ++ formatElapsed m.elapsedMs) =
      "[meter] " ++ ("turn " ++ natDec m.turn ++
      " | ctx " ++ natDec (pct m.ctxTokens m.ctxWindow) ++ "%" ++
      " | cached " ++ natDec (pct m.cachedTokens m.promptTokens) ++ "%" ++
      " | spend " ++ formatSpend m.spentPico m.fusePico ++
      " | elapsed " ++ formatElapsed m.elapsedMs) := by
    rw [show "[meter] turn " = "[meter] " ++ "turn " from rfl]
    simp only [String.append_assoc]
  rw [h]
  exact string_startsWith_prefix "[meter] " _

private theorem natDigitsAux_no_nl :
    ∀ (fuel n : Nat) (acc : List Char),
      (∀ c ∈ acc, c ≠ '\n' ∧ c ≠ '\r') →
      ∀ c ∈ natDigitsAux fuel n acc, c ≠ '\n' ∧ c ≠ '\r'
  | 0, _, _, hacc, c, hc => hacc c hc
  | _ + 1, 0, _, hacc, c, hc => hacc c hc
  | fuel + 1, n + 1, acc, hacc, c, hc => by
    simp only [natDigitsAux] at hc
    let c0 := if (n + 1) % 10 = 0 then '0' else if (n + 1) % 10 = 1 then '1' else if (n + 1) % 10 = 2 then '2' else if (n + 1) % 10 = 3 then '3' else if (n + 1) % 10 = 4 then '4' else if (n + 1) % 10 = 5 then '5' else if (n + 1) % 10 = 6 then '6' else if (n + 1) % 10 = 7 then '7' else if (n + 1) % 10 = 8 then '8' else '9'
    have hdig : c0 ≠ '\n' ∧ c0 ≠ '\r' := by
      dsimp only [c0]
      repeat' split
      all_goals decide +kernel
    have hacc' : ∀ x ∈ c0 :: acc, x ≠ '\n' ∧ x ≠ '\r' := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hdig
      · exact hacc x hx
    split at hc
    · exact hacc' c hc
    · exact natDigitsAux_no_nl fuel ((n + 1) / 10) _ hacc' c hc

private theorem natDec_no_nl (n : Nat) :
    '\n' ∉ (natDec n).toList ∧ '\r' ∉ (natDec n).toList := by
  unfold natDec
  split
  · decide +kernel
  · simp only [String.toList_ofList]
    have h := natDigitsAux_no_nl (n + 1) n [] (fun _ hc => by simp at hc)
    exact ⟨fun hn => (h '\n' hn).1 rfl, fun hr => (h '\r' hr).2 rfl⟩

private theorem padLeft_no_nl (w n : Nat) :
    '\n' ∉ (padLeft w n).toList ∧ '\r' ∉ (padLeft w n).toList := by
  unfold padLeft
  dsimp only
  split
  · have hrep : ∀ c ∈ List.replicate (w - (natDec n).length) '0', c ≠ '\n' ∧ c ≠ '\r' := by
      intro c hc
      rw [List.mem_replicate] at hc
      rw [hc.2]
      decide +kernel
    have hsn := natDec_no_nl n
    simp only [String.toList_append, String.toList_ofList, List.mem_append]
    exact ⟨fun h => h.elim (fun h1 => (hrep '\n' h1).1 rfl) hsn.1,
           fun h => h.elim (fun h1 => (hrep '\r' h1).2 rfl) hsn.2⟩
  · exact natDec_no_nl n

private theorem mem_dropWhile_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ xs.dropWhile p → x ∈ xs
  | [], _, h => by simp at h
  | a :: as, x, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem a (mem_dropWhile_mem p as x h)
    · exact h

private theorem picoToDecimal_no_nl (p : Nat) :
    '\n' ∉ (picoToDecimal p).toList ∧ '\r' ∉ (picoToDecimal p).toList := by
  unfold picoToDecimal
  dsimp only
  split
  · exact natDec_no_nl _
  · have hpad := padLeft_no_nl 12 (p % picoPerDollar)
    have hdrop : ∀ c ∈ ((padLeft 12 (p % picoPerDollar)).toList.reverse.dropWhile (· = '0')).reverse,
        c ≠ '\n' ∧ c ≠ '\r' := by
      intro c hc
      rw [List.mem_reverse] at hc
      have hc' := mem_dropWhile_mem _ _ _ hc
      rw [List.mem_reverse] at hc'
      exact ⟨fun he => hpad.1 (he ▸ hc'), fun he => hpad.2 (he ▸ hc')⟩
    have hd := natDec_no_nl (p / picoPerDollar)
    simp only [String.toList_append, String.toList_ofList, List.mem_append]
    refine ⟨?_, ?_⟩
    · intro h
      rcases h with (h | h) | h
      · exact hd.1 h
      · exact absurd h (by decide +kernel)
      · exact absurd rfl (hdrop '\n' h).1
    · intro h
      rcases h with (h | h) | h
      · exact hd.2 h
      · exact absurd h (by decide +kernel)
      · exact absurd rfl (hdrop '\r' h).2

private theorem formatSpend_no_nl (s f : Option Nat) :
    '\n' ∉ (formatSpend s f).toList ∧ '\r' ∉ (formatSpend s f).toList := by
  cases s <;> cases f <;> simp only [formatSpend]
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · rename_i f
    have hf := picoToDecimal_no_nl f
    simp only [String.toList_append, List.mem_append]
    exact ⟨fun h => h.elim (by decide +kernel) hf.1, fun h => h.elim (by decide +kernel) hf.2⟩
  · rename_i s
    have hs := picoToDecimal_no_nl s
    simp only [String.toList_append, List.mem_append]
    exact ⟨fun h => h.elim (by decide +kernel) hs.1, fun h => h.elim (by decide +kernel) hs.2⟩
  · rename_i s f
    have hs := picoToDecimal_no_nl s
    have hf := picoToDecimal_no_nl f
    simp only [String.toList_append, List.mem_append]
    constructor
    · intro h
      rcases h with ((h | h) | h) | h
      · exact (by decide +kernel : '\n' ∉ ("$" : String).toList) h
      · exact hs.1 h
      · exact (by decide +kernel : '\n' ∉ ("/$" : String).toList) h
      · exact hf.1 h
    · intro h
      rcases h with ((h | h) | h) | h
      · exact (by decide +kernel : '\r' ∉ ("$" : String).toList) h
      · exact hs.2 h
      · exact (by decide +kernel : '\r' ∉ ("/$" : String).toList) h
      · exact hf.2 h

private theorem twoDigits_no_nl (n : Nat) :
    '\n' ∉ (twoDigits n).toList ∧ '\r' ∉ (twoDigits n).toList := by
  unfold twoDigits
  split
  · have hn := natDec_no_nl n
    simp only [String.toList_append, List.mem_append]
    exact ⟨fun h => h.elim (by decide +kernel) hn.1, fun h => h.elim (by decide +kernel) hn.2⟩
  · exact natDec_no_nl n

private theorem formatElapsed_no_nl (ms : Nat) :
    '\n' ∉ (formatElapsed ms).toList ∧ '\r' ∉ (formatElapsed ms).toList := by
  unfold formatElapsed
  dsimp only
  split
  · have hh := natDec_no_nl (ms / 1000 / 3600)
    have hm := twoDigits_no_nl ((ms / 1000 / 60) % 60)
    have hs := twoDigits_no_nl ((ms / 1000) % 60)
    simp only [String.toList_append, List.mem_append]
    constructor
    · intro h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hh.1 h
      · exact (by decide +kernel : '\n' ∉ ("h" : String).toList) h
      · exact hm.1 h
      · exact (by decide +kernel : '\n' ∉ ("m" : String).toList) h
      · exact hs.1 h
      · exact (by decide +kernel : '\n' ∉ ("s" : String).toList) h
    · intro h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hh.2 h
      · exact (by decide +kernel : '\r' ∉ ("h" : String).toList) h
      · exact hm.2 h
      · exact (by decide +kernel : '\r' ∉ ("m" : String).toList) h
      · exact hs.2 h
      · exact (by decide +kernel : '\r' ∉ ("s" : String).toList) h
  · split
    · have hm := natDec_no_nl ((ms / 1000 / 60) % 60)
      have hs := twoDigits_no_nl ((ms / 1000) % 60)
      simp only [String.toList_append, List.mem_append]
      constructor
      · intro h
        rcases h with ((h | h) | h) | h
        · exact hm.1 h
        · exact (by decide +kernel : '\n' ∉ ("m" : String).toList) h
        · exact hs.1 h
        · exact (by decide +kernel : '\n' ∉ ("s" : String).toList) h
      · intro h
        rcases h with ((h | h) | h) | h
        · exact hm.2 h
        · exact (by decide +kernel : '\r' ∉ ("m" : String).toList) h
        · exact hs.2 h
        · exact (by decide +kernel : '\r' ∉ ("s" : String).toList) h
    · have hs := natDec_no_nl ((ms / 1000) % 60)
      simp only [String.toList_append, List.mem_append]
      exact ⟨fun h => h.elim hs.1 (by decide +kernel), fun h => h.elim hs.2 (by decide +kernel)⟩

/-- `formatMeter` always produces a single line (no `'\n'` or `'\r'`). -/
theorem meterLine_single_line (m : MeterInput) :
    '\n' ∉ (formatMeter m).toList ∧ '\r' ∉ (formatMeter m).toList := by
  unfold formatMeter
  dsimp only
  have ht := natDec_no_nl m.turn
  have hc := natDec_no_nl (pct m.ctxTokens m.ctxWindow)
  have hca := natDec_no_nl (pct m.cachedTokens m.promptTokens)
  have hsp := formatSpend_no_nl m.spentPico m.fusePico
  have hel := formatElapsed_no_nl m.elapsedMs
  simp only [String.toList_append, List.mem_append]
  constructor
  · intro h
    rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact (by decide +kernel : '\n' ∉ ("[meter] turn " : String).toList) h
    · exact ht.1 h
    · exact (by decide +kernel : '\n' ∉ (" | ctx " : String).toList) h
    · exact hc.1 h
    · exact (by decide +kernel : '\n' ∉ ("%" : String).toList) h
    · exact (by decide +kernel : '\n' ∉ (" | cached " : String).toList) h
    · exact hca.1 h
    · exact (by decide +kernel : '\n' ∉ ("%" : String).toList) h
    · exact (by decide +kernel : '\n' ∉ (" | spend " : String).toList) h
    · exact hsp.1 h
    · exact (by decide +kernel : '\n' ∉ (" | elapsed " : String).toList) h
    · exact hel.1 h
  · intro h
    rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact (by decide +kernel : '\r' ∉ ("[meter] turn " : String).toList) h
    · exact ht.2 h
    · exact (by decide +kernel : '\r' ∉ (" | ctx " : String).toList) h
    · exact hc.2 h
    · exact (by decide +kernel : '\r' ∉ ("%" : String).toList) h
    · exact (by decide +kernel : '\r' ∉ (" | cached " : String).toList) h
    · exact hca.2 h
    · exact (by decide +kernel : '\r' ∉ ("%" : String).toList) h
    · exact (by decide +kernel : '\r' ∉ (" | spend " : String).toList) h
    · exact hsp.2 h
    · exact (by decide +kernel : '\r' ∉ (" | elapsed " : String).toList) h
    · exact hel.2 h

private theorem list_isPrefixOf_append_right {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l rest : List α), l.isPrefixOf (l ++ rest) = true
  | [], _ => rfl
  | a :: as, rest => by simp [list_isPrefixOf_append_right as rest]

/-- Cache-coherence preservation: attaching the ephemeral `[meter]` tail preserves the entire
    existing `prefixMsgs` list as a strict prefix, never mutating or inserting into the prefix. -/
theorem cachePrefix_preserved {α : Type} [BEq α] [LawfulBEq α]
    (prefixMsgs : List α) (mkTail : String → α) (m : MeterInput) :
    prefixMsgs.isPrefixOf (attachEphemeralTail prefixMsgs mkTail m) = true := by
  unfold attachEphemeralTail
  exact list_isPrefixOf_append_right prefixMsgs [mkTail (formatMeter m)]

/-! ## Non-vacuity witnesses -/

/-- Witness: normal mid-run turn with active cache hit, spend/fuse, and elapsed minutes+seconds. -/
theorem witness_normal_turn :
    let m : MeterInput :=
      { turn := 4
        ctxTokens := 32000
        ctxWindow := 128000
        promptTokens := 20000
        cachedTokens := 15000
        spentPico := some 1500000000000
        fusePico := some 5000000000000
        elapsedMs := 125000 }
    formatMeter m = "[meter] turn 4 | ctx 25% | cached 75% | spend $1.5/$5 | elapsed 2m05s" ∧
    (formatMeter m).startsWith "[meter] " = true ∧
    '\n' ∉ (formatMeter m).toList := by
  refine ⟨by decide +kernel, meterLine_prefix _, (meterLine_single_line _).1⟩

/-- Witness: `pct_zero_den`, `pct_le_100`, and `pct_mono` hypotheses are satisfiable and yield expected bounds. -/
theorem witness_pct_properties :
    pct 500 0 = 0 ∧
    pct 250 100 = 100 ∧
    pct 250 100 ≤ 100 ∧
    (20 : Nat) ≤ 50 ∧
    pct 20 100 ≤ pct 50 100 := by
  refine ⟨pct_zero_den 500, by decide +kernel, pct_le_100 250 100, by decide +kernel, pct_mono 100 (by decide +kernel)⟩

/-- Witness: `formatSpend_unconfigured` and `formatSpend_no_fuse` on concrete inputs. -/
theorem witness_spend_modes :
    formatSpend none none = "unconfigured" ∧
    formatSpend (some 500000000000) none = "$0.5" ∧
    formatElapsed 3661000 = "1h01m01s" := by
  decide +kernel

/-- Witness: `cachePrefix_preserved` on a concrete message prefix list. -/
theorem witness_cache_prefix_preserved :
    let pfx := ["sys", "user:task", "assistant:call"]
    let m : MeterInput :=
      { turn := 1, ctxTokens := 1000, ctxWindow := 10000, promptTokens := 0, cachedTokens := 0,
        spentPico := none, fusePico := none, elapsedMs := 0 }
    pfx.isPrefixOf (attachEphemeralTail pfx id m) = true ∧
    attachEphemeralTail pfx id m =
      ["sys", "user:task", "assistant:call", "[meter] turn 1 | ctx 10% | cached 0% | spend unconfigured | elapsed 0s"] := by
  decide +kernel

end LungSpec.TurnMeter

end
