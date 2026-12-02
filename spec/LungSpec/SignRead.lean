import LungSpec.RoleGuard
/-! # LungSpec.SignRead: pure journal signing path and key-hex helpers (decision 0043, 0047)

`Lung.Sign` reads `LUNG_HOME` / `HOME`, generates 32 random bytes on first use, writes the key file mode `0600`,
and resolves the verification key from `<home>/journal.key` when present. What it decided is here, as total
functions of typed data:

* `keyFileName`: the key filename (`"journal.key"`).
* `keyPathOf`: the ambient key path from `LUNG_HOME` and `HOME` (`RoleGuard.lungHomeOf` ++ `"/" ++ keyFileName`).
* `keyPathFor`: `<home>/journal.key` when a run home is given, else `none`.
* `sigPath`: `<journal>.sig` for a journal path.
* `hexByte` / `hexOfBytes`: lowercase two-digit hex encoding for random key bytes (`hexOfBytes_length` proves
  each byte contributes 2 characters, so 32 bytes yield a 64-character hex key).

Proved, each beside a non-vacuity witness: `keyPathOf_lungHome`, `keyPathOf_home`, `keyPathOf_unset`,
`keyPathFor_none`, `keyPathFor_some`, `sigPath_eq`, `hexByte_length`, `hexByte_lt16`, `hexByte_ge16`,
`hexOfBytes_nil`, `hexOfBytes_cons`, `hexOfBytes_length`.

Not proved: that `Lung.Sign` passes these paths and formatted bytes to the filesystem and sets `0600` rights
(`scripts/test_journal_sig.sh` checks the binary at the process boundary). -/
namespace LungSpec.SignRead

/-- The filename of the journal HMAC key inside a lung home directory. -/
def keyFileName : String := "journal.key"

/-- The ambient journal key path from `LUNG_HOME` and `HOME` (`RoleGuard.lungHomeOf` + `/journal.key`). -/
def keyPathOf (lungHome homeEnv : Option String) : System.FilePath :=
  System.FilePath.mk (RoleGuard.lungHomeOf lungHome homeEnv) / keyFileName

/-- When a run home is given (`some h`), the run's own `<h>/journal.key`; otherwise `none`. -/
def keyPathFor : Option String → Option System.FilePath
  | none => none
  | some h => some (System.FilePath.mk h / keyFileName)

/-- The detached signature path for a journal path. -/
def sigPath (journal : String) : String := journal ++ ".sig"

/-- Lowercase two-hex-digit encoding of a single byte. -/
def hexByte (b : UInt8) : String :=
  (if b.toNat < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat)

/-- Lowercase hex encoding of a byte list (2 characters per byte). -/
def hexOfBytes (bytes : List UInt8) : String :=
  String.join (bytes.map hexByte)

theorem keyPathOf_lungHome (h : String) (homeEnv : Option String) :
    keyPathOf (some h) homeEnv = System.FilePath.mk h / keyFileName := rfl

theorem keyPathOf_home (h : String) :
    keyPathOf none (some h) = System.FilePath.mk (h ++ "/.lung") / keyFileName := rfl

theorem keyPathOf_unset :
    keyPathOf none none = System.FilePath.mk "./.lung" / keyFileName := rfl

example : keyPathOf (some "/l") (some "/h") = System.FilePath.mk "/l" / "journal.key" := rfl
example : keyPathOf none (some "/h") = System.FilePath.mk "/h/.lung" / "journal.key" := rfl

theorem keyPathFor_none : keyPathFor none = none := rfl

theorem keyPathFor_some (h : String) :
    keyPathFor (some h) = some (System.FilePath.mk h / keyFileName) := rfl

example : keyPathFor none = none ∧ keyPathFor (some "/tmp/h") = some (System.FilePath.mk "/tmp/h" / "journal.key") :=
  ⟨rfl, rfl⟩

theorem sigPath_eq (journal : String) : sigPath journal = journal ++ ".sig" := rfl

example : sigPath "/tmp/a.j" = "/tmp/a.j.sig" := rfl

private theorem toDigits16_length_eq_one {n : Nat} (h : n < 16) : (Nat.toDigits 16 n).length = 1 := by
  have hc : Nat.toDigitsCore 16 (n + 1) n [] = [Nat.digitChar n] := by
    simp [Nat.toDigitsCore, h, Nat.mod_eq_of_lt h]
  simp [Nat.toDigits, hc]

private theorem toDigits16_length_eq_two {n : Nat} (hlo : 16 ≤ n) (hhi : n < 256) :
    (Nat.toDigits 16 n).length = 2 := by
  have hd_lt : n / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have hnot16 : ¬ n < 16 := by omega
  have hc1 : Nat.toDigitsCore 16 (n + 1) n [] =
      Nat.toDigitsCore 16 n (n / 16) [Nat.digitChar (n % 16)] := by
    simp [Nat.toDigitsCore, hnot16]
  have hc2 : Nat.toDigitsCore 16 n (n / 16) [Nat.digitChar (n % 16)] =
      [Nat.digitChar (n / 16), Nat.digitChar (n % 16)] := by
    obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hf]
    have hd_lt' : (f + 1) / 16 < 16 := by omega
    simp [Nat.toDigitsCore, hd_lt', Nat.mod_eq_of_lt hd_lt']
  have hc : Nat.toDigits 16 n = [Nat.digitChar (n / 16), Nat.digitChar (n % 16)] := by
    unfold Nat.toDigits
    rw [hc1, hc2]
  simp [hc]

theorem hexByte_lt16 (b : UInt8) (h : b.toNat < 16) :
    hexByte b = "0" ++ String.ofList (Nat.toDigits 16 b.toNat) := by
  simp [hexByte, h]

theorem hexByte_ge16 (b : UInt8) (h : 16 ≤ b.toNat) :
    hexByte b = String.ofList (Nat.toDigits 16 b.toNat) := by
  have hnot : ¬ b.toNat < 16 := by omega
  simp [hexByte, hnot]

theorem hexByte_length (b : UInt8) : (hexByte b).length = 2 := by
  by_cases h : b.toNat < 16
  · rw [hexByte_lt16 b h]
    simp [String.length_append, String.length_ofList, toDigits16_length_eq_one h]
    decide
  · have hge : 16 ≤ b.toNat := by omega
    have hlt : b.toNat < 256 := b.toNat_lt
    rw [hexByte_ge16 b hge]
    simp [String.length_ofList, toDigits16_length_eq_two hge hlt]

example : hexByte 0 = "00" ∧ hexByte 15 = "0f" ∧ hexByte 16 = "10" ∧ hexByte 255 = "ff" := by
  decide

theorem hexOfBytes_nil : hexOfBytes [] = "" := rfl

private theorem foldl_append_init (init : String) (xs : List String) :
    xs.foldl (· ++ ·) init = init ++ xs.foldl (· ++ ·) "" := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, String.empty_append]
    rw [ih (init ++ x), ih x, String.append_assoc]

theorem hexOfBytes_cons (b : UInt8) (bs : List UInt8) :
    hexOfBytes (b :: bs) = hexByte b ++ hexOfBytes bs := by
  simp only [hexOfBytes, List.map_cons, String.join, List.foldl_cons, String.empty_append]
  exact foldl_append_init (hexByte b) (bs.map hexByte)

theorem hexOfBytes_length (bytes : List UInt8) : (hexOfBytes bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => simp [hexOfBytes_nil]
  | cons b bs ih =>
    rw [hexOfBytes_cons, String.length_append, hexByte_length, ih]
    simp [List.length_cons]
    omega

example : hexOfBytes [0, 10, 255] = "000aff" ∧ (hexOfBytes [0, 10, 255]).length = 6 := by
  decide

end LungSpec.SignRead
