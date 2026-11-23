import Lean.Data.Json
import LungSpec.JsonRead
/-! # The journal's signature: what is signed, how it is read back and when a journal is accepted, as functions (glue F2a)

The hash chain makes an edit of *some* record detectable, but anyone who can write the file can rebuild a consistent chain or cut the journal back. So the chain head is signed after every append:
the `.sig` file holds `{index, head, mac}` with `mac = HMAC-SHA256(key, "index:head")`. `Lung.Sign.verify` read that file and decided whether the journal is accepted (1,266 expression nodes of
I/O code). Here it is a function of the signature file's text (if there is one), the chain and the key's mac; the handler reads the file, loads the key and throws what it is told.

* **What is signed is read back** (`sig_roundtrip`): the three fields of the file are the signature's.
* **No file, no signature** (`verdict_none`): a journal with no `.sig` is reported unsigned (refused by default in `JournalOpen.sigNote` unless `--no-sig` is passed).
* **A journal is accepted only if all four things hold** (`verdict_sound`, and the converse `verdict_signed`): the file reads (three fields, valid JSON), its mac is the key's mac of `index:head`, the journal has at
  least `index` records (it was not cut back below the signed point) and the chain's hash at `index` is the signed head (it was not rewritten). Otherwise it fails closed, each way with its own words
  (`verdict_unreadable`, `verdict_bad_mac`, `verdict_cut_back`, `verdict_rewritten`).
* **The unsigned tail is what follows the signed point** (`verdict_signed`): a crash between an append and the signature's update leaves records after `index`; they are reported, and accepted.

What is **not** proved: that HMAC-SHA256 is a MAC (the library's), that the key is secret (the file's mode, the jail), that the chain's hashes are the records' (`LungSpec.Journal`). `impl/Lung/SignCheck.lean` pins
the functions against the handler code they replaced. -/
namespace LungSpec.JournalSig
open Lean LungSpec
open LungSpec.Records (mkObj_get jreq_of)

structure Sig where
  index : Nat
  head  : String
  mac   : String
  deriving DecidableEq

/-- What the `.sig` file says. -/
def Sig.toJson (s : Sig) : Json := Json.mkObj [("index", s.index), ("head", s.head), ("mac", s.mac)]

/-- The text the key's mac is taken of. -/
def macInput (index : Nat) (head : String) : String := s!"{index}:{head}"

/-- The file's JSON as a signature: each of the three fields must be there. -/
def Sig.ofJson (j : Json) : Except String Sig :=
  match jreq j "index" with
  | none => .error "journal signature: no index"
  | some index =>
    match (j.getObjVal? "head").toOption.bind (·.getStr?.toOption) with
    | none => .error "journal signature: no head"
    | some head =>
      match (j.getObjVal? "mac").toOption.bind (·.getStr?.toOption) with
      | none => .error "journal signature: no mac"
      | some mac => .ok ⟨index, head, mac⟩

def Sig.ofText (text : String) : Except String Sig :=
  match Json.parse text with
  | .ok j => Sig.ofJson j
  | .error _ => .error "journal signature: unreadable"

noncomputable def Sig.keys : List String := ["index", "head", "mac"]

/-- **What is signed is read back.** -/
theorem sig_roundtrip (s : Sig) : Sig.ofJson s.toJson = .ok s := by
  have get : ∀ {k : String} {v : Json}, (k, v) ∈ [("index", (s.index : Json)), ("head", Json.str s.head), ("mac", Json.str s.mac)] →
      s.toJson.getObjVal? k = .ok v := fun hm => mkObj_get _ Sig.keys rfl (by decide) hm
  have h0 : s.toJson.getObjVal? "index" = .ok (s.index : Json) := get (by simp)
  have h1 : s.toJson.getObjVal? "head" = .ok (Json.str s.head) := get (by simp)
  have h2 : s.toJson.getObjVal? "mac" = .ok (Json.str s.mac) := get (by simp)
  simp [Sig.ofJson, jreq_of h0, h1, h2, Json.getStr?, Except.toOption, pure, Except.pure]

/-- The chain's hash after `index` records: the genesis before the first; `heads[i]` is the hash after record `i + 1`. -/
def chainAt (genesis : String) (heads : Array String) (index : Nat) : String :=
  if index == 0 then genesis else heads[index - 1]!

/-- What verification found: no signature (an older journal), or a valid one with the number of records after the signed point. -/
inductive Verdict
  | unsigned
  | signed (index unsignedTail : Nat)
  deriving DecidableEq

/-- The verdict as the host reads it: nothing for an unsigned journal, else the signed index and the records after it. -/
def Verdict.view : Verdict → Option (Nat × Nat)
  | .unsigned => none
  | .signed i k => some (i, k)

def macMsg : String := "journal signature: the mac does not match (wrong key, or the signature was edited)"
def cutMsg (have_ index : Nat) : String := s!"journal signature: the journal was cut back below its signed point ({have_} records, signed at {index})"
def rewrittenMsg (index : Nat) : String := s!"journal signature: the chain at record {index} is not the signed head (the journal was rewritten)"

/-- A journal's verdict. `hmac` is the key's mac (`hmac (macInput index head)`), `text` the signature file's text when there is a file, `heads` the chain. Fails closed. -/
def verdict (hmac : String → String) (genesis : String) (heads : Array String) : Option String → Except String Verdict
  | none => .ok .unsigned
  | some text =>
    match Sig.ofText text with
    | .error e => .error e
    | .ok s =>
      if hmac (macInput s.index s.head) != s.mac then .error macMsg
      else if heads.size < s.index then .error (cutMsg heads.size s.index)
      else if chainAt genesis heads s.index != s.head then .error (rewrittenMsg s.index)
      else .ok (.signed s.index (heads.size - s.index))

theorem verdict_none (h : String → String) (g : String) (hs : Array String) : verdict h g hs none = .ok .unsigned := rfl

theorem verdict_unreadable (h : String → String) (g : String) (hs : Array String) (t e : String) (he : Sig.ofText t = .error e) :
    verdict h g hs (some t) = .error e := by simp [verdict, he]

theorem verdict_bad_mac (h : String → String) (g : String) (hs : Array String) (t : String) (s : Sig) (hp : Sig.ofText t = .ok s)
    (hm : h (macInput s.index s.head) ≠ s.mac) : verdict h g hs (some t) = .error macMsg := by
  simp [verdict, hp, hm]

theorem verdict_cut_back (h : String → String) (g : String) (hs : Array String) (t : String) (s : Sig) (hp : Sig.ofText t = .ok s)
    (hm : h (macInput s.index s.head) = s.mac) (hc : hs.size < s.index) : verdict h g hs (some t) = .error (cutMsg hs.size s.index) := by
  simp [verdict, hp, hm, hc]

theorem verdict_rewritten (h : String → String) (g : String) (hs : Array String) (t : String) (s : Sig) (hp : Sig.ofText t = .ok s)
    (hm : h (macInput s.index s.head) = s.mac) (hc : s.index ≤ hs.size) (hr : chainAt g hs s.index ≠ s.head) :
    verdict h g hs (some t) = .error (rewrittenMsg s.index) := by
  have : ¬ hs.size < s.index := by omega
  simp [verdict, hp, hm, this, hr]

/-- **A valid signature is accepted, and the records after it are the unsigned tail.** -/
theorem verdict_signed (h : String → String) (g : String) (hs : Array String) (t : String) (s : Sig) (hp : Sig.ofText t = .ok s)
    (hm : h (macInput s.index s.head) = s.mac) (hc : s.index ≤ hs.size) (hr : chainAt g hs s.index = s.head) :
    verdict h g hs (some t) = .ok (.signed s.index (hs.size - s.index)) := by
  have : ¬ hs.size < s.index := by omega
  simp [verdict, hp, hm, this, hr]

/-- **Fail closed: a journal is accepted as signed only if the file reads, the mac is the key's, it was not cut back and the chain's hash at the signed index is the signed head.** -/
theorem verdict_sound (h : String → String) (g : String) (hs : Array String) (t : String) (i k : Nat) (hv : verdict h g hs (some t) = .ok (.signed i k)) :
    ∃ s, Sig.ofText t = .ok s ∧ h (macInput s.index s.head) = s.mac ∧ s.index ≤ hs.size ∧ chainAt g hs s.index = s.head ∧ i = s.index ∧ k = hs.size - s.index := by
  cases hp : Sig.ofText t with
  | error e => simp [verdict, hp] at hv
  | ok s =>
    refine ⟨s, rfl, ?_⟩
    simp only [verdict, hp] at hv
    split at hv
    · simp at hv
    · rename_i h1
      split at hv
      · simp at hv
      · rename_i h2
        split at hv
        · simp at hv
        · rename_i h3
          simp only [Except.ok.injEq, Verdict.signed.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          refine ⟨by simpa using h1, by omega, by simpa using h3, rfl, rfl⟩

/-- A verdict of unsigned is only ever given for a journal with no signature file. -/
theorem verdict_unsigned_only (h : String → String) (g : String) (hs : Array String) (o : Option String) (hv : verdict h g hs o = .ok .unsigned) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    cases hp : Sig.ofText t with
    | error e => simp [verdict, hp] at hv
    | ok s =>
      simp only [verdict, hp] at hv
      split at hv
      · simp at hv
      · split at hv
        · simp at hv
        · split at hv <;> simp at hv

end LungSpec.JournalSig
