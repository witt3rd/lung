module

public import LeanSse.Spec
public import LeanSse.Stream
public import LeanSse.Fast
public import LeanSse.Abi
import LeanSseProofs.Lines
import LeanSseProofs.Spec
import LeanSseProofs.Stream
import LeanSseProofs.Fast
import LeanSseProofs.Abi

/-! # Non-vacuity witnesses for `LeanSseProofs`

Concrete examples showing the hypotheses of the conditional theorems in `LeanSseProofs`
(`Lines`, `Spec`, `Stream`, `Fast`, `Abi`) are satisfiable. -/

namespace LeanSse

@[expose] public section

/-! ### Lines & Spec witnesses -/

/-- Witness: `NoTerm` is satisfiable on non-empty lines, and `crlf_is_lf` / `cr_is_lf` / `splitLines_line` apply. -/
example :
    let ln : Bytes := [100, 97, 116, 97]
    let r : Bytes := [97]
    NoTerm ln ∧
    r.head? ≠ some LF ∧
    splitLines (ln ++ CR :: LF :: r) = splitLines (ln ++ LF :: r) ∧
    splitLines (ln ++ CR :: r) = splitLines (ln ++ LF :: r) ∧
    (splitLines (ln ++ LF :: r)).1.head? = some ln := by
  dsimp only
  have hno : NoTerm [100, 97, 116, 97] := by
    intro b hb
    rcases (by simp at hb; exact hb : b = 100 ∨ b = 97 ∨ b = 116 ∨ b = 97) with rfl | rfl | rfl | rfl <;> decide
  have hr : ([97] : Bytes).head? ≠ some LF := by decide
  refine ⟨hno, hr, crlf_is_lf hno [97], cr_is_lf hno [97] hr, splitLines_line hno [97]⟩

/-- Witness: `splitField_colon`, `field_id`, and `field_retry` hypotheses are satisfiable. -/
example :
    let name : Bytes := fRetry
    let val : Bytes := [53, 48]
    (∀ b ∈ name, b ≠ COLON) ∧
    NUL ∉ val ∧
    val ≠ [] ∧ val.all isDigit = true ∧
    splitField (name ++ COLON :: val) = (name, val) ∧
    applyField {} fRetry val = { retry := some (digitsVal val) } := by
  dsimp only
  have hnc : ∀ b ∈ fRetry, b ≠ COLON := by
    intro b hb
    rcases (by simp [fRetry] at hb; exact hb : b = 114 ∨ b = 101 ∨ b = 116 ∨ b = 114 ∨ b = 121) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hnul : NUL ∉ ([53, 48] : Bytes) := by decide
  have hne : ([53, 48] : Bytes) ≠ [] := by decide
  have hdig : ([53, 48] : Bytes).all isDigit = true := by decide
  refine ⟨hnc, hnul, hne, hdig, ?_, field_retry {} [53, 48] hne hdig⟩
  simpa [dropSpace, SPACE] using splitField_colon hnc [53, 48]

/-- Witness: `field_id_nul` and `field_unknown` hypotheses are satisfiable. -/
example :
    let valNul : Bytes := [97, NUL, 98]
    let unk : Bytes := [120]
    NUL ∈ valNul ∧
    unk ≠ fEvent ∧ unk ≠ fData ∧ unk ≠ fId ∧ unk ≠ fRetry ∧
    applyField {} fId valNul = {} ∧
    applyField {} unk [1] = {} := by
  dsimp only
  have hn : NUL ∈ ([97, NUL, 98] : Bytes) := by decide
  have h1 : ([120] : Bytes) ≠ fEvent := by decide
  have h2 : ([120] : Bytes) ≠ fData := by decide
  have h3 : ([120] : Bytes) ≠ fId := by decide
  have h4 : ([120] : Bytes) ≠ fRetry := by decide
  exact ⟨hn, h1, h2, h3, h4, field_id_nul {} _ hn, field_unknown {} [120] [1] h1 h2 h3 h4⟩

/-! ### Stream witnesses -/

/-- Witness: `Inv` and `3 ≤ s.bom` hold after BOM settlement, and `parse_append_noTerm` applies. -/
example :
    let s : St := { bom := 3, skipLF := false, line := [97] }
    let t : Bytes := [98, 99]
    Inv s ∧ 3 ≤ s.bom ∧ NoTerm t ∧
    parse (t ++ t) = parse t := by
  dsimp only
  have hno1 : NoTerm [97] := by intro b hb; simp at hb; subst hb; decide
  have hno2 : NoTerm [98, 99] := by
    intro b hb
    rcases (by simp at hb; exact hb : b = 98 ∨ b = 99) with rfl | rfl <;> decide
  have hinv : Inv { bom := 3, skipLF := false, line := [97] } := ⟨hno1, fun h => by simp at h⟩
  exact ⟨hinv, by decide, hno2, parse_append_noTerm [98, 99] [98, 99] hno2⟩

/-! ### Fast & Abi witnesses -/

/-- Witness: `dataLine_colon` hypotheses are satisfiable on a concrete chunk. -/
example :
    let c : ByteArray := ByteArray.mk #[100, 97, 116, 97, 58, 32, 120, 10, 10]
    dataLine c 0 7 = true ∧
    colonFrom c 7 (by decide) 0 = 4 ∧
    isDataAt c 0 4 = true := by
  dsimp only
  have hdl : dataLine (ByteArray.mk #[100, 97, 116, 97, 58, 32, 120, 10, 10]) 0 7 = true := by decide
  obtain ⟨hc, hd⟩ := dataLine_colon _ 0 7 (by decide) hdl
  exact ⟨hdl, hc, hd⟩

/-- Witness: `abi_feed_report` hypotheses (`RInv`, `Fits`) are satisfiable on a concrete chunk. -/
example :
    let r := abiNew ()
    let c : ByteArray := ByteArray.mk #[100, 97, 116, 97, 58, 32, 120, 10, 10]
    RInv r ∧
    Fits (abiFeed r c).st (feed (absS r.st) (L c)).2 ∧
    rdReport (L (abiReport (abiFeed r c))) =
      some ((feed (absS r.st) (L c)).1.p.retry, (feed (absS r.st) (L c)).1.p.lastEventId, (feed (absS r.st) (L c)).2) := by
  dsimp only
  let r := abiNew ()
  let c : ByteArray := ByteArray.mk #[100, 97, 116, 97, 58, 32, 120, 10, 10]
  have hr : RInv r := abiNew_inv
  have hev : (feed (absS r.st) (L c)).2 = [⟨[109, 101, 115, 115, 97, 103, 101], [120], []⟩] := by
    simp [r, c, abiNew, absS, absP, L, feed, step, stepBody, endLine, procLine, splitField, breakColon, dropSpace, applyField, dispatch, fEvent, fData, tMessage, bomByte, bomPrefix, LF, CR, COLON, SPACE]
  have hid : (feed (absS r.st) (L c)).1.p.lastEventId = [] := by
    simp [r, c, abiNew, absS, absP, L, feed, step, stepBody, endLine, procLine, splitField, breakColon, dropSpace, applyField, dispatch, fEvent, fData, tMessage, bomByte, bomPrefix, LF, CR, COLON, SPACE]
  have hid_sz : (abiFeed r c).st.p.lastEventId.size = 0 := by
    obtain ⟨s1, hp, h1, _⟩ := abiFeed_spec r c
    have h1p : L s1.p.lastEventId = (feed (absS r.st) (L c)).1.p.lastEventId := congrArg (fun t => t.p.lastEventId) h1
    have hp' : (abiFeed r c).st.p.lastEventId = s1.p.lastEventId := congrArg FProc.lastEventId hp
    have hL : (L (abiFeed r c).st.p.lastEventId).length = 0 := by
      rw [hp', h1p, hid, List.length_nil]
    simpa [L_length] using hL
  have hf : Fits (abiFeed r c).st (feed (absS r.st) (L c)).2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hev]; decide
    · rw [hid_sz]; decide
    · rw [hev]
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨by decide, by decide, by decide⟩
  exact ⟨hr, hf, abi_feed_report r hr c hf⟩

end

end LeanSse
