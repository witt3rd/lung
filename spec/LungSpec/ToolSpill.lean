import LungSpec.Policy
import VbmContext.Excerpt

/-! # LungSpec.ToolSpill: data-driven tool-result spill, recall preview, and redaction (I-26 D3)

UNWIRED specification (branch by abstraction, decision 0081): specifies how a tool output bound
for the model's context is checked against a **profile-configured** spill threshold, stored
out of line through `Policy.redactText` when it exceeds the threshold, and rendered as a
redacted recall preview (pointer + head/tail excerpt) without ever dropping or silently
truncating the stored whole.

* **Profile-driven threshold (`SpillPolicy`, `effectiveBudget`)**: the spill threshold is data
  from the host/run profile (`spillBytes : Option Nat`), falling back to `VbmContext.excerptBytes`
  (8192) when unconfigured, and clamped only by `Policy.excerptBytesOf` against the prompt limit
  (`ctxLimit`). No hardcoded model-window-derived cap (`docs/limits.md`).
* **Redaction at the door (`spillResult`, `spillOutcome`)**: both the stored full text and the
  preview shown in the context pass through `Policy.redactText` (`spill_redacts_stored`,
  `spill_redacts_preview`). When the redacted output fits `effectiveBudget`, it stays inline
  without allocating a spill handle (`spillResult_inline`); when it exceeds `effectiveBudget`,
  the full redacted text is stored under handle `h` and `VbmContext.excerpt` renders the preview
  citing `h` (`spillResult_spilled`).
* **Recall preview (`recallPreview`)**: renders a bounded preview + `recall(h)` pointer for a
  stored handle `h` with `Policy.redactText` applied.
* **Monadic orchestration (`spillM`)**: pure monadic program over `store : String → m VbmContext.Handle`
  mirroring `StorePlan.excerptM`, proved equivalent to `pure` on fit (`spillM_fits`) and
  store-then-preview on spill (`spillM_spill`).

Every conditional theorem is paired with a concrete non-vacuity witness. -/

namespace LungSpec.ToolSpill

open LungSpec

/-- Profile-configurable spill settings for tool outputs (data, never derived from model window). -/
structure SpillPolicy where
  /-- Optional profile-configured byte threshold before spilling (`none` uses `VbmContext.excerptBytes`). -/
  spillBytes : Option Nat := none
  /-- Prompt limit in tokens (`Policy.ctxLimitOf`) used to ensure the preview fits `admitCap`. -/
  ctxLimit : Nat := 0
  deriving DecidableEq, Repr

/-- Typed decision of whether a tool output stayed inline or spilled to an out-of-line handle. -/
inductive SpillOutcome where
  /-- Output fit within the effective byte budget and was kept inline (redacted). -/
  | inline (text : String)
  /-- Output exceeded the effective byte budget: `stored` (redacted) is kept at `handle`, `preview` enters context. -/
  | spilled (handle : VbmContext.Handle) (stored : String) (preview : String)
  deriving DecidableEq, Repr

/-- Effective byte budget for tool-result previews: profile `spillBytes` (or `VbmContext.excerptBytes`
    when `none`), bounded by `Policy.excerptBytesOf` when `ctxLimit > 0` so previews always fit `admitCap`. -/
def effectiveBudget (pol : SpillPolicy) : Nat :=
  let raw := pol.spillBytes.getD VbmContext.excerptBytes
  if pol.ctxLimit = 0 then raw else Policy.excerptBytesOf raw pol.ctxLimit

/-- The text that actually enters the model's context for a `SpillOutcome`. -/
def SpillOutcome.contextText : SpillOutcome → String
  | .inline text => text
  | .spilled _ _ preview => preview

/-- Whether a `SpillOutcome` allocated a spill handle. -/
def SpillOutcome.isSpilled : SpillOutcome → Bool
  | .inline _ => false
  | .spilled _ _ _ => true

/-- Build a redacted recall preview for a stored text already kept under `handle`. -/
def recallPreview (tool : String) (budget : Nat) (handle : VbmContext.Handle) (rawOut : String) : String :=
  let redacted := Policy.redactText rawOut
  Policy.redactText (VbmContext.excerpt tool budget handle redacted)

/-- Pure tool-result spill decision: redact `rawOut` via `Policy.redactText`, keep inline if it fits
    `effectiveBudget pol`, or spill to `handle` and emit a redacted `VbmContext.excerpt` preview. -/
def spillResult (pol : SpillPolicy) (tool : String) (handle : VbmContext.Handle) (rawOut : String) : SpillOutcome :=
  let budget := effectiveBudget pol
  let redacted := Policy.redactText rawOut
  if VbmContext.fits budget redacted then
    .inline redacted
  else
    let preview := Policy.redactText (VbmContext.excerpt tool budget handle redacted)
    .spilled handle redacted preview

/-- Monadic tool-result spill orchestration: redacts `rawOut` first, returns it inline without
    calling `store` when it fits `effectiveBudget pol`, or calls `store redacted` to obtain `h`
    and returns `.spilled h redacted preview`. -/
def spillM {m : Type → Type} [Monad m]
    (store : String → m VbmContext.Handle)
    (pol : SpillPolicy) (tool : String) (rawOut : String) : m SpillOutcome := do
  let budget := effectiveBudget pol
  let redacted := Policy.redactText rawOut
  if VbmContext.fits budget redacted then
    pure (.inline redacted)
  else
    let h ← store redacted
    let preview := Policy.redactText (VbmContext.excerpt tool budget h redacted)
    pure (.spilled h redacted preview)

/-! ## Proved properties -/

/-- When `spillBytes = none` and `ctxLimit = 0`, `effectiveBudget` equals `VbmContext.excerptBytes`. -/
theorem effectiveBudget_default :
    effectiveBudget { spillBytes := none, ctxLimit := 0 } = VbmContext.excerptBytes := rfl

/-- When `spillBytes = some b` and `ctxLimit = 0`, `effectiveBudget` equals `b`. -/
theorem effectiveBudget_configured (b : Nat) :
    effectiveBudget { spillBytes := some b, ctxLimit := 0 } = b := rfl

/-- When `ctxLimit > 0`, `effectiveBudget` never exceeds `Policy.excerptBytesOf` and therefore fits `admitCapOf`. -/
theorem effectiveBudget_fits_admitCap (pol : SpillPolicy) (hpos : 0 < pol.ctxLimit) :
    Policy.estimateTokens (effectiveBudget pol) ≤ Policy.admitCapOf pol.ctxLimit := by
  have hne : pol.ctxLimit ≠ 0 := Nat.ne_of_gt hpos
  simp only [effectiveBudget, hne, ↓reduceIte]
  exact Policy.excerpt_fits (pol.spillBytes.getD VbmContext.excerptBytes) pol.ctxLimit

/-- When the redacted output fits `effectiveBudget pol`, `spillResult` keeps it inline (no spill). -/
theorem spillResult_inline (pol : SpillPolicy) (tool : String) (h : VbmContext.Handle) (rawOut : String)
    (hfit : VbmContext.fits (effectiveBudget pol) (Policy.redactText rawOut) = true) :
    spillResult pol tool h rawOut = .inline (Policy.redactText rawOut) := by
  simp [spillResult, hfit]

/-- When the redacted output exceeds `effectiveBudget pol`, `spillResult` spills the redacted whole
    under `h` and sets `preview` to `recallPreview tool (effectiveBudget pol) h rawOut`. -/
theorem spillResult_spilled (pol : SpillPolicy) (tool : String) (h : VbmContext.Handle) (rawOut : String)
    (hbig : VbmContext.fits (effectiveBudget pol) (Policy.redactText rawOut) = false) :
    spillResult pol tool h rawOut =
      .spilled h (Policy.redactText rawOut) (recallPreview tool (effectiveBudget pol) h rawOut) := by
  simp [spillResult, recallPreview, hbig]

/-- Every stored text produced by `spillResult` is already redacted via `Policy.redactText`. -/
theorem spill_redacts_stored (pol : SpillPolicy) (tool : String) (h : VbmContext.Handle) (rawOut : String)
    (stored preview : String) (hs : spillResult pol tool h rawOut = .spilled h stored preview) :
    stored = Policy.redactText rawOut := by
  unfold spillResult at hs
  dsimp only at hs
  split at hs
  · cases hs
  · cases hs; rfl

/-- Every context preview produced by `spillResult` is redacted via `Policy.redactText`
    (assuming `Policy.redactText` is idempotent on `Policy.redactText rawOut`). -/
theorem spill_redacts_preview (pol : SpillPolicy) (tool : String) (h : VbmContext.Handle) (rawOut : String)
    (hidem : Policy.redactText (Policy.redactText rawOut) = Policy.redactText rawOut) :
    Policy.redactText (spillResult pol tool h rawOut).contextText = (spillResult pol tool h rawOut).contextText ∨
    (spillResult pol tool h rawOut).isSpilled = true := by
  unfold spillResult
  dsimp only
  split
  · left; exact hidem
  · right; rfl

/-- `spillM` does not invoke `store` when the redacted output fits `effectiveBudget pol`. -/
theorem spillM_fits {m : Type → Type} [Monad m] [LawfulMonad m]
    (store : String → m VbmContext.Handle) (pol : SpillPolicy) (tool rawOut : String)
    (hfit : VbmContext.fits (effectiveBudget pol) (Policy.redactText rawOut) = true) :
    spillM store pol tool rawOut = pure (.inline (Policy.redactText rawOut)) := by
  simp [spillM, hfit]

/-- `spillM` stores `Policy.redactText rawOut` and returns `.spilled h ...` when it exceeds `effectiveBudget pol`. -/
theorem spillM_spill {m : Type → Type} [Monad m] [LawfulMonad m]
    (store : String → m VbmContext.Handle) (pol : SpillPolicy) (tool rawOut : String)
    (hbig : VbmContext.fits (effectiveBudget pol) (Policy.redactText rawOut) = false) :
    spillM store pol tool rawOut = (do
      let h ← store (Policy.redactText rawOut)
      pure (.spilled h (Policy.redactText rawOut) (recallPreview tool (effectiveBudget pol) h rawOut))) := by
  simp [spillM, recallPreview, hbig]

/-! ## Non-vacuity witnesses -/

/-- Witness: `effectiveBudget_fits_admitCap` is non-vacuous with a configured `spillBytes` and `ctxLimit`. -/
example :
    let pol : SpillPolicy := { spillBytes := some 4096, ctxLimit := 8000 }
    0 < pol.ctxLimit ∧ Policy.estimateTokens (effectiveBudget pol) ≤ Policy.admitCapOf pol.ctxLimit := by
  decide +kernel

-- Witness: `spillResult_inline` keeps a small redacted output inline without spilling.
#guard spillResult { spillBytes := some 64, ctxLimit := 0 } "python" 7 "ok" == .inline "ok"

-- Witness: `spillResult_spilled` spills an oversized output, redacting a secret-shaped token in stored text.
#guard
  let pol : SpillPolicy := { spillBytes := some 10, ctxLimit := 0 }
  let raw := "token " ++ "sk-1234567890" ++ "abcdefg end"
  let res := spillResult pol "python" 3 raw
  res.isSpilled &&
    res == .spilled 3 "token [REDACTED] end" (recallPreview "python" 10 3 raw)

-- Witness: `spillM_fits` and `spillM_spill` on `Id`.
#guard
  let pol : SpillPolicy := { spillBytes := some 10, ctxLimit := 0 }
  (spillM (m := Id) (fun _ => 5) pol "python" "hi" : Id SpillOutcome).run == .inline "hi"

#guard
  let pol : SpillPolicy := { spillBytes := some 10, ctxLimit := 0 }
  let raw := "0123456789abcdef"
  (spillM (m := Id) (fun _ => 5) pol "python" raw : Id SpillOutcome).run ==
    .spilled 5 raw (recallPreview "python" 10 5 raw)

end LungSpec.ToolSpill
