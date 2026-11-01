import LungSpec.Admission
/-! Text admission and paging over `Char`, instantiating `LungSpec.intake`/`page` (so the spec's
theorems apply: bounded, idempotent, nothing invented, pages cover). Units are characters; a
token estimate is `chars / 3` (rung's rule). -/
open LungSpec

namespace Lung

/-- Rough token estimate (chars / 3, rounded up; deliberately high). -/
def estimateTokens (text : String) : Nat := (text.length + 2) / 3

/-- The text the model sees for `text` under a cap of `cap` characters, and whether it was cut.
A cut excerpt is `head`, a one-line marker, `tail`, behind a header naming the full content's
handle so it can be paged back. The marker and header are added by presentation, so the *kept*
characters are exactly the spec's excerpt. -/
def admitText (cap : Nat) (fullHandle : Nat) (text : String) : String × Bool :=
  let e := intake cap text.toList
  if e.truncated then
    let h := cap / 2
    let head := String.ofList (e.kept.take h)
    let tail := String.ofList (e.kept.drop h)
    (s!"[truncated: kept {e.kept.length} of {e.total} characters; full content is stored as handle {fullHandle}, read it in pages]\n" ++
      head ++ "\n[... " ++ toString (e.total - e.kept.length) ++ " characters omitted ...]\n" ++ tail, true)
  else (text, false)

/-- A page of `text`: characters `[off, off + lim)`. -/
def pageText (text : String) (off lim : Nat) : String := String.ofList (page text.toList off lim)

/-- The pages that cover `text`, `lim` characters each. -/
def pageList (text : String) (lim : Nat) : List String :=
  (pages text.toList lim ((text.length + lim - 1) / lim)).map String.ofList

end Lung
