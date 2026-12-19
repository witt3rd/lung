module
public import LeanSse.Fast
namespace LungSpec.HttpProgress
@[expose] public section

/-- The HTTP driver needs the dispatch decision, not a second copy of the event
    log. Keep parser state across reads but drain packed output at both boundaries. -/
def cleared (s : LeanSse.FSt) : LeanSse.FSt := { s with outN := 0, outBuf := .empty }

def observe (s : LeanSse.FSt) (bytes : ByteArray) : LeanSse.FSt × Bool :=
  let next := LeanSse.feedF (cleared s) bytes
  (cleared next, next.outN != 0)

theorem progress_iff (s : LeanSse.FSt) (bytes : ByteArray) :
    (observe s bytes).2 = true ↔ (LeanSse.feedF (cleared s) bytes).outN ≠ 0 := by
  simp [observe]

theorem no_history (s : LeanSse.FSt) (bytes : ByteArray) :
    (observe s bytes).1.outN = 0 ∧ (observe s bytes).1.outBuf = .empty := ⟨rfl, rfl⟩

end
end LungSpec.HttpProgress
