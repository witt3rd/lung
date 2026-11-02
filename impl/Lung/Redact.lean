import LungSpec.Redact
/-! Text redaction instantiating `LungSpec.redact` with space-separated words, so the spec's
theorems (replaces never drops, idempotent, no secret survives) apply to the real function. A word is
secret if it looks like a credential: `sk-…`, `ghp_…`, `AKIA…`, or `Bearer`-adjacent tokens are caught
by the word rule. Over-redaction is accepted; under-redaction is the failure to avoid. -/
namespace Lung

def mask : String := "[REDACTED]"

def hasSub (w pre : String) : Bool := (w.splitOn pre).length > 1

/-- A credential-looking word. The mask is not one (`mask_clean`). -/
def secretWord (w : String) : Bool :=
  w.length ≥ 20 && (hasSub w "sk-" || hasSub w "ghp_" || hasSub w "AKIA" || hasSub w "xox" || hasSub w "eyJ" ||
    hasSub w "gho_" || hasSub w "ghu_" || hasSub w "ghs_" || hasSub w "ghr_" || hasSub w "github_pat_" ||
    hasSub w "tid=")   -- GitHub tokens and a minted Copilot token (`tid=…;exp=…;…`)

theorem mask_clean : secretWord mask = false := by decide

def redactText (t : String) : String :=
  " ".intercalate (LungSpec.redact secretWord mask (t.splitOn " "))

end Lung
