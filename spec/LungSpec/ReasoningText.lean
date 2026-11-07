import LungSpec.Policy
/-! # The model's reasoning text: read from the answer and redacted (the reasoning log, part 1 of 3; part 2 is `LungSpec.ReasoningLog`, part 3 `LungSpec.ReasoningTier`)

STATUS: the handler that writes it and the record that names it come after. Decision: `docs/decisions/0021-reasoning-log.md`.

**What the provider gives (probed on OpenRouter, deepseek/deepseek-v4.1-flash-1017, 2026-11-06).** The reasoning TEXT is in the answer with no request parameter needed: a plain answer has
`choices[0].message.reasoning` (a string; `reasoning_details` repeats it as `[{type: "reasoning.text", text, ...}]`), a stream has `choices[0].delta.reasoning` in many chunks (the last one
`null`), and `usage.completion_tokens_details.reasoning_tokens` is the count. **The pinned library (`vbm-llm` 0614900) reads the text**: `Message.reasoning` (`reasoning`, else `reasoning_content`) and
the stream fold's concatenation of the pieces in order; `LungSpec.WireReply.read` hands it on as `Reply.reasoning` (`read_reasoning`, an empty text being none). This module used to read it from the
bytes with a second parse (`ofAnswer`); that is deleted, what is left is the redaction.

* **Redaction** (`clean`): the credential-shaped words the one door already masks (`Policy.secretWord`), and the EXACT VALUES of the secrets the harness gave the run (its environment's
  keys and tokens: `secretValues`), masked word by word. No word of the result is a secret word or holds a known value (`redactWords_clean`), twice is once (`redactWords_idem`), nothing is dropped
  (`redactWords_length`).
* **Never cut**: the whole text is kept (redaction is the only change). Bounding the store is the cold-storage move (`LungSpec.ReasoningTier`), never a cut of the text.

What is **not** proved: that the provider's reasoning is the model's whole reasoning (a provider may summarise or withhold it: the count says how much there was, and the record says plainly when the text is
absent); that a secret with no known shape, not in the environment, and with a space in it is masked (it is not); that the library reads the reasoning of the reply it was given (its own proofs). -/
namespace LungSpec.ReasoningText
open LungSpec.Policy

/-! ## Redaction by exact value, on top of the shape -/

/-- Is this variable's name one of a secret? (a key, token, secret, password or credential) -/
def secretName (name : String) : Bool :=
  let n := name.toUpper
  ["KEY", "TOKEN", "SECRET", "PASSWORD", "PASSWD", "CREDENTIAL"].any (hasSub n ·)

/-- The pairs of a process environment given as `NAME=value` entries: the first `=` splits (a value may hold more); an entry with none is no variable. -/
def envPairs (entries : List String) : List (String × String) :=
  entries.filterMap fun e => match e.splitOn "=" with
    | name :: rest@(_ :: _) => some (name, "=".intercalate rest)
    | _ => none

/-- A value worth masking: at least 8 characters, and not a piece of the mask itself (so the mask is never "secret"). -/
def usable (v : String) : Bool := 8 ≤ v.length && !hasSub mask v

/-- The values of the secrets the harness gave the run: the environment's, by the name's word. -/
def secretValues (env : List (String × String)) : List String := (env.filter (secretName ·.1)).map (·.2) |>.filter usable

/-- A word that holds a known secret value (an empty value never matches: `splitOn ""` is one piece). -/
def knownWord (vals : List String) (w : String) : Bool := vals.any (hasSub w ·)

/-- A word to mask: a credential by shape, or one that holds a known value. -/
def secret (vals : List String) (w : String) : Bool := secretWord w || knownWord vals w

theorem secret_mask (vals : List String) (h : ∀ v ∈ vals, usable v = true) : secret vals mask = false := by
  have h1 : knownWord vals mask = false := by
    simp only [knownWord, List.any_eq_false]
    intro v hv
    have := h v hv
    simp only [usable, Bool.and_eq_true, Bool.not_eq_true'] at this
    simpa using this.2
  simp [secret, Policy.mask_clean, h1]

/-- The words of a text, masked. -/
def redactWords (vals : List String) (ws : List String) : List String := LungSpec.redact (secret vals) mask ws

theorem redactWords_clean (vals : List String) (h : ∀ v ∈ vals, usable v = true) (ws : List String) :
    ∀ w ∈ redactWords vals ws, secret vals w = false := LungSpec.redact_clean _ _ (secret_mask vals h) ws

theorem redactWords_length (vals ws : List String) : (redactWords vals ws).length = ws.length := LungSpec.redact_length _ _ ws

theorem redactWords_idem (vals : List String) (h : ∀ v ∈ vals, usable v = true) (ws : List String) :
    redactWords vals (redactWords vals ws) = redactWords vals ws := LungSpec.redact_idempotent _ _ (secret_mask vals h) ws

/-- The text, with every secret word masked (shape and known value); the words are the ones the one door splits on (`Policy.redactText`). -/
def clean (vals : List String) (t : String) : String := " ".intercalate (redactWords vals (t.splitOn " "))

/-- **No door the shape mask closes is left open**: with no known value, `clean` is `Policy.redactText`. -/
theorem clean_nil (t : String) : clean [] t = redactText t := by
  have : secret [] = secretWord := by funext w; simp [secret, knownWord]
  simp [clean, redactText, redactWords, this]

end LungSpec.ReasoningText
