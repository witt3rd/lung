import LungSpec.Policy
import LungSpec.Codec
import LungSpec.ReasoningText
import LungSpec.ReasoningLog
import VbmContext.Excerpt
/-! # Store and reasoning-log orchestration (`Lung.Store` and `Lung.Reasoning`)

Moves the pure decisions and monadic orchestration of `Lung.Store.put`, `Lung.Store.excerpt`,
`Lung.Reasoning.start`, `Lung.Reasoning.writeBody`, and `Lung.Reasoning.record` into `LungSpec`
so `impl/Lung/Store.lean` only binds `IO.Ref`, `Lung.Jnl.Journal`, `IO.FS`, `Lung.Durable`, and
`/proc/self/environ` ports.

* **Store (`putM`, `excerptM`)**:
  - `putM`: redacts `s0` with `Policy.redactText`, allocates the next handle in the store, appends
    `Entry.put h s` when a journal is present, mirrors to `d / toString h` when a mirror directory
    is given, and returns `Payload.ref h (Policy.estimateTokens s.utf8ByteSize)`.
  - `excerptM`: returns `out` verbatim when `VbmContext.fits budget out` holds (`excerptM_fits`);
    otherwise stores `out` via `putM` and returns `VbmContext.excerpt tool budget whole.handle out`
    (`excerptM_spill`).
* **Reasoning (`Cfg`, `reasoningDir`, `bodyPath`, `bodyText`, `parseEnvironBytes`, `startM`, `writeBodyM`, `recordM`)**:
  - `startM`: reads environment entries, appends `("KEY", key)`, extracts secret values via
    `ReasoningText.secretValues`, and builds `{ dir := jpath ++ ".reasoning", vals }`.
  - `writeBodyM`: ensures `dir`, formats `body ++ "\n"`, skips writing when `dir / hash` already
    holds that exact text (`writeBodyM_unchanged`), truncates to 0 if an existing file differs
    (`writeBodyM_torn`), and appends durably.
  - `recordM`: plans via `ReasoningLog.plan`, writes the body when `p.write = some (h, body)`
    before appending `p.record.toEntry`, and catches errors into `onError` (`recordM_none`).

Not proved: that `Lung.Store` / `Lung.Reasoning` bind real `IO.Ref`, filesystem, durable-I/O,
and `/proc/self/environ` ports (`Lung.ReasoningCheck` and `scripts/test_reasoning_log.sh` test
the binary/FS boundary). -/
namespace LungSpec.StorePlan
open LungSpec

/-! ## Store orchestration (`Lung.Store`) -/

/-- Store a text: redact via `Policy.redactText`, allocate handle, optionally append `.put h s` to
the journal, optionally mirror to `d / toString h`, and return `Payload.ref h (Policy.estimateTokens s.utf8ByteSize)`. -/
def putM {m : Type → Type} [Monad m]
    (allocPut : String → m Nat)
    (appendPut : Nat → String → m Unit)
    (mirrorWrite : System.FilePath → Nat → String → m Unit)
    (hasJournal : Bool) (mirror : Option System.FilePath) (s0 : String) : m Payload := do
  let s := Policy.redactText s0
  let h ← allocPut s
  if hasJournal then appendPut h s
  if let some d := mirror then mirrorWrite d h s
  pure (.ref h (Policy.estimateTokens s.utf8ByteSize))

/-- Excerpt a text bound for the context: if `VbmContext.fits budget out` is true, return `out`
without storing; otherwise store `out` via `putText` and return `VbmContext.excerpt tool budget whole.handle out`. -/
def excerptM {m : Type → Type} [Monad m]
    (putText : String → m Payload)
    (tool : String) (budget : Nat) (out : String) : m String := do
  if VbmContext.fits budget out then
    pure out
  else
    let whole ← putText out
    pure (VbmContext.excerpt tool budget whole.handle out)

/-! ## Reasoning orchestration (`Lung.Reasoning`) -/

/-- Configuration for a run's reasoning log: output directory and secret values to redact. -/
structure Cfg where
  dir : System.FilePath
  vals : List String
  deriving DecidableEq, Repr

/-- Reasoning directory for a journal path. -/
def reasoningDir (jpath : String) : System.FilePath := jpath ++ ".reasoning"

/-- Body file path inside `dir` for `hash`. -/
def bodyPath (dir : System.FilePath) (hash : String) : System.FilePath := dir / hash

/-- Body file contents: the cleaned text with a trailing newline. -/
def bodyText (body : String) : String := body ++ "\n"

/-- Parse `/proc/self/environ` raw bytes into `(NAME, VALUE)` pairs. -/
def parseEnvironBytes (raw : ByteArray) : List (String × String) :=
  ReasoningText.envPairs ((raw.toList.splitOn 0).filterMap fun b => String.fromUTF8? (ByteArray.mk b.toArray))

/-- Initialize reasoning-log configuration from environment pairs, journal path, and run key. -/
def startM {m : Type → Type} [Monad m]
    (getEnvPairs : m (List (String × String)))
    (jpath key : String) : m Cfg := do
  let pairs ← getEnvPairs
  let vals := ReasoningText.secretValues (pairs ++ [("KEY", key)])
  pure { dir := reasoningDir jpath, vals }

/-- Write a reasoning body durably at `dir / hash`, leaving an identical file untouched and
truncating a torn file before appending. -/
def writeBodyM {m : Type → Type} [Monad m]
    (createDirAll : System.FilePath → m Unit)
    (pathExists : System.FilePath → m Bool)
    (readFile : System.FilePath → m String)
    (truncateZero : String → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (dir : System.FilePath) (hash body : String) : m Unit := do
  createDirAll dir
  let path := bodyPath dir hash
  let text := bodyText body
  if ← pathExists path then
    if (← readFile path) == text then
      pure ()
    else
      truncateZero path.toString
      appendDurable path.toString text.toUTF8
  else
    appendDurable path.toString text.toUTF8

/-- Plan and persist one call's reasoning text/record, writing the body file before appending the
journal record and reporting any error through `onError`. -/
def recordM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (sha256Hex : String → String)
    (writeBody : System.FilePath → String → String → m Unit)
    (appendEntry : Entry → m Unit)
    (onError : ε → m Unit)
    (c : Cfg) (text : Option String) (tokens : Option Nat) : m Unit :=
  try
    match ReasoningLog.plan sha256Hex c.vals text tokens with
    | none => pure ()
    | some p =>
      if let some (h, body) := p.write then writeBody c.dir h body
      appendEntry p.record.toEntry
  catch e => onError e

/-! ## Theorems -/

/-- `putM` without a journal or mirror allocates the redacted text and returns `Payload.ref` with its token estimate. -/
theorem putM_plain {m : Type → Type} [Monad m] [LawfulMonad m]
    (allocPut : String → m Nat) (appendPut : Nat → String → m Unit)
    (mirrorWrite : System.FilePath → Nat → String → m Unit) (s0 : String) :
    putM allocPut appendPut mirrorWrite false none s0 = (do
      let s := Policy.redactText s0
      let h ← allocPut s
      pure (.ref h (Policy.estimateTokens s.utf8ByteSize))) := by
  simp [putM]

/-- `putM` with a journal and no mirror appends `.put h (Policy.redactText s0)` before returning. -/
theorem putM_journal {m : Type → Type} [Monad m] [LawfulMonad m]
    (allocPut : String → m Nat) (appendPut : Nat → String → m Unit)
    (mirrorWrite : System.FilePath → Nat → String → m Unit) (s0 : String) :
    putM allocPut appendPut mirrorWrite true none s0 = (do
      let s := Policy.redactText s0
      let h ← allocPut s
      appendPut h s
      pure (.ref h (Policy.estimateTokens s.utf8ByteSize))) := by
  simp [putM]

/-- `putM` with a mirror directory writes the redacted text to `d / toString h`. -/
theorem putM_mirror {m : Type → Type} [Monad m] [LawfulMonad m]
    (allocPut : String → m Nat) (appendPut : Nat → String → m Unit)
    (mirrorWrite : System.FilePath → Nat → String → m Unit) (d : System.FilePath) (s0 : String) :
    putM allocPut appendPut mirrorWrite false (some d) s0 = (do
      let s := Policy.redactText s0
      let h ← allocPut s
      mirrorWrite d h s
      pure (.ref h (Policy.estimateTokens s.utf8ByteSize))) := by
  simp [putM]

/-- When `out` fits within `budget`, `excerptM` returns `out` without calling `putText`. -/
theorem excerptM_fits {m : Type → Type} [Monad m] [LawfulMonad m]
    (putText : String → m Payload) (tool : String) (budget : Nat) (out : String)
    (h : VbmContext.fits budget out = true) :
    excerptM putText tool budget out = pure out := by
  simp [excerptM, h]

/-- When `out` exceeds `budget`, `excerptM` stores `out` via `putText` and returns `VbmContext.excerpt`. -/
theorem excerptM_spill {m : Type → Type} [Monad m] [LawfulMonad m]
    (putText : String → m Payload) (tool : String) (budget : Nat) (out : String)
    (h : VbmContext.fits budget out = false) :
    excerptM putText tool budget out = (do
      let whole ← putText out
      pure (VbmContext.excerpt tool budget whole.handle out)) := by
  simp [excerptM, h]

/-- `startM` appends `("KEY", key)` to the environment pairs and sets `dir := jpath ++ ".reasoning"`. -/
theorem startM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (pairs : List (String × String)) (jpath key : String) :
    startM (m := m) (pure pairs) jpath key =
      pure { dir := reasoningDir jpath, vals := ReasoningText.secretValues (pairs ++ [("KEY", key)]) } := by
  simp [startM]

/-- `writeBodyM` writes directly when the target file does not yet exist. -/
theorem writeBodyM_fresh {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (readFile : System.FilePath → m String)
    (truncateZero : String → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (dir : System.FilePath) (hash body : String) :
    writeBodyM createDirAll (fun _ => pure false) readFile truncateZero appendDurable dir hash body = (do
      createDirAll dir
      appendDurable (bodyPath dir hash).toString (bodyText body).toUTF8) := by
  simp [writeBodyM]

/-- `writeBodyM` is a no-op after reading when the existing file already equals `body ++ "\n"`. -/
theorem writeBodyM_unchanged {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (truncateZero : String → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (dir : System.FilePath) (hash body : String) :
    writeBodyM createDirAll (fun _ => pure true) (fun _ => pure (bodyText body)) truncateZero appendDurable dir hash body = (do
      createDirAll dir
      pure ()) := by
  simp [writeBodyM]

/-- `writeBodyM` truncates to 0 and re-appends when an existing file has different contents (torn write). -/
theorem writeBodyM_torn {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : System.FilePath → m Unit)
    (truncateZero : String → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (dir : System.FilePath) (hash body existing : String)
    (hne : existing ≠ bodyText body) :
    writeBodyM createDirAll (fun _ => pure true) (fun _ => pure existing) truncateZero appendDurable dir hash body = (do
      createDirAll dir
      truncateZero (bodyPath dir hash).toString
      appendDurable (bodyPath dir hash).toString (bodyText body).toUTF8) := by
  simp [writeBodyM, hne]

/-- When `ReasoningLog.plan` returns `none`, `recordM` neither writes a body nor appends a journal entry. -/
theorem recordM_none {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (sha256Hex : String → String)
    (writeBody : System.FilePath → String → String → m Unit)
    (appendEntry : Entry → m Unit)
    (onError : ε → m Unit)
    (c : Cfg) (text : Option String) (tokens : Option Nat)
    (hnone : ReasoningLog.plan sha256Hex c.vals text tokens = none)
    (htry : tryCatch (pure () : m Unit) onError = pure ()) :
    recordM sha256Hex writeBody appendEntry onError c text tokens = pure () := by
  simp [recordM, hnone, htry]

/-- When `ReasoningLog.plan` returns `some p` with `p.write = none`, `recordM` appends `p.record.toEntry` without writing a body. -/
theorem recordM_absent {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (sha256Hex : String → String)
    (writeBody : System.FilePath → String → String → m Unit)
    (appendEntry : Entry → m Unit)
    (onError : ε → m Unit)
    (c : Cfg) (text : Option String) (tokens : Option Nat) (p : ReasoningLog.Plan)
    (hp : ReasoningLog.plan sha256Hex c.vals text tokens = some p)
    (hw : p.write = none) :
    recordM sha256Hex writeBody appendEntry onError c text tokens =
      (try appendEntry p.record.toEntry catch e => onError e) := by
  simp [recordM, hp, hw]

/-- When `ReasoningLog.plan` returns `some p` with `p.write = some (h, body)`, `recordM` writes the body before appending the record. -/
theorem recordM_stored {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (sha256Hex : String → String)
    (writeBody : System.FilePath → String → String → m Unit)
    (appendEntry : Entry → m Unit)
    (onError : ε → m Unit)
    (c : Cfg) (text : Option String) (tokens : Option Nat) (p : ReasoningLog.Plan) (h body : String)
    (hp : ReasoningLog.plan sha256Hex c.vals text tokens = some p)
    (hw : p.write = some (h, body)) :
    recordM sha256Hex writeBody appendEntry onError c text tokens =
      (try
        writeBody c.dir h body
        appendEntry p.record.toEntry
      catch e => onError e) := by
  simp [recordM, hp, hw]

/-- Non-vacuity witnesses on `Id` and `Except String`. -/
example :
    (putM (m := Id) (fun _ => 0) (fun _ _ => ()) (fun _ _ _ => ()) false none "hello" : Id Payload).run =
      .ref 0 (Policy.estimateTokens (Policy.redactText "hello").utf8ByteSize) := rfl

example :
    (excerptM (m := Id) (fun _ => .ref 0 1) "python" 10 "hello" : Id String).run = "hello" := by
  decide +kernel

example :
    (excerptM (m := Id) (fun _ => .ref 7 9) "python" 2 "hello world" : Id String).run =
      VbmContext.excerpt "python" 2 7 "hello world" := by
  decide +kernel

example :
    (startM (m := Id) (pure [("DOPPLER_TOKEN", "hunter2hunter2")]) "j" "key12345" : Id Cfg).run =
      { dir := reasoningDir "j", vals := ReasoningText.secretValues [("DOPPLER_TOKEN", "hunter2hunter2"), ("KEY", "key12345")] } := rfl

example :
    recordM (m := Except String) (fun _ => String.ofList (List.replicate 64 'a'))
      (fun _ _ _ => .ok ()) (fun _ => .ok ()) (fun _ => .ok ())
      { dir := "j.reasoning", vals := [] } none none = .ok () := rfl

end LungSpec.StorePlan
