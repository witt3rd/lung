import LungSpec.Policy
import LungSpec.Codec
import LungSpec.ReasoningText
import LungSpec.ReasoningLog
import VbmContext.Excerpt
/-! # Store and reasoning-log orchestration (`Lung.Store` and `Lung.Reasoning`)

Moves the pure decisions, hook wrappers (`StoreHooks`), and monadic orchestration of
`Lung.Store.put`, `Lung.Store.excerpt`, `Lung.Reasoning.environ`, `Lung.Reasoning.start`,
`Lung.Reasoning.writeBody`, and `Lung.Reasoning.record` into `LungSpec` so `impl/Lung/Store.lean`
only binds `IO.Ref`, `Lung.Jnl.Journal`, `IO.FS`, `Lung.Durable`, and `/proc/self/environ` ports.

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

/-! ## Hook-bundled wrappers (`Lung.Store` and `Lung.Reasoning`) -/

/-- Port hooks for `Lung.Store` and `Lung.Reasoning` orchestration, parameterized over monad `m`,
reference type `R`, journal type `J`, and error type `E`. -/
structure StoreHooks (m : Type → Type) (R : Type → Type) (J E : Type) where
  modifyGetRef : ∀ {α β : Type}, R α → (α → β × α) → m β
  appendJournal : J → Entry → m Unit
  createDirAll : System.FilePath → m Unit
  writeFile : System.FilePath → String → m Unit
  readBinFile : System.FilePath → m ByteArray
  pathExists : System.FilePath → m Bool
  readFile : System.FilePath → m String
  truncateDurable : String → UInt64 → m Unit
  appendDurable : String → ByteArray → m Unit
  sha256Hex : String → String
  eprintln : String → m Unit
  errToString : E → String

/-- Store a text using `StoreHooks`: redacts `s0`, allocates a handle in `texts`, appends `.put`
when `journal = some j`, and mirrors to `d / toString h` when `mirror = some d`. -/
def putWithHooksM {m : Type → Type} [Monad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E)
    (texts : R (Array String)) (journal : Option J) (s0 : String)
    (mirror : Option System.FilePath := none) : m Payload :=
  putM
    (fun s => h.modifyGetRef texts fun a => (a.size, a.push s))
    (fun hd s => match journal with | some j => h.appendJournal j (.put hd s) | none => pure ())
    (fun d hd s => do h.createDirAll d; h.writeFile (d / toString hd) s)
    journal.isSome mirror s0

/-- Excerpt a text bound for the context using `StoreHooks`. -/
def excerptWithHooksM {m : Type → Type} [Monad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E)
    (tool : String) (budget : Nat) (texts : R (Array String)) (journal : Option J)
    (out : String) (mirror : Option System.FilePath := none) : m String :=
  excerptM (putWithHooksM h texts journal · mirror) tool budget out

/-- Read and parse an environment file (default `/proc/self/environ`), returning `[]` on error. -/
def environM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readBinFile : System.FilePath → m ByteArray)
    (path : System.FilePath := "/proc/self/environ") : m (List (String × String)) := do
  let raw ← try readBinFile path catch _ => pure ByteArray.empty
  pure (parseEnvironBytes raw)

/-- Read and parse `/proc/self/environ` using `StoreHooks`. -/
def environWithHooksM {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m]
    (h : StoreHooks m R J E) : m (List (String × String)) :=
  environM h.readBinFile

/-- Initialize reasoning-log configuration using `StoreHooks`. -/
def startWithHooksM {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m]
    (h : StoreHooks m R J E) (jpath key : String) : m Cfg :=
  startM (environWithHooksM h) jpath key

/-- Write a reasoning body durably at `dir / hash` using `StoreHooks`. -/
def writeBodyWithHooksM {m : Type → Type} [Monad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (dir : System.FilePath) (hash body : String) : m Unit :=
  writeBodyM h.createDirAll h.pathExists h.readFile (h.truncateDurable · 0) h.appendDurable dir hash body

/-- Plan and persist one call's reasoning text/record using `StoreHooks`. -/
def recordWithHooksM {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m]
    (h : StoreHooks m R J E) (c : Cfg) (j : J)
    (text : Option String) (tokens : Option Nat) : m Unit :=
  recordM h.sha256Hex (writeBodyWithHooksM h) (h.appendJournal j)
    (fun e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") c text tokens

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

/-! ## Hook-wrapper theorems -/

/-- `putWithHooksM` with `journal = none` and `mirror = none` allocates the redacted text and returns `Payload.ref`. -/
theorem putWithHooksM_plain {m : Type → Type} [Monad m] [LawfulMonad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (texts : R (Array String)) (s0 : String) :
    putWithHooksM h texts none s0 none = (do
      let s := Policy.redactText s0
      let hd ← h.modifyGetRef texts fun a => (a.size, a.push s)
      pure (.ref hd (Policy.estimateTokens s.utf8ByteSize))) := by
  simp [putWithHooksM, putM]

/-- `putWithHooksM` with `journal = some j` and `mirror = none` appends `.put hd s` to `j`. -/
theorem putWithHooksM_journal {m : Type → Type} [Monad m] [LawfulMonad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (texts : R (Array String)) (j : J) (s0 : String) :
    putWithHooksM h texts (some j) s0 none = (do
      let s := Policy.redactText s0
      let hd ← h.modifyGetRef texts fun a => (a.size, a.push s)
      h.appendJournal j (.put hd s)
      pure (.ref hd (Policy.estimateTokens s.utf8ByteSize))) := by
  simp [putWithHooksM, putM]

/-- `putWithHooksM` with `journal = none` and `mirror = some d` writes the redacted text to `d / toString hd`. -/
theorem putWithHooksM_mirror {m : Type → Type} [Monad m] [LawfulMonad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (texts : R (Array String)) (d : System.FilePath) (s0 : String) :
    putWithHooksM h texts none s0 (some d) = (do
      let s := Policy.redactText s0
      let hd ← h.modifyGetRef texts fun a => (a.size, a.push s)
      h.createDirAll d
      h.writeFile (d / toString hd) s
      pure (.ref hd (Policy.estimateTokens s.utf8ByteSize))) := by
  simp [putWithHooksM, putM]

/-- When `out` fits within `budget`, `excerptWithHooksM` returns `out` without storing. -/
theorem excerptWithHooksM_fits {m : Type → Type} [Monad m] [LawfulMonad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (tool : String) (budget : Nat) (texts : R (Array String))
    (journal : Option J) (out : String) (mirror : Option System.FilePath)
    (hf : VbmContext.fits budget out = true) :
    excerptWithHooksM h tool budget texts journal out mirror = pure out := by
  simp [excerptWithHooksM, excerptM_fits, hf]

/-- When `out` exceeds `budget`, `excerptWithHooksM` stores `out` via `putWithHooksM` and returns `VbmContext.excerpt`. -/
theorem excerptWithHooksM_spill {m : Type → Type} [Monad m] [LawfulMonad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (tool : String) (budget : Nat) (texts : R (Array String))
    (journal : Option J) (out : String) (mirror : Option System.FilePath)
    (hf : VbmContext.fits budget out = false) :
    excerptWithHooksM h tool budget texts journal out mirror = (do
      let whole ← putWithHooksM h texts journal out mirror
      pure (VbmContext.excerpt tool budget whole.handle out)) := by
  simp [excerptWithHooksM, excerptM_spill, hf]

/-- `environM` returns `parseEnvironBytes raw` when `readBinFile` succeeds. -/
theorem environM_ok {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    (raw : ByteArray) (path : System.FilePath)
    (htry : tryCatch (pure raw : m ByteArray) (fun _ => pure ByteArray.empty) = pure raw) :
    environM (m := m) (fun _ => pure raw) path = pure (parseEnvironBytes raw) := by
  simp [environM, htry]

/-- `environM` on `Except` falls back to `parseEnvironBytes ByteArray.empty` when reading fails. -/
theorem environM_err (e : String) (path : System.FilePath) :
    environM (m := Except String) (fun _ => .error e) path = .ok (parseEnvironBytes ByteArray.empty) := by
  rfl

/-- `environWithHooksM` delegates directly to `environM h.readBinFile`. -/
theorem environWithHooksM_eq {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m] (h : StoreHooks m R J E) :
    environWithHooksM h = environM h.readBinFile := rfl

/-- `startWithHooksM` delegates directly to `startM (environWithHooksM h) jpath key`. -/
theorem startWithHooksM_eq {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m] (h : StoreHooks m R J E) (jpath key : String) :
    startWithHooksM h jpath key = startM (environWithHooksM h) jpath key := rfl

/-- `writeBodyWithHooksM` delegates directly to `writeBodyM` with `truncateZero := (h.truncateDurable · 0)`. -/
theorem writeBodyWithHooksM_eq {m : Type → Type} [Monad m] {R : Type → Type} {J E : Type}
    (h : StoreHooks m R J E) (dir : System.FilePath) (hash body : String) :
    writeBodyWithHooksM h dir hash body =
      writeBodyM h.createDirAll h.pathExists h.readFile (h.truncateDurable · 0) h.appendDurable dir hash body := rfl

/-- When `ReasoningLog.plan` returns `none`, `recordWithHooksM` is a no-op. -/
theorem recordWithHooksM_none {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m] (h : StoreHooks m R J E)
    (c : Cfg) (j : J) (text : Option String) (tokens : Option Nat)
    (hnone : ReasoningLog.plan h.sha256Hex c.vals text tokens = none)
    (htry : tryCatch (pure () : m Unit) (fun e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") = pure ()) :
    recordWithHooksM h c j text tokens = pure () := by
  exact recordM_none h.sha256Hex (writeBodyWithHooksM h) (h.appendJournal j)
    (fun e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") c text tokens hnone htry

/-- When `ReasoningLog.plan` returns `some p` with `p.write = none`, `recordWithHooksM` appends the record without writing a body. -/
theorem recordWithHooksM_absent {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m] (h : StoreHooks m R J E)
    (c : Cfg) (j : J) (text : Option String) (tokens : Option Nat) (p : ReasoningLog.Plan)
    (hp : ReasoningLog.plan h.sha256Hex c.vals text tokens = some p)
    (hw : p.write = none) :
    recordWithHooksM h c j text tokens =
      (try h.appendJournal j p.record.toEntry
       catch e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") := by
  exact recordM_absent h.sha256Hex (writeBodyWithHooksM h) (h.appendJournal j)
    (fun e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") c text tokens p hp hw

/-- When `ReasoningLog.plan` returns `some p` with `p.write = some (hd, body)`, `recordWithHooksM` writes the body before appending the record. -/
theorem recordWithHooksM_stored {m : Type → Type} {R : Type → Type} {J E : Type}
    [Monad m] [MonadExcept E m] (h : StoreHooks m R J E)
    (c : Cfg) (j : J) (text : Option String) (tokens : Option Nat) (p : ReasoningLog.Plan) (hd body : String)
    (hp : ReasoningLog.plan h.sha256Hex c.vals text tokens = some p)
    (hw : p.write = some (hd, body)) :
    recordWithHooksM h c j text tokens =
      (try
        writeBodyWithHooksM h c.dir hd body
        h.appendJournal j p.record.toEntry
      catch e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") := by
  exact recordM_stored h.sha256Hex (writeBodyWithHooksM h) (h.appendJournal j)
    (fun e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") c text tokens p hd body hp hw

/-- Non-vacuity witnesses for `StoreHooks` wrappers on `Except String`. -/
private def sampleStoreHooks : StoreHooks (Except String) (fun α => α) Unit String where
  modifyGetRef := fun r f => .ok (f r).1
  appendJournal := fun _ _ => .ok ()
  createDirAll := fun _ => .ok ()
  writeFile := fun _ _ => .ok ()
  readBinFile := fun _ => .ok (ByteArray.mk #[75, 69, 89, 95, 65, 61, 118, 97, 108, 49, 50, 51, 52, 53, 0])
  pathExists := fun _ => .ok false
  readFile := fun _ => .ok ""
  truncateDurable := fun _ _ => .ok ()
  appendDurable := fun _ _ => .ok ()
  sha256Hex := fun _ => String.ofList (List.replicate 64 'a')
  eprintln := fun _ => .ok ()
  errToString := id

example :
    putWithHooksM sampleStoreHooks #[] none "hello" none =
      .ok (.ref 0 (Policy.estimateTokens (Policy.redactText "hello").utf8ByteSize)) := rfl

example :
    excerptWithHooksM sampleStoreHooks "python" 10 #[] none "hello" none = .ok "hello" := by
  rw [excerptWithHooksM_fits (hf := by decide +kernel)]
  rfl

example :
    environWithHooksM sampleStoreHooks =
      .ok (parseEnvironBytes (ByteArray.mk #[75, 69, 89, 95, 65, 61, 118, 97, 108, 49, 50, 51, 52, 53, 0])) := rfl

example :
    startWithHooksM sampleStoreHooks "j" "key12345" =
      .ok { dir := reasoningDir "j",
            vals := ReasoningText.secretValues
              (parseEnvironBytes (ByteArray.mk #[75, 69, 89, 95, 65, 61, 118, 97, 108, 49, 50, 51, 52, 53, 0]) ++ [("KEY", "key12345")]) } := rfl

example :
    writeBodyWithHooksM sampleStoreHooks "j.reasoning" "abc" "hi" = .ok () := rfl

example :
    recordWithHooksM sampleStoreHooks { dir := "j.reasoning", vals := [] } () none none = .ok () := rfl

/-! ## Concrete `IO` `StoreHooks` assembly and wrappers (`Lung.Store` and `Lung.Reasoning`) -/

/-- Concrete `IO` binding of `StoreHooks` over `IO.Ref`, `IO.FS`, `IO.eprintln`, and `IO.Error`,
parameterized by the journal/durable/digest ports (`appendJournal`, `truncateDurable`,
`appendDurable`, `sha256Hex`). -/
def ioStoreHooks {J : Type}
    (appendJournal : J → Entry → IO Unit)
    (truncateDurable : String → UInt64 → IO Unit)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    StoreHooks IO IO.Ref J IO.Error where
  modifyGetRef := fun r f => r.modifyGet f
  appendJournal := appendJournal
  createDirAll := IO.FS.createDirAll
  writeFile := IO.FS.writeFile
  readBinFile := IO.FS.readBinFile
  pathExists := (·.pathExists)
  readFile := IO.FS.readFile
  truncateDurable := truncateDurable
  appendDurable := appendDurable
  sha256Hex := sha256Hex
  eprintln := IO.eprintln
  errToString := toString

/-- `IO` `put` using `StoreHooks IO IO.Ref J IO.Error`. -/
def ioPut {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error)
    (texts : IO.Ref (Array String)) (journal : Option J) (s0 : String)
    (mirror : Option System.FilePath := none) : IO Payload :=
  putWithHooksM h texts journal s0 mirror

/-- `IO` `excerpt` using `StoreHooks IO IO.Ref J IO.Error`. -/
def ioExcerpt {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error)
    (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option J)
    (out : String) (mirror : Option System.FilePath := none) : IO String :=
  excerptWithHooksM h tool budget texts journal out mirror

/-- `IO` `environ` using `StoreHooks IO IO.Ref J IO.Error`. -/
def ioEnviron {J : Type} (h : StoreHooks IO IO.Ref J IO.Error) : IO (List (String × String)) :=
  environWithHooksM h

/-- `IO` `start` using `StoreHooks IO IO.Ref J IO.Error`. -/
def ioStart {J : Type} (h : StoreHooks IO IO.Ref J IO.Error) (jpath key : String) : IO Cfg :=
  startWithHooksM h jpath key

/-- `IO` `writeBody` using `StoreHooks IO IO.Ref J IO.Error`. -/
def ioWriteBody {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error) (dir : System.FilePath) (hash body : String) : IO Unit :=
  writeBodyWithHooksM h dir hash body

/-- `IO` `record` using `StoreHooks IO IO.Ref J IO.Error`. -/
def ioRecord {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error) (c : Cfg) (j : J)
    (text : Option String) (tokens : Option Nat) : IO Unit :=
  recordWithHooksM h c j text tokens

/-! ### Theorems and non-vacuity witnesses for `ioStoreHooks` and `io*` wrappers -/

theorem ioStoreHooks_appendJournal {J : Type}
    (appendJournal : J → Entry → IO Unit)
    (truncateDurable : String → UInt64 → IO Unit)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    (ioStoreHooks appendJournal truncateDurable appendDurable sha256Hex).appendJournal = appendJournal := rfl

theorem ioStoreHooks_truncateDurable {J : Type}
    (appendJournal : J → Entry → IO Unit)
    (truncateDurable : String → UInt64 → IO Unit)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    (ioStoreHooks appendJournal truncateDurable appendDurable sha256Hex).truncateDurable = truncateDurable := rfl

theorem ioStoreHooks_appendDurable {J : Type}
    (appendJournal : J → Entry → IO Unit)
    (truncateDurable : String → UInt64 → IO Unit)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    (ioStoreHooks appendJournal truncateDurable appendDurable sha256Hex).appendDurable = appendDurable := rfl

theorem ioStoreHooks_sha256Hex {J : Type}
    (appendJournal : J → Entry → IO Unit)
    (truncateDurable : String → UInt64 → IO Unit)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    (ioStoreHooks appendJournal truncateDurable appendDurable sha256Hex).sha256Hex = sha256Hex := rfl

theorem ioStoreHooks_errToString {J : Type}
    (appendJournal : J → Entry → IO Unit)
    (truncateDurable : String → UInt64 → IO Unit)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    (ioStoreHooks appendJournal truncateDurable appendDurable sha256Hex).errToString = toString := rfl

theorem ioPut_eq {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error)
    (texts : IO.Ref (Array String)) (journal : Option J) (s0 : String)
    (mirror : Option System.FilePath := none) :
    ioPut h texts journal s0 mirror = putWithHooksM h texts journal s0 mirror := rfl

theorem ioExcerpt_eq {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error)
    (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option J)
    (out : String) (mirror : Option System.FilePath := none) :
    ioExcerpt h tool budget texts journal out mirror = excerptWithHooksM h tool budget texts journal out mirror := rfl

theorem ioExcerpt_fits {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error)
    (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option J)
    (out : String) (mirror : Option System.FilePath := none)
    (hf : VbmContext.fits budget out = true) :
    ioExcerpt h tool budget texts journal out mirror = pure out := by
  simp [ioExcerpt, excerptWithHooksM, excerptM, hf]

theorem ioExcerpt_spill {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error)
    (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option J)
    (out : String) (mirror : Option System.FilePath := none)
    (hf : VbmContext.fits budget out = false) :
    ioExcerpt h tool budget texts journal out mirror = (do
      let whole ← ioPut h texts journal out mirror
      pure (VbmContext.excerpt tool budget whole.handle out)) := by
  simp [ioExcerpt, ioPut, excerptWithHooksM, excerptM, hf]

theorem ioEnviron_eq {J : Type} (h : StoreHooks IO IO.Ref J IO.Error) :
    ioEnviron h = environWithHooksM h := rfl

theorem ioStart_eq {J : Type} (h : StoreHooks IO IO.Ref J IO.Error) (jpath key : String) :
    ioStart h jpath key = startWithHooksM h jpath key := rfl

theorem ioWriteBody_eq {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error) (dir : System.FilePath) (hash body : String) :
    ioWriteBody h dir hash body = writeBodyWithHooksM h dir hash body := rfl

theorem ioRecord_eq {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error) (c : Cfg) (j : J)
    (text : Option String) (tokens : Option Nat) :
    ioRecord h c j text tokens = recordWithHooksM h c j text tokens := rfl

theorem ioRecord_none {J : Type}
    (h : StoreHooks IO IO.Ref J IO.Error) (c : Cfg) (j : J)
    (text : Option String) (tokens : Option Nat)
    (hnone : ReasoningLog.plan h.sha256Hex c.vals text tokens = none)
    (htry : tryCatch (pure () : IO Unit) (fun e => h.eprintln s!"[reasoning] not recorded: {h.errToString e}") = pure ()) :
    ioRecord h c j text tokens = pure () :=
  recordWithHooksM_none h c j text tokens hnone htry

/-- Non-vacuity witness: `ioStoreHooks` instantiates cleanly at `Unit` with `VbmContext.fits` fitting and spilling. -/
private noncomputable def sampleIoHooks : StoreHooks IO IO.Ref Unit IO.Error :=
  ioStoreHooks (fun _ _ => pure ()) (fun _ _ => pure ()) (fun _ _ => pure ()) (fun _ => "")

example : (ioStoreHooks (fun (_ : Unit) (_ : Entry) => pure ()) (fun _ _ => pure ()) (fun _ _ => pure ()) id).sha256Hex = id := rfl

example (texts : IO.Ref (Array String)) :
    ioExcerpt sampleIoHooks "python" 10 texts none "hello" none = pure "hello" :=
  ioExcerpt_fits sampleIoHooks "python" 10 texts none "hello" none (by decide +kernel)

end LungSpec.StorePlan
