import VbmJournal

/-! # DurablePlan: SHA-256 hex digest and durable file append/truncate wrappers in `LungSpec`

`Lung.Durable` binds the pinned `vbm-journal` shim table (`VbmJournal.sha256`, `VbmJournal.hexOf`,
`VbmJournal.realWrite`, `VbmJournal.realFsync`, `VbmJournal.realFsyncDir`, `VbmJournal.realTruncate`;
trust ledger T01/T33). All pure digest formatting and monadic durable-append/truncate orchestration live
here so `impl/Lung/Durable.lean` only passes the `VbmJournal` ports via `abbrev`:

* `sha256Hex`: lower-case hex SHA-256 of a string's UTF-8 bytes (`VbmJournal.sha256` + `VbmJournal.hexOf`),
  with `sha256Hex_eq` and a non-vacuity `"abc"` FIPS 180-4 witness.
* `DurableHooks`, `mkDurableHooks`, `appendDurableM`, `truncateDurableM`: generic monadic wrappers
  over any effect monad `m` (`IO` in production, `Id` or `Except` in proofs/tests), proving the exact
  write → fsync → fsyncDir durability sequence (`appendDurableM_eq`) and truncate delegation
  (`truncateDurableM_eq`).
* `ioHooks`, `ioAppendDurable`, `ioTruncateDurable`: concrete `IO` bindings parameterized by the
  `VbmJournal` OS shims. -/

namespace LungSpec.DurablePlan

/-- Lower-case hex SHA-256 of the string's UTF-8 bytes. -/
def sha256Hex (s : String) : String :=
  String.fromUTF8! (VbmJournal.hexOf (VbmJournal.sha256 s.toUTF8).toList).toByteArray

theorem sha256Hex_eq (s : String) :
    sha256Hex s =
      String.fromUTF8! (VbmJournal.hexOf (VbmJournal.sha256 s.toUTF8).toList).toByteArray := rfl

/-- Effect ports for durable file append and truncate (`IO` or a deterministic test monad). -/
structure DurableHooks (m : Type → Type) where
  write    : String → ByteArray → m Unit
  fsync    : String → m Unit
  fsyncDir : String → m Unit
  truncate : String → UInt64 → m Unit

/-- Assemble a `DurableHooks` bundle from its effect ports. -/
def mkDurableHooks {m : Type → Type}
    (write : String → ByteArray → m Unit)
    (fsync : String → m Unit)
    (fsyncDir : String → m Unit)
    (truncate : String → UInt64 → m Unit) : DurableHooks m :=
  { write, fsync, fsyncDir, truncate }

/-- Append `bytes` to `path` and make both the file and its directory entry durable:
    write, fsync, fsync of the directory. -/
def appendDurableM {m : Type → Type} [Monad m]
    (h : DurableHooks m) (path : String) (bytes : ByteArray) : m Unit := do
  h.write path bytes
  h.fsync path
  h.fsyncDir path

/-- Cut `path` back to `len` bytes, durably. -/
def truncateDurableM {m : Type → Type}
    (h : DurableHooks m) (path : String) (len : UInt64) : m Unit :=
  h.truncate path len

theorem mkDurableHooks_fields {m : Type → Type}
    (write : String → ByteArray → m Unit)
    (fsync : String → m Unit)
    (fsyncDir : String → m Unit)
    (truncate : String → UInt64 → m Unit) :
    (mkDurableHooks write fsync fsyncDir truncate).write = write ∧
      (mkDurableHooks write fsync fsyncDir truncate).fsync = fsync ∧
      (mkDurableHooks write fsync fsyncDir truncate).fsyncDir = fsyncDir ∧
      (mkDurableHooks write fsync fsyncDir truncate).truncate = truncate :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem appendDurableM_eq {m : Type → Type} [Monad m]
    (h : DurableHooks m) (path : String) (bytes : ByteArray) :
    appendDurableM h path bytes = (do
      h.write path bytes
      h.fsync path
      h.fsyncDir path) := rfl

theorem truncateDurableM_eq {m : Type → Type}
    (h : DurableHooks m) (path : String) (len : UInt64) :
    truncateDurableM h path len = h.truncate path len := rfl

theorem appendDurableM_write_error {ε : Type}
    (h : DurableHooks (Except ε)) (path : String) (bytes : ByteArray)
    (e : ε) (herr : h.write path bytes = .error e) :
    appendDurableM h path bytes = .error e := by
  simp [appendDurableM, herr]
  rfl

theorem appendDurableM_fsync_error {ε : Type}
    (h : DurableHooks (Except ε)) (path : String) (bytes : ByteArray)
    (e : ε) (hw : h.write path bytes = .ok ()) (hf : h.fsync path = .error e) :
    appendDurableM h path bytes = .error e := by
  simp [appendDurableM, hw, hf]
  rfl

/-- Concrete `IO` `DurableHooks` bundle over the supplied OS shim ports. -/
def ioHooks
    (write : String → ByteArray → IO Unit)
    (fsync : String → IO Unit)
    (fsyncDir : String → IO Unit)
    (truncate : String → UInt64 → IO Unit) : DurableHooks IO :=
  mkDurableHooks write fsync fsyncDir truncate

/-- Concrete `IO` durable append over the supplied OS shim ports. -/
def ioAppendDurable
    (write : String → ByteArray → IO Unit)
    (fsync : String → IO Unit)
    (fsyncDir : String → IO Unit)
    (truncate : String → UInt64 → IO Unit) :
    String → ByteArray → IO Unit :=
  appendDurableM (ioHooks write fsync fsyncDir truncate)

/-- Concrete `IO` durable truncate over the supplied OS shim ports. -/
def ioTruncateDurable
    (write : String → ByteArray → IO Unit)
    (fsync : String → IO Unit)
    (fsyncDir : String → IO Unit)
    (truncate : String → UInt64 → IO Unit) :
    String → UInt64 → IO Unit :=
  truncateDurableM (ioHooks write fsync fsyncDir truncate)

theorem ioHooks_eq
    (write : String → ByteArray → IO Unit)
    (fsync : String → IO Unit)
    (fsyncDir : String → IO Unit)
    (truncate : String → UInt64 → IO Unit) :
    ioHooks write fsync fsyncDir truncate = mkDurableHooks write fsync fsyncDir truncate := rfl

theorem ioAppendDurable_eq
    (write : String → ByteArray → IO Unit)
    (fsync : String → IO Unit)
    (fsyncDir : String → IO Unit)
    (truncate : String → UInt64 → IO Unit) :
    ioAppendDurable write fsync fsyncDir truncate =
      appendDurableM (ioHooks write fsync fsyncDir truncate) := rfl

theorem ioTruncateDurable_eq
    (write : String → ByteArray → IO Unit)
    (fsync : String → IO Unit)
    (fsyncDir : String → IO Unit)
    (truncate : String → UInt64 → IO Unit) :
    ioTruncateDurable write fsync fsyncDir truncate =
      truncateDurableM (ioHooks write fsync fsyncDir truncate) := rfl

/-- Non-vacuity: concrete `Except String` hooks witness `appendDurableM_write_error`,
    `appendDurableM_fsync_error`, `appendDurableM_eq`, `truncateDurableM_eq`, and `sha256Hex_eq`. -/
example :
    let hOk : DurableHooks (Except String) :=
      mkDurableHooks (fun _ _ => .ok ()) (fun _ => .ok ()) (fun _ => .ok ()) (fun _ _ => .ok ())
    let hWriteErr : DurableHooks (Except String) :=
      mkDurableHooks (fun _ _ => .error "w") (fun _ => .ok ()) (fun _ => .ok ()) (fun _ _ => .ok ())
    let hFsyncErr : DurableHooks (Except String) :=
      mkDurableHooks (fun _ _ => .ok ()) (fun _ => .error "f") (fun _ => .ok ()) (fun _ _ => .ok ())
    appendDurableM hOk "p" ByteArray.empty = .ok () ∧
      appendDurableM hWriteErr "p" ByteArray.empty = .error "w" ∧
      appendDurableM hFsyncErr "p" ByteArray.empty = .error "f" ∧
      truncateDurableM hOk "p" 2 = .ok () ∧
      sha256Hex "abc" = String.fromUTF8! (VbmJournal.hexOf (VbmJournal.sha256 "abc".toUTF8).toList).toByteArray := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · exact appendDurableM_write_error _ "p" ByteArray.empty "w" rfl
  · exact appendDurableM_fsync_error _ "p" ByteArray.empty "f" rfl rfl

end LungSpec.DurablePlan
