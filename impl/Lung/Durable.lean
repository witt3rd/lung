import VbmJournal
/-! The few file and digest operations the harness itself needs, over the library's shim table (`vbm-journal`, its `native/vbm_journal.c`; trust ledger T33): lower-case hex
SHA-256 of a string, and a durable append and truncate of a file. The journal itself is `Lung.Jnl`; nothing here is lung's C. -/
namespace Lung

/-- Lower-case hex SHA-256 of the string's UTF-8 bytes. -/
def sha256Hex (s : String) : String :=
  String.fromUTF8! (VbmJournal.hexOf (VbmJournal.sha256 s.toUTF8).toList).toByteArray

/-- Append bytes to a file and make them, and the file's directory entry, durable: write, fsync, fsync of the directory. -/
def appendDurable (path : String) (bytes : ByteArray) : IO Unit := do
  VbmJournal.realWrite path bytes
  VbmJournal.realFsync path
  VbmJournal.realFsyncDir path

/-- Cut a file back to `len` bytes, durably. -/
def truncateDurable (path : String) (len : UInt64) : IO Unit := VbmJournal.realTruncate path len

end Lung
