import VbmJournal
import LungSpec.DurablePlan
/-! The few file and digest operations the harness itself needs, over the library's shim table (`vbm-journal`, its `native/vbm_journal.c`; trust ledger T33): lower-case hex
SHA-256 of a string, and a durable append and truncate of a file. The journal itself is `Lung.Jnl`; nothing here is lung's C. All wrapper orchestration lives in `LungSpec.DurablePlan`. -/
namespace Lung

/-- Lower-case hex SHA-256 of the string's UTF-8 bytes. -/
abbrev sha256Hex : String → String :=
  LungSpec.DurablePlan.sha256Hex

/-- Append bytes to a file and make them, and the file's directory entry, durable: write, fsync, fsync of the directory. -/
abbrev appendDurable : String → ByteArray → IO Unit :=
  LungSpec.DurablePlan.ioAppendDurable
    VbmJournal.realWrite VbmJournal.realFsync VbmJournal.realFsyncDir VbmJournal.realTruncate

/-- Cut a file back to `len` bytes, durably. -/
abbrev truncateDurable : String → UInt64 → IO Unit :=
  LungSpec.DurablePlan.ioTruncateDurable
    VbmJournal.realWrite VbmJournal.realFsync VbmJournal.realFsyncDir VbmJournal.realTruncate

end Lung
