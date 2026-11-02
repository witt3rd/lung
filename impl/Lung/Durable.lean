/-! Trusted substrate binding: durable journal appends and SHA-256 (`substrate/journal.c`,
docs/trust-boundary.md). UNVERIFIED. -/
namespace Lung

/-- Append a complete line (ending in `\n`) with one write and an fsync. -/
@[extern "lung_journal_append"]
opaque journalAppend (path : @& String) (line : @& String) : IO Unit

/-- Cut a journal back to `len` bytes, durably (drop a torn tail). -/
@[extern "lung_journal_truncate"]
opaque journalTruncate (path : @& String) (len : UInt64) : IO Unit

/-- Lower-case hex SHA-256 of the string's UTF-8 bytes. -/
@[extern "lung_sha256_hex"]
opaque sha256Hex (s : @& String) : String

/-- Lower-case hex HMAC-SHA-256 (RFC 2104) of `msg` under `key`. -/
@[extern "lung_hmac_sha256_hex"]
opaque hmacSha256Hex (key : @& String) (msg : @& String) : String

end Lung
