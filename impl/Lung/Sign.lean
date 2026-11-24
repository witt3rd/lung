/-! The journal's signing key and signature path (the signing itself, the file, the mac and the verdict, is the library's: `VbmJournal.driveSigned`, `VbmJournal.verdict`; `Lung.Jnl` is the caller). Signing the journal's chain head (closing the "tamper-evident, not tamper-proof" gap in docs/trust-boundary.md).

The hash chain makes an edit, a deletion or a reordering of *some* records detectable, but anyone who can write the file can
rebuild a consistent chain, or cut the journal back to an earlier point. So the head is signed: after every append the
journal's `.sig` file records `{index, head, mac}` where `mac = HMAC-SHA256(key, "index:head")` and the key is a secret
in the lung home directory (mode 0600, hidden from the agent's jail, never in a repo). Verification fails closed on a bad mac, on
a journal cut back *below* the signed index, and on a chain whose hash at the signed index is not the signed head. Records
after the signed index (a crash between the append and the signature update) are an *unsigned tail*: reported, accepted. A
journal with no `.sig` is refused by default (`--no-sig` allows unsigned fixtures for tests).

Not covered: someone who has the key can re-sign (the key is the root of trust); a journal can be deleted whole. The
signature is not an append-only log anchored elsewhere. -/
open Lean

namespace Lung.Sign

def keyPath : IO System.FilePath := do
  let home := (← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")
  pure (System.FilePath.mk home / "journal.key")

/-- The signing key, created (32 random bytes, hex, mode 0600) the first time it is needed. -/
def loadKey : IO String := do
  let p ← keyPath
  if ← p.pathExists then return (← IO.FS.readFile p).trimAscii.toString
  IO.FS.createDirAll (p.parent.getD ".")
  let bytes ← IO.getRandomBytes 32
  let hex := String.join (bytes.toList.map fun b => (if b.toNat < 16 then "0" else "") ++ (Nat.toDigits 16 b.toNat |> String.ofList))
  IO.FS.writeFile p ""                                   -- create, restrict, only then write the secret
  IO.setAccessRights p { user := { read := true, write := true } }
  IO.FS.writeFile p hex
  pure hex

/-- The key a HARNESS verifies a run's journal with: the run's own (`<home>/journal.key`, written by the agent that signed the journal, whose
`LUNG_HOME` is `<scratch>/home`: `LungSpec.WorkEnv`) when it exists, else the ambient one. A read never creates a key (`loadKey` does): a key made
by a reader could only be a different key, and the verdict would then blame the journal. -/
def keyFor (home : Option String) : IO String := do
  if let some h := home then
    let p := System.FilePath.mk h / "journal.key"
    if ← p.pathExists then return (← IO.FS.readFile p).trimAscii.toString
  loadKey

def sigPath (journal : String) : String := journal ++ ".sig"

end Lung.Sign
