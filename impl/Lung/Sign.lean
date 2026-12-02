import LungSpec.SignRead
/-! The journal's signing key and signature path (the signing itself, the file, the mac and the verdict, is the library's: `VbmJournal.driveSigned`, `VbmJournal.verdict`; `Lung.Jnl` is the caller). Signing the journal's chain head (closing the "tamper-evident, not tamper-proof" gap in docs/trust-boundary.md).

Pure path resolution (`LungSpec.SignRead.keyPathOf`, `keyPathFor`, `sigPath`) and byte-to-hex formatting
(`LungSpec.SignRead.hexOfBytes`) live in `LungSpec.SignRead`; this module only reads the environment/filesystem
and creates/writes the mode-0600 key file. -/
open Lean

namespace Lung.Sign

def keyPath : IO System.FilePath :=
  return LungSpec.SignRead.keyPathOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")

/-- The signing key, created (32 random bytes, hex, mode 0600) the first time it is needed. -/
def loadKey : IO String := do
  let p ← keyPath
  if ← p.pathExists then return (← IO.FS.readFile p).trimAscii.toString
  IO.FS.createDirAll (p.parent.getD ".")
  let bytes ← IO.getRandomBytes 32
  let hex := LungSpec.SignRead.hexOfBytes bytes.toList
  IO.FS.writeFile p ""                                   -- create, restrict, only then write the secret
  IO.setAccessRights p { user := { read := true, write := true } }
  IO.FS.writeFile p hex
  pure hex

/-- The key a HARNESS verifies a run's journal with: the run's own (`<home>/journal.key`, written by the agent that signed the journal, whose
`LUNG_HOME` is `<scratch>/home`: `LungSpec.WorkEnv`) when it exists, else the ambient one. A read never creates a key (`loadKey` does): a key made
by a reader could only be a different key, and the verdict would then blame the journal. -/
def keyFor (home : Option String) : IO String := do
  if let some p := LungSpec.SignRead.keyPathFor home then
    if ← p.pathExists then return (← IO.FS.readFile p).trimAscii.toString
  loadKey

def sigPath (journal : String) : String := LungSpec.SignRead.sigPath journal

end Lung.Sign
