import LungSpec.SignRead
/-! The journal's signing key and signature path (the signing itself, the file, the mac and the verdict, is the library's: `VbmJournal.driveSigned`, `VbmJournal.verdict`; `Lung.Jnl` is the caller). Signing the journal's chain head (closing the "tamper-evident, not tamper-proof" gap in docs/trust-boundary.md).

Path resolution, hex formatting, and key loading/lookup orchestration live in `LungSpec.SignRead`; this module only
binds `IO` environment/filesystem/random-bytes ports to `LungSpec.SignRead.keyPathM`, `loadKeyM`, and `keyForM`. -/

namespace Lung.Sign

def keyPath : IO System.FilePath :=
  LungSpec.SignRead.keyPathM (fun k => IO.getEnv k)

/-- The signing key, created (32 random bytes, hex, mode 0600) the first time it is needed. -/
def loadKey : IO String :=
  LungSpec.SignRead.loadKeyM
    (fun k => IO.getEnv k)
    (fun p => p.pathExists)
    IO.FS.readFile
    IO.FS.createDirAll
    (fun n => do return (← IO.getRandomBytes n.toUSize).toList)
    IO.FS.writeFile
    (fun p => IO.setAccessRights p { user := { read := true, write := true } })

/-- The key a HARNESS verifies a run's journal with: the run's own (`<home>/journal.key`, written by the agent that signed the journal, whose
`LUNG_HOME` is `<scratch>/home`: `LungSpec.WorkEnv`) when it exists, else the ambient one. A read never creates a key (`loadKey` does): a key made
by a reader could only be a different key, and the verdict would then blame the journal. -/
def keyFor (home : Option String) : IO String :=
  LungSpec.SignRead.keyForM (fun p => p.pathExists) IO.FS.readFile loadKey home

def sigPath (journal : String) : String := LungSpec.SignRead.sigPath journal

end Lung.Sign
