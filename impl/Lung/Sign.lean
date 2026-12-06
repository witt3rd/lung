import LungSpec.SignRead
/-! The journal's signing key and signature path (the signing itself, the file, the mac and the verdict, is the library's: `VbmJournal.driveSigned`, `VbmJournal.verdict`; `Lung.Jnl` is the caller). Signing the journal's chain head (closing the "tamper-evident, not tamper-proof" gap in docs/trust-boundary.md).

Path resolution, hex formatting, key loading/lookup orchestration, and `IO` port binding live in `LungSpec.SignRead`;
this module only re-exports `ioKeyPath`, `ioLoadKey`, `ioKeyFor`, and `sigPath`. -/

namespace Lung.Sign

abbrev keyPath : IO System.FilePath :=
  LungSpec.SignRead.ioKeyPath

/-- The signing key, created (32 random bytes, hex, mode 0600) the first time it is needed. -/
abbrev loadKey : IO String :=
  LungSpec.SignRead.ioLoadKey

/-- The key a HARNESS verifies a run's journal with: the run's own (`<home>/journal.key`, written by the agent that signed the journal, whose
`LUNG_HOME` is `<scratch>/home`: `LungSpec.WorkEnv`) when it exists, else the ambient one. A read never creates a key (`loadKey` does): a key made
by a reader could only be a different key, and the verdict would then blame the journal. -/
abbrev keyFor : Option String → IO String :=
  LungSpec.SignRead.ioKeyFor

abbrev sigPath : String → String :=
  LungSpec.SignRead.sigPath

end Lung.Sign
