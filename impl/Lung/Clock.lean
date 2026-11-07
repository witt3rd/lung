import Std.Time
/-! The wall clock, in milliseconds since the Unix epoch, read from the Lean runtime (`Std.Time.Timestamp`, what `Lung.Instances` and
`Lung.Interp.callModel` already use) instead of spawning `date` and parsing the tool's text (docs/trust-ledger.md T04, T13):
one definition for every handler that needs the time. Unverified: a boundary (the host's clock), never a decision. -/
namespace Lung

/-- Milliseconds since the Unix epoch (the same number `date +%s%3N` printed). -/
def Clock.nowMs : IO Nat := do
  pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

end Lung
