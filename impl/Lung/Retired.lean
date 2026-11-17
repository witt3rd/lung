/-! # Retired commands and roles (decision 0049)

The chief and the steward, with their principal's channel (`resolve`, `away`, `grant`, `wake`), were retired on 2026-11-17: the wrong model (one agent core, a role is a profile; decision 0006). A command or role that
names them is refused here, in words, with the exit code of a usage error. The text carries no decision. -/
namespace Lung.Retired

/-- Refuse a retired command: say so, and exit 2 (a usage error). -/
def refuse (what : String) : IO UInt32 := do
  IO.eprintln s!"lung-agent {what}: retired with the chief and the steward (decision 0049)"
  pure 2

/-- The error of a retired role (`LUNG_ROLE=chief` or `steward`). -/
def role (what : String) : IO.Error := IO.userError s!"the {what} role is retired (decision 0049): run a solo agent"

end Lung.Retired
