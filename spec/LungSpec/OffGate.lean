import LungSpec.Off
import LungSpec.MemberPlan
/-! # The spawn boundary of the off switch, on the two plans that start members: a core statement

Core: this module imports no fleet. `Off.spawnAllowed` says when a verb that would start members may go on, and the two gates that read it over a plan live here beside the
core records they read (`LungSpec.Off`), so that what they say is a theorem of the core and the fleet's modules only use it:

* **A steward's call** (`fleetGate`): a plan that would start a process is answered, when the switch is set, with the spec's refusal text instead (`fleetGate_off`). The gate
  reads only how many processes a plan starts, so this module names no steward and no plan record of any fleet's.
* **A chief's verb** (`chiefGate`): the same for a plan with a `start` field: only its reply stays, shown as the refusal (`chiefGate_off`, `chiefGate_on`), the reply itself is
  untouched (`chiefGate_reply`), and a plan that starts nothing is left exactly as it is (`chiefGate_no_start`).

`MemberPlan.Plan` is the core's plan record, generic in its reply, state, record and note priority: a plan names no fleet, and neither does this module. The fleet's
`ChiefPlan` instantiates it with its own reply, state and records. -/
