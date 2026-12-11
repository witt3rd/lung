import LungSpec.StorePlan
import LungSpec.ToolSpill
import Lung.Jnl
import Lung.Durable
/-! # The store: every text out of line (decision 0002, 0007)

Handles into an append-only store; orchestration, `StoreHooks` assembly (`ioStoreHooks`), and
`IO` wrappers for `put` and `Reasoning` (`environ`, `start`, `writeBody`, `record`) live in
`LungSpec.StorePlan`, while profile-configurable tool-result spill, `recallPreview`, and
`Policy.redactText` redaction live in `LungSpec.ToolSpill`. This module only binds
`Lung.Jnl.Journal` and `Lung.Durable` ports. -/
open LungSpec

private abbrev storeHooksWith (append : Lung.Jnl.Journal → Entry → IO Unit) :
    StorePlan.StoreHooks IO IO.Ref Lung.Jnl.Journal IO.Error :=
  StorePlan.ioStoreHooks
    append
    Lung.truncateDurable
    Lung.appendDurable
    Lung.sha256Hex

private abbrev storeHooks : StorePlan.StoreHooks IO IO.Ref Lung.Jnl.Journal IO.Error :=
  storeHooksWith Lung.Jnl.Journal.append

namespace Lung.Store

/-- Store a text using a custom journal `append` callback (used for live NDJSON streaming). -/
abbrev putWith (append : Lung.Jnl.Journal → Entry → IO Unit)
    (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (s0 : String)
    (mirror : Option System.FilePath := none) : IO Payload :=
  StorePlan.ioPut (storeHooksWith append) texts journal s0 mirror

/-- Store a text: redacted, appended, recorded in the journal first. Returns its handle and estimated size. -/
abbrev put (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (s0 : String)
    (mirror : Option System.FilePath := none) : IO Payload :=
  putWith Lung.Jnl.Journal.append texts journal s0 mirror

/-- Spill or inline a tool output using a custom journal `append` callback and `LungSpec.ToolSpill.spillM`:
applies `Policy.redactText`, checks `ToolSpill.effectiveBudget pol`, and stores out of line on spill. -/
abbrev spillWith (append : Lung.Jnl.Journal → Entry → IO Unit)
    (pol : ToolSpill.SpillPolicy) (tool : String) (texts : IO.Ref (Array String))
    (journal : Option Lung.Jnl.Journal) (rawOut : String)
    (mirror : Option System.FilePath := none) : IO ToolSpill.SpillOutcome :=
  ToolSpill.spillM (fun s => do pure (← putWith append texts journal s mirror).handle) pol tool rawOut

/-- Spill or inline a tool output using `LungSpec.ToolSpill.spillM` and `Policy.redactText`. -/
abbrev spill (pol : ToolSpill.SpillPolicy) (tool : String) (texts : IO.Ref (Array String))
    (journal : Option Lung.Jnl.Journal) (rawOut : String)
    (mirror : Option System.FilePath := none) : IO ToolSpill.SpillOutcome :=
  spillWith Lung.Jnl.Journal.append pol tool texts journal rawOut mirror

/-- Render a redacted recall preview (`LungSpec.ToolSpill.recallPreview`) for a stored handle
under a profile-configured `ToolSpill.SpillPolicy`. -/
abbrev recallPreview (tool : String) (pol : ToolSpill.SpillPolicy)
    (handle : VbmContext.Handle) (rawOut : String) : String :=
  ToolSpill.recallPreview tool (ToolSpill.effectiveBudget pol) handle rawOut

/-- Excerpt a tool output under a profile-configured `ToolSpill.SpillPolicy`, redacting both
stored text and context preview via `Policy.redactText`. -/
abbrev excerptWithPolicy (pol : ToolSpill.SpillPolicy) (tool : String) (texts : IO.Ref (Array String))
    (journal : Option Lung.Jnl.Journal) (out : String) (mirror : Option System.FilePath := none) : IO String := do
  pure (← spill pol tool texts journal out mirror).contextText

/-- Text that goes into the context is never refused for being big (`LungSpec.ToolSpill.spillM`
with `Policy.redactText` and `recallPreview`). -/
abbrev excerpt (tool : String) (budget : Nat) (texts : IO.Ref (Array String))
    (journal : Option Lung.Jnl.Journal) (out : String) (mirror : Option System.FilePath := none) : IO String :=
  excerptWithPolicy { spillBytes := some budget, ctxLimit := 0 } tool texts journal out mirror

end Lung.Store

/-! ## The reasoning log's handler (decision 0021; lives in the store's module): binds OS ports to `LungSpec.StorePlan`. Suite: `Lung.ReasoningCheck`. -/

namespace Lung
open LungSpec

namespace Reasoning

abbrev Cfg := StorePlan.Cfg

/-- This process's environment as name and value pairs (`/proc/self/environ`: Linux; unreadable is empty). -/
abbrev environ : IO (List (String × String)) :=
  StorePlan.ioEnviron storeHooks

/-- The record-keeping of a run with this journal and key (`LungSpec.StorePlan.ioStart`). -/
abbrev start : String → String → IO Cfg :=
  StorePlan.ioStart storeHooks

/-- Write a body at `dir/<hash>` (`LungSpec.StorePlan.ioWriteBody`). -/
abbrev writeBody : System.FilePath → String → String → IO Unit :=
  StorePlan.ioWriteBody storeHooks

/-- After a reply: plan, write the file, then the record naming it (`LungSpec.StorePlan.ioRecord`). -/
abbrev record : Cfg → Lung.Jnl.Journal → Option String → Option Nat → IO Unit :=
  StorePlan.ioRecord storeHooks

end Reasoning

end Lung
