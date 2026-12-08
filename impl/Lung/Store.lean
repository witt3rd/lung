import LungSpec.StorePlan
import Lung.Jnl
import Lung.Durable
/-! # The store: every text out of line (decision 0002, 0007)

Handles into an append-only store; orchestration, `StoreHooks` assembly (`ioStoreHooks`), and
`IO` wrappers for `put`, `excerpt`, and `Reasoning` (`environ`, `start`, `writeBody`, `record`)
live in `LungSpec.StorePlan`. This module only binds `Lung.Jnl.Journal` and `Lung.Durable` ports. -/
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

/-- Text that goes into the context is never refused for being big (`LungSpec.StorePlan.ioExcerpt`). -/
abbrev excerpt (tool : String) (budget : Nat) (texts : IO.Ref (Array String))
    (journal : Option Lung.Jnl.Journal) (out : String) (mirror : Option System.FilePath := none) : IO String :=
  StorePlan.ioExcerpt storeHooks tool budget texts journal out mirror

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
