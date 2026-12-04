import LungSpec.StorePlan
import Lung.Jnl
import Lung.Durable
/-! # The store: every text out of line (decision 0002, 0007)

Handles into an append-only store; orchestration of `put`, `excerpt`, and `Reasoning` (`start`,
`writeBody`, `record`) lives in `LungSpec.StorePlan`. This module only binds `IO.Ref`,
`Lung.Jnl.Journal`, `IO.FS`, `Lung.Durable`, and `/proc/self/environ` ports. -/
open LungSpec

namespace Lung.Store

/-- Store a text: redacted, appended, recorded in the journal first. Returns its handle and estimated size. -/
def put (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (s0 : String) (mirror : Option System.FilePath := none) : IO Payload :=
  StorePlan.putM
    (fun s => texts.modifyGet fun a => (a.size, a.push s))
    (fun h s => match journal with | some j => j.append (.put h s) | none => pure ())
    (fun d h s => do IO.FS.createDirAll d; IO.FS.writeFile (d / toString h) s)
    journal.isSome mirror s0

/-- Text that goes into the context is never refused for being big (`LungSpec.StorePlan.excerptM`). -/
def excerpt (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (out : String) (mirror : Option System.FilePath := none) : IO String :=
  StorePlan.excerptM (put texts journal · mirror) tool budget out

end Lung.Store

/-! ## The reasoning log's handler (decision 0021; lives in the store's module): binds OS ports to `LungSpec.StorePlan`. Suite: `Lung.ReasoningCheck`. -/

namespace Lung
open LungSpec

namespace Reasoning

abbrev Cfg := StorePlan.Cfg

/-- This process's environment as name and value pairs (`/proc/self/environ`: Linux; unreadable is empty). -/
def environ : IO (List (String × String)) := do
  let raw ← try IO.FS.readBinFile "/proc/self/environ" catch _ => pure ByteArray.empty
  pure (StorePlan.parseEnvironBytes raw)

/-- The record-keeping of a run with this journal and key (`LungSpec.StorePlan.startM`). -/
def start (jpath key : String) : IO Cfg :=
  StorePlan.startM environ jpath key

/-- Write a body at `dir/<hash>` (`LungSpec.StorePlan.writeBodyM`). -/
def writeBody (dir : System.FilePath) (hash body : String) : IO Unit :=
  StorePlan.writeBodyM IO.FS.createDirAll (·.pathExists) IO.FS.readFile (Lung.truncateDurable · 0) Lung.appendDurable dir hash body

/-- After a reply: plan, write the file, then the record naming it (`LungSpec.StorePlan.recordM`). -/
def record (c : Cfg) (j : Lung.Jnl.Journal) (text : Option String) (tokens : Option Nat) : IO Unit :=
  StorePlan.recordM Lung.sha256Hex writeBody j.append (fun e => IO.eprintln s!"[reasoning] not recorded: {e}") c text tokens

end Reasoning

end Lung
