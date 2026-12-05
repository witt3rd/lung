import LungSpec.StorePlan
import Lung.Jnl
import Lung.Durable
/-! # The store: every text out of line (decision 0002, 0007)

Handles into an append-only store; orchestration and hook wrappers for `put`, `excerpt`, and
`Reasoning` (`environ`, `start`, `writeBody`, `record`) live in `LungSpec.StorePlan`. This module
only binds `IO.Ref`, `Lung.Jnl.Journal`, `IO.FS`, `Lung.Durable`, and `/proc/self/environ` ports. -/
open LungSpec

private def storeHooks : StorePlan.StoreHooks IO IO.Ref Lung.Jnl.Journal IO.Error where
  modifyGetRef := fun r f => r.modifyGet f
  appendJournal := fun j entry => j.append entry
  createDirAll := IO.FS.createDirAll
  writeFile := IO.FS.writeFile
  readBinFile := IO.FS.readBinFile
  pathExists := (·.pathExists)
  readFile := IO.FS.readFile
  truncateDurable := Lung.truncateDurable
  appendDurable := Lung.appendDurable
  sha256Hex := Lung.sha256Hex
  eprintln := IO.eprintln
  errToString := toString

namespace Lung.Store

/-- Store a text: redacted, appended, recorded in the journal first. Returns its handle and estimated size. -/
def put (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (s0 : String) (mirror : Option System.FilePath := none) : IO Payload :=
  StorePlan.putWithHooksM storeHooks texts journal s0 mirror

/-- Text that goes into the context is never refused for being big (`LungSpec.StorePlan.excerptWithHooksM`). -/
def excerpt (tool : String) (budget : Nat) (texts : IO.Ref (Array String)) (journal : Option Lung.Jnl.Journal) (out : String) (mirror : Option System.FilePath := none) : IO String :=
  StorePlan.excerptWithHooksM storeHooks tool budget texts journal out mirror

end Lung.Store

/-! ## The reasoning log's handler (decision 0021; lives in the store's module): binds OS ports to `LungSpec.StorePlan`. Suite: `Lung.ReasoningCheck`. -/

namespace Lung
open LungSpec

namespace Reasoning

abbrev Cfg := StorePlan.Cfg

/-- This process's environment as name and value pairs (`/proc/self/environ`: Linux; unreadable is empty). -/
def environ : IO (List (String × String)) :=
  StorePlan.environWithHooksM storeHooks

/-- The record-keeping of a run with this journal and key (`LungSpec.StorePlan.startWithHooksM`). -/
def start (jpath key : String) : IO Cfg :=
  StorePlan.startWithHooksM storeHooks jpath key

/-- Write a body at `dir/<hash>` (`LungSpec.StorePlan.writeBodyWithHooksM`). -/
def writeBody (dir : System.FilePath) (hash body : String) : IO Unit :=
  StorePlan.writeBodyWithHooksM storeHooks dir hash body

/-- After a reply: plan, write the file, then the record naming it (`LungSpec.StorePlan.recordWithHooksM`). -/
def record (c : Cfg) (j : Lung.Jnl.Journal) (text : Option String) (tokens : Option Nat) : IO Unit :=
  StorePlan.recordWithHooksM storeHooks c j text tokens

end Reasoning

end Lung
