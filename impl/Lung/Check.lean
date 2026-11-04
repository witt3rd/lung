import Lung.Jnl
import Lung.InboxPort
import Lung.Verifier
import Lung.ClassifyTest
import Lung.Python
import Lung.JailGolden
import Lung.Native
import Lung.Members
import Lung.Ledger
import Lung.Instructions
import Lung.Llm
import Lung.Ports
import Lung.Copilot
import Lung.Store
import Lung.Instances
import Lung.SubstrateCheck
import Lung.MailboxCheck
import Lung.RefusalCheck
import Lung.RoleCheck
import Lung.FinishCheck
import Lung.RebuildCheck
import Lung.InstancesCheck
import Lung.InstructionsCheck
import Lung.RecordsCheck
import Lung.ReadingCheck
import Lung.SettleCheck
import Lung.ChiefCallsCheck
import Lung.SayCheck
import Lung.ShowCheck
import Lung.LandedCheck
import Lung.ProjectionCheck
/-! `lung-check`: the conformance suites of the ports, run by Tier 1. They live in their own binary so that the agent carries no test
code (decision 0007: a handler is exempt from the unverified ratchet only while its suite exists and passes; the suite is not part of
what the agent executes). -/

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--help" then
    IO.println "lung-check: journal, inbox and verifier conformance (incl. two broken backends each must reject), provider-error classification, the python executor, stream folding"
    return 0
  let a ← Lung.Jnl.selfTest
  let b ← Lung.InboxPort.selfTest
  let c ← Lung.Verifier.selfTest
  let d ← Lung.runClassifyTests        -- provider errors classified against recorded substrate errors
  let e ← Lung.Py.selfTest
  let f ← Lung.Native.selfTest
  let g ← Lung.Members.selfTest
  let h ← Lung.Ledger.selfTest
  let i ← Lung.Instructions.selfTest
  let k ← Lung.Llm.selfTest
  let l ← Lung.Ports.selfTest
  let m ← Lung.Copilot.selfTest
  let n ← Lung.Store.selfTest
  let o ← Lung.Instances.selfTest
  let q ← Lung.SubstrateCheck.selfTest
  let r ← Lung.MailboxCheck.selfTest
  let s ← Lung.RefusalCheck.selfTest
  let t ← Lung.RoleCheck.selfTest
  let u ← Lung.JailGolden.selfTest
  let w ← Lung.FinishCheck.selfTest
  let v ← Lung.RebuildCheck.selfTest
  let instances ← Lung.InstancesCheck.selfTest
  if instances != 0 then return 1
  let instructions ← Lung.InstructionsCheck.selfTest
  if instructions != 0 then return 1
  let x ← Lung.RecordsCheck.selfTest
  let y ← Lung.ReadingCheck.selfTest
  let z ← Lung.SettleCheck.selfTest
  let z2 ← Lung.ChiefCallsCheck.selfTest
  let z3 ← Lung.SayCheck.selfTest
  let z4 ← Lung.ShowCheck.selfTest
  let z5 ← Lung.LandedCheck.selfTest
  let z6 ← Lung.ProjectionCheck.selfTest
  return if a == 0 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0 && g == 0 && h == 0 && i == 0 && k == 0 && l == 0 && m == 0 && n == 0 && o == 0 && q == 0 && r == 0 && s == 0 && t == 0 && u == 0 && w == 0 && v == 0 && x == 0 && y == 0 && z == 0 && z2 == 0 && z3 == 0 && z4 == 0 && z5 == 0 && z6 == 0 then 0 else 1
