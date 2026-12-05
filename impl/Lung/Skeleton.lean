import Lung.Runtime
import LungSpec.SkeletonPlan
/-! Walking skeleton: N stub actors under a chief/steward/crew tree, gated by the spec's
channel rule, measuring resident memory per actor. Runs `Lung.runOne`, proven to refine the spec's `runOne` (Lung.Runtime).
All orchestration and decisions live in `LungSpec.SkeletonPlan`. -/
open LungSpec

abbrev rssKB : IO Nat :=
  LungSpec.SkeletonPlan.rssKBM (fun p => IO.FS.readFile ⟨p⟩)

abbrev main (args : List String) : IO Unit :=
  LungSpec.SkeletonPlan.runSkeletonM
    (fun p => IO.FS.readFile ⟨p⟩)
    IO.println
    (fun st N =>
      { st := st, mail := Array.replicate N [], sys := Array.replicate N [],
        llm := Array.replicate N none, cancel := Array.replicate N false })
    (fun rt a m => { rt with mail := rt.mail.set! a m })
    (fun rt a => rt.mail[a]!)
    (fun rt a => Lung.runOne LungSpec.SkeletonPlan.stub (LungSpec.SkeletonPlan.topo LungSpec.SkeletonPlan.defaultStewards) LungSpec.SkeletonPlan.mailboxCap rt a)
    args
