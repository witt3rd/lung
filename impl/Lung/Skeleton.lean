import Lung.Runtime
import LungSpec.SkeletonPlan
/-! Walking skeleton: N stub actors under a chief/steward/crew tree, gated by the spec's
channel rule, measuring resident memory per actor. Runs `Lung.runOne`, proven to refine the spec's `runOne` (Lung.Runtime).
All decisions (`parseActors`, `topo`, `initStub`, `initialMail`, `stub`, `parseRssKB`, `whenHasMail`, `reportLines`) live in `LungSpec.SkeletonPlan`. -/
open LungSpec

def rssKB : IO Nat := do
  pure (LungSpec.SkeletonPlan.parseRssKB (← IO.FS.readFile LungSpec.SkeletonPlan.procStatusPath))

def main (args : List String) : IO Unit := do
  let N := LungSpec.SkeletonPlan.parseActors args
  let K := LungSpec.SkeletonPlan.defaultStewards
  let t := LungSpec.SkeletonPlan.topo K
  let base ← rssKB
  let crew0 := 2 + K
  let mut st : Array LungSpec.SkeletonPlan.StubState := Array.mkEmpty N
  for a in [0:N] do
    st := st.push (LungSpec.SkeletonPlan.initStub K N a)
  let mut rt : Lung.Rt LungSpec.SkeletonPlan.StubState :=
    { st := st, mail := Array.replicate N [], sys := Array.replicate N [],
      llm := Array.replicate N none, cancel := Array.replicate N false }
  st := #[]
  let built ← rssKB
  for a in [crew0:N] do
    rt := { rt with mail := rt.mail.set! a LungSpec.SkeletonPlan.initialMail }
  let mut handled := 0
  let mut busy := true
  while busy do
    busy := false
    for a in [crew0:N] do
      let hasMail ← LungSpec.SkeletonPlan.whenHasMail (rt.mail[a]!) (pure true) (pure false)
      match hasMail with
      | true =>
        busy := true
        rt := Lung.runOne LungSpec.SkeletonPlan.stub t LungSpec.SkeletonPlan.mailboxCap rt a
        handled := handled + 1
      | false => pure ()
  let after ← rssKB
  for line in LungSpec.SkeletonPlan.reportLines N handled base built after do
    IO.println line
