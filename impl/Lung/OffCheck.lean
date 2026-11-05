import LungSpec
/-! # `stop-all`'s targets against real index rows and real paths (`LungSpec.Off.stopTargets`)

The theorems of `LungSpec.Off` say a target is running, unretired and below the directory, and that each is reached by a plain `stop`. They cannot say that `/c/lung2` is not below `/c/lung`:
the strings' prefix test does not reduce in the kernel. This suite runs that one case family on rows shaped like the index's. The oracle is the plain meaning of a path (a sibling directory
is not a member), not the definition's own text. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OffCheck
open LungSpec LungSpec.Off LungSpec.Instances

def inst (id journal : String) : Instance := { id, role := "steward", journal, inbox := journal ++ ".inbox", started := 0 }

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[off] {m}"
  for (d, j, want) in [("/c/lung", "/c/lung/steward-1.journal", true), ("/c/lung/", "/c/lung/stewards/7/crew.journal", true), ("/c/lung", "/c/lung2/steward-1.journal", false),
                       ("/c/lung", "/c/lung", false), ("/c/lung", "/c/other/steward-1.journal", false), ("/c/lung//", "/c/lung/a.journal", true)] do
    if underDir d j != want then fail s!"underDir {d} {j}"; bad := bad + 1
  let rows : Rows := [(inst "chief-1" "/c/lung/chief.journal", true), (inst "steward-2" "/c/lung/steward-2.journal", true), (inst "steward-3" "/c/lung/steward-3.journal", false),
                      (inst "steward-4" "/c/lung/steward-4.journal", true), (inst "steward-5" "/c/lung2/steward-5.journal", true), (inst "solo-6" "/x/solo.journal", true)]
  let ids := (stopTargets "/c/lung" (fun id => id == "steward-4") rows).map (·.id)
  if ids != ["chief-1", "steward-2"] then fail s!"stopTargets: {ids}"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OffCheck
