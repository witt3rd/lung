import ImpactGate.Risk
import ImpactGate.Learn
import ImpactGate.Table

/-!
# ImpactGate: consequence-gated autonomy, a clean-room model

Build recipe (no dependency; toolchain `leanprover/lean4:v4.35.0`, in `lean-toolchain`):

    cd lean
    lake build                                   # an `example` that does not hold stops the build
    lake build 2>&1 | grep 'depends on axioms'   # axioms of each headline theorem

Never run Lean or Lake on a workstation that forbids builds: use a build host.

* `ImpactGate/Risk.lean`: the scales, the risk function, the reserve predicate, the route,
  and the theorems of monotonicity, dominance, threshold monotonicity and totality.
* `ImpactGate/Learn.lean`: the learned record, the update rule and the learning safety theorems.
* `ImpactGate/Table.lean`: the executable table and the acceptance scenarios as `example`s.
-/
