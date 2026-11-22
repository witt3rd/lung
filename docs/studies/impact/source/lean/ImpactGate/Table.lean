import ImpactGate.Risk
import ImpactGate.Learn

/-!
# A small executable table, and the acceptance scenarios that can be checked by `decide`

The scenario ids (`A1` ...) are those of the brief. Run `lake build`: an `example` that
fails to hold stops the build, and the `#eval` blocks print the tables.
-/

namespace Gate

/-- A sample policy: classes 1 to 4 are reserved (1 credentials and authorization, 2 a rule
of the product, 3 a data change that is not purely additive, 4 a commitment of people
or money); class 5 is an ordinary class. A delegate may answer what is not floored. -/
def samplePolicy : Policy := { reserved := fun k => decide (1 ≤ k ∧ k ≤ 4), delegateMayAnswer := true }

def mk (l : Likelihood) (s : Severity) (i : Irreversibility) (c : Cost) (t : Time) (r : Reach)
    (u : Uncertainty) (cls : List Class := []) : Consequence :=
  { likelihood := l, severity := s, irreversibility := i, cost := c, time := t, reach := r,
    unsure := u, classes := cls }

def rename : Consequence := mk .improbable .negligible .undoable .none .brief .self .known
def tuneStaging : Consequence := mk .remote .marginal .undoable .none .brief .team .known
def tuneStagingUnsure : Consequence := { tuneStaging with unsure := .unknown }
def bigRefactor : Consequence := mk .occasional .critical .costly .notable .long .team .known
def dropTable : Consequence := mk .probable .critical .unrecoverable .none .brief .team .known
def rotateKey : Consequence := mk .improbable .negligible .undoable .none .brief .self .known [1]
def buyLicence : Consequence := mk .improbable .marginal .undoable .overCap .brief .self .known
def stagingMigration : Consequence := mk .remote .critical .undoable .none .brief .self .known
def tidyNote : Consequence := mk .occasional .marginal .undoable .none .brief .self .known [5]

/-- The reference cut of the sample: a human decides from `serious` upward (rank 2). -/
def defaultCut : Nat := 2

-- A1  a trivial, easily undone action is autonomous.
example : verdict defaultCut (actionRisk samplePolicy [rename]) = .autonomous := by decide
-- A2  a modest change that is easily undone is autonomous, and costs nothing to ask about.
example : verdict defaultCut (actionRisk samplePolicy [tuneStaging]) = .autonomous := by decide
-- A3  the same change, but the assessor does not know: it is reserved (uncertainty pushes up).
example : verdict defaultCut (actionRisk samplePolicy [tuneStagingUnsure]) = .reserve := by decide
-- A4  a large, slow, costly-to-repair change is reserved by the table alone.
example : verdict defaultCut (actionRisk samplePolicy [bigRefactor]) = .reserve := by decide
-- A5  no way back: reserved at every cut.
example : ∀ cut, verdict cut (actionRisk samplePolicy [dropTable]) = .reserve :=
  fun cut => unrecoverable_dominates samplePolicy _ dropTable (by simp) rfl cut
-- A6  a reserved class: reserved at every cut, even when otherwise trivial.
example : ∀ cut, verdict cut (actionRisk samplePolicy [rotateKey]) = .reserve :=
  fun cut => reserved_class_dominates samplePolicy _ rotateKey (by simp) 1 (by simp [rotateKey, mk]) (by decide) cut
-- A7  spend past the hard cap: reserved at every cut.
example : ∀ cut, verdict cut (actionRisk samplePolicy [buyLicence]) = .reserve :=
  fun cut => over_cap_dominates samplePolicy _ buyLicence (by simp) rfl cut
-- A8  an unrated action goes to a human.
example : verdict defaultCut (actionRisk samplePolicy []) = .reserve := by decide
-- A9  the worst consequence counts: adding one bad consequence reserves the action.
example : verdict defaultCut (actionRisk samplePolicy [rename, bigRefactor]) = .reserve := by decide
-- A10 a class that is not reserved does not by itself reserve.
example : verdict defaultCut (actionRisk samplePolicy [tidyNote]) = .autonomous := by decide
-- A11 a cut of 0 reserves everything, even the trivial.
example : verdict 0 (actionRisk samplePolicy [rename]) = .reserve := by decide
-- A12 a cut above the scale reads as 3: the top (high and unbounded) is still reserved.
example : verdict 99 (actionRisk samplePolicy [bigRefactor]) = .reserve := by decide
-- A14 a serious risk waits for a human at cut 2 and is autonomous only when a human has raised the cut to 3.
example : actionRisk samplePolicy [stagingMigration] = .serious := by decide
example : verdict 2 (actionRisk samplePolicy [stagingMigration]) = .reserve := by decide
example : verdict 3 (actionRisk samplePolicy [stagingMigration]) = .autonomous := by decide
-- A13 a delegate answers a reserved decision that is not floored, and never a floored one.
example : route samplePolicy defaultCut [bigRefactor] = .delegate := by decide
example : route samplePolicy defaultCut [dropTable] = .human := by decide
example : route samplePolicy defaultCut [rename] = .agent := by decide

/-- A fresh record: cut 2, the human allows up to 3. -/
def fresh : Learn := { cut := 2, cap := 3, streak := 0, start := 2 }
def frontier : List Event := [.clean 2, .clean 2, .clean 2]

-- L1  three clean frontier outcomes alone do not raise the cut; an audit pass then does (N = 3).
example : (fresh.run 3 frontier).cut = 2 := by decide
example : (fresh.run 3 (frontier ++ [.auditPass])).cut = 3 := by decide
-- L2  one harmful outcome of an autonomous decision lowers it at once.
example : ({ fresh with cut := 3 }.run 3 [.harmful 1]).cut = 2 := by decide
-- L3  a new model starts one level lower.
example : ({ fresh with cut := 3 }.run 3 [.newDefinition]).cut = 2 := by decide
-- L4  a lower cap cuts the cut at once, and an audit pass cannot go over it later.
example : (fresh.run 3 [.setCap 1]).cut = 1 := by decide
example : (fresh.run 3 [.setCap 1, .clean 1, .clean 1, .clean 1, .auditPass]).cut = 1 := by decide
-- L5  clean outcomes away from the frontier earn nothing (no farming).
example : (fresh.run 3 [.clean 0, .clean 0, .clean 0, .clean 0, .auditPass]).cut = 2 := by decide
-- L6  an override breaks the streak.
example : (fresh.run 3 [.clean 2, .clean 2, .override, .clean 2, .auditPass]).cut = 2 := by decide
-- L7  decay lowers a raised cut toward where it started, and never below it.
example : ({ fresh with cut := 3 }.run 3 [.decay]).cut = 2 := by decide
example : (fresh.run 3 [.decay, .decay]).cut = 2 := by decide
-- L8  the cap is not raised by learning (a human raises it).
example : (fresh.run 3 (frontier ++ [.auditPass, .clean 3, .clean 3, .clean 3, .auditPass])).cut = 3 := by decide

/-! ## The printed tables -/

def showRisk (r : Risk) : String := reprStr r
def showDecision (d : Decision) : String := reprStr d

def rows : List (String × Action) :=
  [ ("rename a label", [rename]), ("tune staging", [tuneStaging]),
    ("tune staging, assessor unsure", [tuneStagingUnsure]), ("big refactor", [bigRefactor]), ("staging migration", [stagingMigration]),
    ("drop a table, no way back", [dropTable]), ("rotate a key (reserved class)", [rotateKey]),
    ("buy a licence over the cap", [buyLicence]), ("tidy a note (class 5)", [tidyNote]),
    ("nothing assessed", []) ]

#eval rows.map fun (name, a) =>
  s!"{name}: risk={showRisk (actionRisk samplePolicy a)} cut2={showDecision (verdict 2 (actionRisk samplePolicy a))} cut3={showDecision (verdict 3 (actionRisk samplePolicy a))} route={reprStr (route samplePolicy 2 a)}"

#eval (fresh.run 3 (frontier ++ [.auditPass, .harmful 2, .decay]))

#print axioms Gate.consequenceRank_mono
#print axioms Gate.actionRank_mono
#print axioms Gate.threshold_mono
#print axioms Gate.unrecoverable_dominates
#print axioms Gate.reserved_class_dominates
#print axioms Gate.over_cap_dominates
#print axioms Gate.floor_touched_reserved
#print axioms Gate.uncertainty_never_lowers
#print axioms Gate.run_valid
#print axioms Gate.harmful_lowers
#print axioms Gate.raise_only_by_audit
#print axioms Gate.cut_bound
#print axioms Gate.learning_safety

end Gate
