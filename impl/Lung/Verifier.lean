import LungSpec.FinishCheck
import LungSpec.VerifierRead
/-! # The verifier port: the checks behind the finish gate (decision 0007)

The policy (when to ask, how often, what a refusal does) is the machine's and is proved (`LungSpec.System.gate_*`), and so is the check
itself (`LungSpec.FinishCheck`: which checks a configuration names, in what order, what fails, what is said; a finish passes only if every
configured check passed). This handler only re-exports `Members`, `Cfg`, `Cfg.spec`, `observe`, and `check` from `LungSpec.VerifierRead`. -/
namespace Lung.Verifier

abbrev Members := LungSpec.FinishCheck.ioMembers

abbrev Cfg := LungSpec.FinishCheck.ioCfg

abbrev Cfg.mk := @LungSpec.FinishCheck.CfgM.mk IO

abbrev Cfg.spec : Cfg → LungSpec.FinishCheck.Cfg :=
  LungSpec.FinishCheck.ioCfgSpec

abbrev observe : Cfg → (String → IO (Bool × String)) → IO Bool → (c : LungSpec.FinishCheck.Check) → IO c.Ans :=
  LungSpec.FinishCheck.ioObserve

abbrev check : Cfg → String → (String → IO (Bool × String)) → IO Bool → (String → IO String) → IO (Option String) :=
  LungSpec.FinishCheck.ioCheck

end Lung.Verifier
