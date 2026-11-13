import Lung.OrchestrateMain
/-! The root of the `lung-orchestrate` executable: only its `main`, so that the library module `Lung.OrchestrateMain` (imported by the suites) carries none. -/
def main (args : List String) : IO UInt32 := Lung.OrchestrateMain.main args
