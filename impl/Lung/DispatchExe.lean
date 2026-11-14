import Lung.DispatchTick
/-! The root of the `lung-dispatch` executable: only its `main`, so that the library module `Lung.DispatchTick` (imported by the suites) carries none. -/
def main (args : List String) : IO UInt32 := Lung.DispatchTick.main args
