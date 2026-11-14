import Lung.DispatchMain
/-! The root of the `lung-dispatch` executable: only its `main`, so that the library modules the suites import carry none. -/
def main (args : List String) : IO UInt32 := Lung.DispatchMain.main args
