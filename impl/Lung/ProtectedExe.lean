import Lung.ProtectedMain
/-! The root of the `lung-protected` executable: only its `main`, so that the library modules the suites import carry none. -/
def main (args : List String) : IO UInt32 := Lung.ProtectedMain.main args
