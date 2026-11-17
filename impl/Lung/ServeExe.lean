import Lung.ServeMain
/-! The root of the `lung-serve` executable: only its `main`, so that the library module `Lung.ServeMain` carries none. -/
def main (args : List String) : IO UInt32 := Lung.ServeMain.main args
