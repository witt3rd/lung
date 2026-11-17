import Lung.WorkMain
/-! The root of the `lung-work` executable: only its `main`, so that the library module `Lung.WorkMain` carries none. -/
def main (args : List String) : IO UInt32 := Lung.WorkMain.main args
