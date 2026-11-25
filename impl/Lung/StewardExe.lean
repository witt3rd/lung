import Lung.Steward
/-! The root of the `lung-steward` executable: only its `main`, so that `Lung.Steward` carries none. -/
def main (args : List String) : IO UInt32 := Lung.Steward.main args
