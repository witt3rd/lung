import Lung.OnboardMain
/-! The root of the `lung-onboard` executable: only its `main`, so that `Lung.OnboardMain` carries none. -/
def main (args : List String) : IO UInt32 := Lung.OnboardMain.main args
