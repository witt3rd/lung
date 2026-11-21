import Lung.JudgeReportMain
/-! The root of the `lung-judge-report` executable: only its `main`. -/
def main (args : List String) : IO UInt32 := Lung.JudgeReportMain.main args
