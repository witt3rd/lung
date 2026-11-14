import Lung.PoolQueue
/-! The root of the `lung-queue` executable: only its `main`, so that the library module `Lung.PoolQueue` (imported by the suites) carries none. -/
def main (args : List String) : IO UInt32 := Lung.PoolQueue.main args
