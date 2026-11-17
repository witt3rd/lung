import LungSpec.PoolRowsRead
/-! # The pool's rows as `choose`'s queue: the store's JSON rows, read into `VbmDispatcher.Pool.Queue`

Every decision of this reading (a field's shape, a time truncated to the second, the five endings, a row that disagrees with itself, the table of names, the entry `Row.entry?` shows, which finished
message stands for an id) is `LungSpec.PoolRowsRead`, with its theorems. This module is the name the dispatcher and the suites have always used for it: it holds no definition, so it decides nothing.
The bytes are fetched by `Lung.PoolQueue` (`snapshot`, `outcomes`) and handed to `queueOf` as the lines the store wrote. Its suite is `Lung.PoolRowsCheck`. -/
namespace Lung.PoolRows

export LungSpec.PoolRowsRead (number seconds text text? flag texts record Problem classOf Labels Body bodyOf Snap Ending endingOf Out snapOf outOf readRows resolve itemOf snapEntry entriesOf stateOf
  heldFor nameTable Rows ambiguousOf queueOf)

end Lung.PoolRows
