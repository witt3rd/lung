import LungSpec.BlockDigest
/-! # WasmSpike2: the second view function of the wasm study, the block digest (`LungSpec.BlockDigest`), whose module imports the toolchain's `Lean.Data.Json`
(scratch: only used to measure what that import costs in WebAssembly). Input: the journal rows, one JSON object per line; output: the digest text since the start (`digest (0, 0)`), as `BlockDigest.render` writes it. -/
namespace WasmSpike2
open LungSpec.BlockDigest
@[export wasm_spike_view] def view (input : ByteArray) : ByteArray :=
  match String.fromUTF8? input with
  | none => "refused: not utf-8".toUTF8
  | some s => (render (digest (0, 0) ((s.splitOn "\n").filter (· ≠ "") |>.map ofLine))).toUTF8
end WasmSpike2
