import Lung.Durable
import Lung.Http
/-! The durable file operations the harness uses (`Lung.appendDurable`, `Lung.truncateDurable`, `Lung.sha256Hex`) against the contract of the library's shim table
(`vbm-journal`'s `native/vbm_journal.c`, trust ledger T33; the library tests its shims against their models, this checks that lung's use of them keeps what lung relies on): the
bytes are written verbatim, an error is reported and never acknowledged, a truncate does not create. Test code: lives in `lung-check`, not in the agent. -/
namespace Lung.SubstrateCheck

def failsWith (what : String) (r : IO Unit) : IO Bool := do
  match ← r.toBaseIO with
  | .error e => pure ((toString e).startsWith what)
  | .ok _ => pure false

def selfTest : IO UInt32 := do
  let good ← IO.mkRef true
  let check (what : String) (c : Bool) : IO Unit := do
    unless c do IO.eprintln s!"[substrate contract] FAILED: {what}"; good.set false
  IO.FS.withTempDir fun dir => do
    let p := (dir / "j.journal").toString
    let l2 := "b\x00\u00e9{\"k\":1}"
    Lung.appendDurable p "a\n".toUTF8
    Lung.appendDurable p (l2 ++ "\n").toUTF8
    let bytes ← IO.FS.readBinFile p
    check "an acknowledged append is exactly the line, appended, bytes verbatim (NUL, UTF-8)" (bytes == "a\n".toUTF8 ++ (l2 ++ "\n").toUTF8)
    check "an append to a missing directory is an error" (← failsWith "journal open" (Lung.appendDurable (dir / "no" / "j").toString "x\n".toUTF8))
    check "a full disk (/dev/full) is an error, not an acknowledgement" (← failsWith "journal" (Lung.appendDurable "/dev/full" "x\n".toUTF8))
    Lung.truncateDurable p 2
    check "truncate cuts to the length asked and nothing else" ((← IO.FS.readBinFile p) == "a\n".toUTF8)
    check "truncate of a missing file is an error (it does not create)" (← failsWith "journal open" (Lung.truncateDurable (dir / "absent").toString 0))
    check "truncate did not create the missing file" (!(← (dir / "absent").pathExists))
    -- the check can fail: an append that succeeds is not read as an error, and a real error with the wrong text is not accepted
    check "failsWith rejects a success" (!(← failsWith "journal" (Lung.appendDurable p "c\n".toUTF8)))
    check "failsWith rejects the wrong error" (!(← failsWith "journal open" (Lung.appendDurable "/dev/full" "x\n".toUTF8)))
    check "sha256 known answer" (Lung.sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    check "httpPost refuses timeoutMs = 0" (← failsWith "lung:http400:-1:timeout_ms must be positive" (do let _ ← Lung.httpPost "http://127.0.0.1:1" "" "{}" 0; pure ()))
    check "httpRequest refuses timeoutMs = 0" (← failsWith "lung:http400:-1:timeout_ms must be positive" (do let _ ← Lung.httpRequest "GET" "http://127.0.0.1:1" "" "" "application/json" "" 0; pure ()))
  if ← good.get then IO.println "substrate contract: lung's durable append/truncate and its digest keep their contract over the library's shims (verbatim bytes, errors reported, no create on truncate): ok"; return 0
  else return 1

end Lung.SubstrateCheck
