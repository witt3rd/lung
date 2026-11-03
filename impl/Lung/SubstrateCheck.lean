import Lung.Durable
/-! The journal substrate's contract (docs/trust-boundary.md, `LungSpec.Substrate`) against the real C in the Lean binary: the same
assumptions `scripts/test_substrate.sh` injects faults into, checked here through the real `@[extern]` calls (not a shim). Test code: lives in
`lung-check`, not in the agent. -/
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
    Lung.journalAppend p "a\n"
    Lung.journalAppend p (l2 ++ "\n")
    let bytes ← IO.FS.readBinFile p
    check "an acknowledged append is exactly the line, appended, bytes verbatim (NUL, UTF-8)" (bytes == "a\n".toUTF8 ++ (l2 ++ "\n").toUTF8)
    check "an append to a missing directory is an error" (← failsWith "journal open" (Lung.journalAppend (dir / "no" / "j").toString "x\n"))
    check "a full disk (/dev/full) is an error, not an acknowledgement" (← failsWith "journal write" (Lung.journalAppend "/dev/full" "x\n"))
    Lung.journalTruncate p 2
    check "truncate cuts to the length asked and nothing else" ((← IO.FS.readBinFile p) == "a\n".toUTF8)
    check "truncate of a missing file is an error (it does not create)" (← failsWith "journal open" (Lung.journalTruncate (dir / "absent").toString 0))
    check "truncate did not create the missing file" (!(← (dir / "absent").pathExists))
    -- the check can fail: an append that succeeds is not read as an error, and a real error with the wrong text is not accepted
    check "failsWith rejects a success" (!(← failsWith "journal" (Lung.journalAppend p "c\n")))
    check "failsWith rejects the wrong error" (!(← failsWith "journal fsync" (Lung.journalAppend "/dev/full" "x\n")))
    let h := Lung.sha256Hex "abc"
    check "sha256 known answer" (h == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    check "hmac known answer (RFC 4231 case 2)" (Lung.hmacSha256Hex "Jefe" "what do ya want for nothing?" == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
  if ← good.get then IO.println "substrate contract: the real journal.c keeps its append/truncate/digest contract (verbatim bytes, errors reported, no create on truncate): ok"; return 0
  else return 1

end Lung.SubstrateCheck
