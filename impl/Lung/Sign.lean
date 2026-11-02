import Lung.Durable
import Lean.Data.Json
/-! Signing the journal's chain head (closing the "tamper-evident, not tamper-proof" gap in docs/trust-boundary.md).

The hash chain makes an edit, a deletion or a reordering of *some* records detectable, but anyone who can write the file can
rebuild a consistent chain, or cut the journal back to an earlier point. So the head is signed: after every append the
journal's `.sig` file records `{index, head, mac}` where `mac = HMAC-SHA256(key, "index:head")` and the key is a secret
in the lung home directory (mode 0600, hidden from the agent's jail, never in a repo). Verification fails closed on a bad mac, on
a journal cut back *below* the signed index, and on a chain whose hash at the signed index is not the signed head. Records
after the signed index (a crash between the append and the signature update) are an *unsigned tail*: reported, accepted. A
journal with no `.sig` is reported unsigned (older journals); `LUNG_REQUIRE_SIG=1` refuses it.

Not covered: someone who has the key can re-sign (the key is the root of trust); a journal can be deleted whole. The
signature is not an append-only log anchored elsewhere. -/
open Lean

namespace Lung.Sign

def keyPath : IO System.FilePath := do
  let home := (← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")
  pure (System.FilePath.mk home / "journal.key")

/-- The signing key, created (32 random bytes, hex, mode 0600) the first time it is needed. -/
def loadKey : IO String := do
  let p ← keyPath
  if ← p.pathExists then return (← IO.FS.readFile p).trimAscii.toString
  IO.FS.createDirAll (p.parent.getD ".")
  let bytes ← IO.getRandomBytes 32
  let hex := String.join (bytes.toList.map fun b => (if b.toNat < 16 then "0" else "") ++ (Nat.toDigits 16 b.toNat |> String.ofList))
  IO.FS.writeFile p ""                                   -- create, restrict, only then write the secret
  IO.setAccessRights p { user := { read := true, write := true } }
  IO.FS.writeFile p hex
  pure hex

def sigPath (journal : String) : String := journal ++ ".sig"

def macOf (key : String) (index : Nat) (head : String) : String := hmacSha256Hex key s!"{index}:{head}"

/-- Sign the chain head after `index` records. Written whole by a rename. -/
def sign (journal : String) (index : Nat) (head : String) : IO Unit := do
  let key ← loadKey
  let j := Json.mkObj [("index", index), ("head", head), ("mac", macOf key index head)]
  let tmp := sigPath journal ++ ".tmp"
  IO.FS.writeFile tmp j.compress
  IO.FS.rename tmp (sigPath journal)

inductive Verdict
  | unsigned                                  -- no signature file (an older journal)
  | signed (index unsignedTail : Nat)         -- valid; `unsignedTail` records follow the signed point

/-- Check a journal's signature against its chain. `heads[i]` is the chain hash after record `i + 1`; `genesis` is the hash
before the first. Fails closed. -/
def verify (journal : String) (genesis : String) (heads : Array String) : IO Verdict := do
  let sp := sigPath journal
  unless ← (System.FilePath.mk sp).pathExists do return .unsigned
  let key ← loadKey
  let j ← match Json.parse (← IO.FS.readFile sp) with
    | .ok j => pure j
    | .error _ => throw (IO.userError "journal signature: unreadable")
  let some index := (j.getObjVal? "index").toOption.bind (·.getNat?.toOption) | throw (IO.userError "journal signature: no index")
  let some head := (j.getObjVal? "head").toOption.bind (·.getStr?.toOption) | throw (IO.userError "journal signature: no head")
  let some mac := (j.getObjVal? "mac").toOption.bind (·.getStr?.toOption) | throw (IO.userError "journal signature: no mac")
  if macOf key index head != mac then throw (IO.userError "journal signature: the mac does not match (wrong key, or the signature was edited)")
  if index > heads.size then
    throw (IO.userError s!"journal signature: the journal was cut back below its signed point ({heads.size} records, signed at {index})")
  let actual := if index == 0 then genesis else heads[index - 1]!
  if actual != head then throw (IO.userError s!"journal signature: the chain at record {index} is not the signed head (the journal was rewritten)")
  pure (.signed index (heads.size - index))

end Lung.Sign
