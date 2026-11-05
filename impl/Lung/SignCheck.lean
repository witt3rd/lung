import LungSpec
/-! # The journal's signature as the handler judged it before the spec did (`LungSpec.JournalSig`)

The theorems say a journal is accepted only if its signature reads, its mac is the key's, it was not cut back and its chain is the signed one. They do not say the words and the order of the
checks are those of `Sign.verify`. This suite writes the old code out as it stood (`oldVerify`: the oracle, over the text it read and the mac the key gave) and compares the spec with it over
signatures that are valid, edited, cut back, rewritten, partial and not JSON. Test code: not part of what `lung-agent` executes. -/
namespace Lung.SignCheck
open Lean LungSpec.JournalSig

/-- `Sign.verify` as it was, with the file's text and the key's mac given. -/
def oldVerify (macOf : Nat → String → String) (genesis : String) (heads : Array String) (text : Option String) : Except String Verdict := do
  let some text := text | return .unsigned
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error _ => throw "journal signature: unreadable"
  let some index := (j.getObjVal? "index").toOption.bind (·.getNat?.toOption) | throw "journal signature: no index"
  let some head := (j.getObjVal? "head").toOption.bind (·.getStr?.toOption) | throw "journal signature: no head"
  let some mac := (j.getObjVal? "mac").toOption.bind (·.getStr?.toOption) | throw "journal signature: no mac"
  if macOf index head != mac then throw "journal signature: the mac does not match (wrong key, or the signature was edited)"
  if index > heads.size then
    throw s!"journal signature: the journal was cut back below its signed point ({heads.size} records, signed at {index})"
  let actual := if index == 0 then genesis else heads[index - 1]!
  if actual != head then throw s!"journal signature: the chain at record {index} is not the signed head (the journal was rewritten)"
  pure (.signed index (heads.size - index))

/-- A stand-in for the key's mac: any function tells the checks apart. -/
def fakeMac (key : String) : String → String := fun m => s!"mac({key},{m})"

def same : Except String Verdict → Except String Verdict → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def heads : Array String := #["h1", "h2", "h3"]

def texts : List (Option String) :=
  let sig (i : Nat) (h m : String) : Option String := some (Sig.toJson ⟨i, h, m⟩).compress
  [none, sig 0 "gen" (fakeMac "k" "0:gen"), sig 3 "h3" (fakeMac "k" "3:h3"), sig 2 "h2" (fakeMac "k" "2:h2"), sig 1 "h1" (fakeMac "k" "1:h1"),
   sig 4 "h4" (fakeMac "k" "4:h4"), sig 3 "h3" "forged", sig 3 "h2" (fakeMac "k" "3:h2"), sig 2 "h3" (fakeMac "k" "2:h3"), sig 0 "other" (fakeMac "k" "0:other"),
   sig 3 "h3" (fakeMac "other-key" "3:h3"),
   some "", some "not json", some "{", some "[]", some "null", some "{}", some "{\"index\":1}", some "{\"index\":1,\"head\":\"h1\"}", some "{\"index\":\"1\",\"head\":\"h1\",\"mac\":\"m\"}",
   some "{\"index\":-1,\"head\":\"h1\",\"mac\":\"m\"}", some "{\"index\":1,\"head\":5,\"mac\":\"m\"}", some "{\"index\":1,\"head\":\"h1\",\"mac\":7}", some "{\"head\":\"h1\",\"mac\":\"m\"}",
   some "{\"index\":1.5,\"head\":\"h1\",\"mac\":\"m\"}"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[sign check] FAILED: {what}"
    pure (if c then 0 else 1)
  for t in texts do
    for hs in [heads, #[], heads.pop, heads.push "h4"] do
      for g in ["gen", "other"] do
        n := n + 1
        bad := bad + (← chk s!"verdict of {repr t} over {hs.size} records, genesis {g}"
          (same (verdict (fakeMac "k") g hs t) (oldVerify (fun i h => fakeMac "k" (macInput i h)) g hs t)))
  let s : Sig := ⟨7, "abc", "def"⟩
  bad := bad + (← chk "what is signed is the three fields of the old file" (s.toJson.compress == (Json.mkObj [("index", (7 : Nat)), ("head", "abc"), ("mac", "def")]).compress))
  bad := bad + (← chk "the mac's text is index:head" (macInput 7 "abc" == "7:abc"))
  if bad == 0 then IO.println s!"sign check: the spec judges {n} signatures exactly as the handler did: ok"; return 0
  else return 1

end Lung.SignCheck
