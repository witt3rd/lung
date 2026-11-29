import LungSpec
import Lung.Jnl
import Lung.Interp
import Lung.MailboxCheck
/-! # Opening a journal and driving the host loop, as the handlers did before the spec decided (`LungSpec.JournalOpen`, `LungSpec.HostDrive`)

The theorems say a forged record is refused, the head binds the prefix and the loop's small decisions are total. They do not say the words and the order are those of
`Journal.open` and `Interp.drive` before the plans existed. This suite writes the old loop out as it stood (`oldRead`: the oracle) and compares it with the spec's over a
sealed log and every kind of damage to it, pins the mode and the signature's words, and compares `polls` with the old condition. Test code: not part of what `lung-agent`
executes. -/
namespace Lung.JournalOpenCheck
open Lean LungSpec LungSpec.System LungSpec.JournalOpen

/-- The loop `Journal.open` held: parse, find the chain hash, compare, decode; the first refusal ends it. -/
def oldRead (lines : List String) : Except String (Array LungSpec.Entry × Array String × String) := do
  let mut chain := Lung.Jnl.genesis
  let mut out : Array LungSpec.Entry := #[]
  let mut heads : Array String := #[]
  let mut i := 0
  for l in lines do
    i := i + 1
    let j ← match LeanJson.Compat.Json.parse l with
      | .ok j => pure j
      | .error err => throw s!"journal: unparseable record {i} ({err})"
    let c ← match j.getObjVal? "c" >>= LeanJson.Compat.Json.getStr? with
      | .ok c => pure c
      | .error _ => throw s!"journal: record {i} has no chain hash"
    let body := match j with
      | .obj kvs => LeanJson.Compat.Json.mkObj (kvs.toList.filter (fun kv => kv.1 != "c"))
      | other => other
    if Lung.sha256Hex (chain ++ "\n" ++ body.compress) != c then
      throw s!"journal: chain broken at record {i} (edited, reordered, or missing record)"
    match LungSpec.Entry.ofJson body with
    | .ok e => out := out.push e
    | .error err => throw s!"journal: bad record {i} ({err})"
    chain := c
    heads := heads.push c
  pure (out, heads, chain)

def same (a : Except String (Array LungSpec.Entry × Array String × String)) (b : Except String Opened) : Bool :=
  match a, b with
  | .ok (es, hs, c), .ok o => o.heads == hs && o.chain == c && o.entries.size == es.size && (o.entries.toList.zip es.toList).all fun (x, y) => x.toJson.compress == y.toJson.compress
  | .error x, .error y => x == y
  | _, _ => false

/-- The sealed lines of a log, by `Journal.sealRecord`. -/
def sealAll (es : List LungSpec.Entry) : List String := Id.run do
  let mut prev := Lung.Jnl.genesis
  let mut out := []
  for e in es do
    let (l, c) := LungSpec.JournalOpen.sealOf Lung.sha256Hex prev e
    out := out ++ [l]
    prev := c
  pure out

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[journal open] {m}"
  let es : List LungSpec.Entry := [.header "{\"limits\":1}", .put 0 "text \"q\"\n é", .ev (.deliver .owner ⟨1, .ref 0 5⟩) (some "inbox-1"), .ev (.tick 3), .record "task" "{\"id\":1}"]
  let good := sealAll es
  let hash := Lung.sha256Hex
  let readAll' := fun ls => readAll hash Lung.Jnl.genesis ls
  -- the damage: one case each of a clean log, an edited record, a deleted one, a swap, a torn half-line, no hash, an unknown kind with a valid hash, no lines
  let flip (l : String) : String := l.replace "text" "tExt"
  let noHash := (good.getD 1 "").replace "{\"c\":\"" "{\"d\":\""
  let unknown := (Json.mkObj [("k", "zz")]).compress
  let unkHash := hash (Lung.Jnl.genesis ++ "\n" ++ unknown)
  let unkLine := ((Json.mkObj [("k", "zz")]).setObjVal! "c" (Json.str unkHash)).compress
  let cases : List (String × List String) :=
    [("clean", good), ("empty", []), ("edited", good.set 1 (flip (good.getD 1 ""))), ("deleted", (good.take 1) ++ (good.drop 2)),
     ("swapped", [good.getD 0 "", good.getD 2 "", good.getD 1 ""] ++ good.drop 3), ("torn", good ++ ["{\"k\":\"ti"]), ("not json", ["hello"]),
     ("no hash", [good.getD 0 "", noHash]), ("unknown kind", [unkLine]), ("a non-object", ["[1,2]"]), ("empty line", [""])]
  for (name, ls) in cases do
    if !same (oldRead ls) (readAll' ls) then fail s!"read: {name}"; bad := bad + 1
  -- pinned words
  let want := fun (ls : List String) (m : String) => match readAll' ls with | .error x => x == m | .ok _ => false
  if !want (good.set 1 (flip (good.getD 1 ""))) "journal: chain broken at record 2 (edited, reordered, or missing record)" then fail "chain words"; bad := bad + 1
  if !want ["hello"] s!"journal: unparseable record 1 ({match LeanJson.Compat.Json.parse "hello" with | .error e => e | .ok _ => "?"})" then fail "unparseable words"; bad := bad + 1
  if !want [good.getD 0 "", noHash] "journal: record 2 has no chain hash" then fail "no hash words"; bad := bad + 1
  if !want [unkLine] "journal: bad record 1 (unknown journal record kind zz)" then fail "bad record words"; bad := bad + 1
  -- the mode: the old branches over every (writer, fresh, signed)
  for w in [false, true] do
    for f in [false, true] do
      for s in [false, true] do
        let m := start w f s
        if m.acquire != w || m.reset != f || m.dropSig != (f && s) then fail s!"mode {w} {f} {s}"; bad := bad + 1
  -- the signature's words
  let note := signedNote 3 0 == "[journal] signature ok (signed at record 3)" && signedNote 3 2 == "[journal] signature ok (signed at record 3, 2 unsigned record(s) follow)"
  if !note then fail "signature words"; bad := bad + 1
  let refuse := match sigNote true 2 none with | .error m => m == "journal has no signature" | .ok _ => false
  let lax := (match sigNote false 2 none with | .ok none => true | _ => false) && (match sigNote true 0 none with | .ok none => true | _ => false)
  if !(refuse && lax) then fail "signature policy"; bad := bad + 1
  -- the loop: the old condition for looking at the inbox, over idle/running agents with and without a queue
  let p := Lung.MailboxCheck.profile 4
  let t0 : Turn := { agent := agentInit p }
  let running : Turn := (turnStep p t0 (.deliver .owner ⟨1, .ref 1 5⟩)).1
  for t in [t0, running] do
    for q in [([] : List (SEvent × Option String)), [(.tick 1, none)]] do
      let h : Host := { turn := t, queue := q }
      let old := if h.turn.agent.phase == .idle && !h.queue.isEmpty then false else true
      if LungSpec.HostDrive.polls h != old then fail "polls"; bad := bad + 1
  -- the report's words
  let st : Array String := #["zero", "one"]
  let r1 := LungSpec.HostDrive.firstReport st (.ref 1 3) none
  let r2 := LungSpec.HostDrive.firstReport st (.failure .quota) none
  let r3 := LungSpec.HostDrive.firstReport st (.ref 1 3) (some "kept")
  if r1 != some "one" || r2 != some s!"[failed: {repr FailureKind.quota}]" || r3 != some "kept" then fail "report"; bad := bad + 1
  if bad == 0 then IO.println "journal open and host drive plans: byte-identical to the old loops"
  pure bad.toUInt32

end Lung.JournalOpenCheck
