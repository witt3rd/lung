import LungSpec
/-! Walking skeleton: N stub actors under a chief/steward/crew tree, gated by the spec's
channel rule, measuring resident memory per actor. Not yet proven to refine `runOne`. -/
open LungSpec

/-- Stub actor state. -/
structure S where
  next : ActorId   -- next sibling (ring)
  n    : UInt64    -- messages handled
  deriving Inhabited

/-- Stub `step`: count, and forward with a decremented hop budget while it lasts. -/
def stub (s : S) : Event → S × List Effect
  | .deliver e =>
    ({ s with n := s.n + 1 },
     if e.payload > 0 then [.send s.next (e.payload - 1)] else [])

/-- Layout: 0 principal; 1 chief; 2..(1+K) stewards; crew above, round-robin under stewards. -/
def topo (K : Nat) : Topology where
  role a :=
    if a = 0 then some .principal else if a = 1 then some .chief
    else if a ≤ 1 + K then some .steward else some .crew
  parent a :=
    if a = 0 then none else if a = 1 then some 0
    else if a ≤ 1 + K then some 1 else some (2 + (a - (2 + K)) % K)

/-- Next sibling crew of `a` (same steward): `a + K`, wrapping within the same residue class. -/
def nextSibling (K N a : Nat) : Nat :=
  let b := a + K
  if b < N then b else 2 + K + (a - (2 + K)) % K

def rssKB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in s.splitOn "\n" do
    if l.startsWith "VmRSS:" then
      let d := (l.drop 6).trimAscii.copy.takeWhile Char.isDigit
      return d.toNat!
  return 0

def runOne (t : Topology) (st : Array S) (mail : Array (List Envelope)) (a : Nat) :
    Array S × Array (List Envelope) := Id.run do
  let mut st := st
  let mut mail := mail
  match mail[a]! with
  | [] => return (st, mail)
  | e :: rest =>
    mail := mail.set! a rest
    let r := stub st[a]! (.deliver e)
    st := st.set! a r.1
    for eff in r.2 do
      match eff with
      | .send to p =>
        if MayTalk t a to then
          mail := mail.modify to (· ++ [⟨a, p⟩])
    return (st, mail)

def main (args : List String) : IO Unit := do
  let N := (args.headD "10000").toNat!
  let K := 100
  let t := topo K
  let base ← rssKB
  let crew0 := 2 + K
  let mut st : Array S := Array.mkEmpty N
  for a in [0:N] do
    st := st.push { next := nextSibling K N a, n := 0 }
  let mut mail : Array (List Envelope) := Array.replicate N []
  let built ← rssKB
  -- one token per crew actor, hops = 20
  for a in [crew0:N] do
    mail := mail.set! a [⟨0, 20⟩]
  let mut handled := 0
  let mut busy := true
  while busy do
    busy := false
    for a in [crew0:N] do
      if !(mail[a]!).isEmpty then
        busy := true
        let (s', m') := runOne t st mail a
        st := s'; mail := m'
        handled := handled + 1
  let after ← rssKB
  IO.println s!"actors={N} handled={handled}"
  IO.println s!"rss_kb base={base} built={built} after_run={after}"
  IO.println s!"bytes/actor (built-base)={(built - base) * 1024 / N} (after-base)={(after - base) * 1024 / N}"
