import LungSpec
/-! # The ask ledger as the handler decided it before the spec did (`LungSpec.Asks`)

The theorems say a note posts only when writes are on, the listing is the open asks in order and an ask reads back. They do not say the words, paths and order are those of
`Ledger.Backend` before the spec decided. This suite writes the old code out as it stood (`old*`: the oracle) and compares the spec's functions with it over the shapes the ledger
meets: the environment's lines, issue bodies, the files of an offline ledger and a GitHub answer, and what a note and a decision request are on each backend. Test code: not part of
what `lung-agent` executes. -/
namespace Lung.AsksCheck
open Lean LungSpec.Asks

/-- `Ask.ofJson` as it was. -/
def oldAskOfJson (j : Json) : Option Ask := do
  let s (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
  pure { issue := ← (j.getObjVal? "issue").toOption.bind (·.getNat?.toOption), title := s "title", intent := s "intent",
         doneWhen := s "done_when", open_ := ((j.getObjVal? "open").toOption.bind (·.getBool?.toOption)).getD true }

/-- `parseBody` as it was. -/
def oldParseBody (body : String) : String × String :=
  let ls := body.splitOn "\n"
  let after := (ls.dropWhile fun l => !(l.trimAscii.toString.startsWith "## Intent")).drop 1
  let intent := ((after.filter fun l => !l.trimAscii.isEmpty && !l.trimAscii.toString.startsWith "Done when:").head?).getD ""
  let done := ((ls.filter fun l => l.trimAscii.toString.startsWith "Done when:").head?).getD ""
  (intent.trimAscii.toString, (done.trimAscii.toString.drop 10).trimAscii.toString)

/-- `Backend.ofEnv` as it was, over the two variables' values: the backend as (file dir | gh repo charter write). -/
def oldOfEnv (spec write : Option String) : Option (Sum String (String × Nat × Bool)) :=
  match spec with
  | none => none
  | some spec =>
    if spec.startsWith "file:" then some (.inl ((spec.drop 5).toString))
    else if spec.startsWith "gh:" then
      let rest := (spec.drop 3).toString
      match rest.splitOn "#" with
      | [repo, n] => n.toNat?.map fun c => .inr (repo, c, write.isSome)
      | _ => none
    else none

/-- The GitHub listing as it was. -/
def oldGhList (body : String) : Except String (Array Ask) := do
  let j ← Json.parse body
  let arr := (j.getArr?.toOption).getD #[]
  pure (arr.filterMap fun i => do
    let n ← (i.getObjVal? "number").toOption.bind (·.getNat?.toOption)
    let st := ((i.getObjVal? "state").toOption.bind (·.getStr?.toOption)).getD "open"
    guard (st == "open")
    let (intent, done) := oldParseBody (((i.getObjVal? "body").toOption.bind (·.getStr?.toOption)).getD "")
    pure { issue := n, title := ((i.getObjVal? "title").toOption.bind (·.getStr?.toOption)).getD "", intent, doneWhen := done })

/-- The offline listing as it was, for texts read in any order: parse, keep the open, sort by issue. -/
def oldFileList (texts : List String) : Array Ask := Id.run do
  let mut out := #[]
  for t in texts do
    if let .ok j := Json.parse t then
      if let some a := oldAskOfJson j then if a.open_ then out := out.push a
  out.qsort (·.issue < ·.issue)

def sameAsk (a b : Ask) : Bool := a == b

def sameAsks (a b : Array Ask) : Bool := a.size == b.size && (a.toList.zip b.toList).all fun (x, y) => sameAsk x y

def bodies : List String :=
  ["Intro\n## Intent\n\nAdd the thing.\n\nDone when: it exists\n", "Done when: x", "", "## Intent", "## Intent\nDone when: y", "## Intent\n  spaced  \n\nmore\nDone when:   z  \nDone when: w",
   "no heading\nDone when: only", "## Intent\n\n\n\nlate\n", "x\r\n## Intent\r\nwin\r\nDone when: crlf\r\n", "## Intent (draft)\nfirst\nsecond"]

def envs : List (Option String × Option String) :=
  [(none, none), (some "", none), (some "file:", none), (some "file:/tmp/x", some "1"), (some "file:a#b", none), (some "gh:o/r#12", none), (some "gh:o/r#12", some "1"),
   (some "gh:o/r#12", some ""), (some "gh:o/r", none), (some "gh:o/r#", none), (some "gh:o/r#x", none), (some "gh:o#r#3", none), (some "gh:#4", some "x"), (some "gh:", none),
   (some "github:o/r#1", none), (some "FILE:/x", none), (some " file:/x", none), (some "gh:o/r#1#2", none), (some "gh:o/r# 5", none), (some "gh:o/r#007", none)]

def askTexts : List String :=
  ["{\"issue\":2,\"title\":\"B\",\"intent\":\"i2\",\"done_when\":\"d2\",\"open\":true}", "{\"issue\":1,\"title\":\"A\",\"intent\":\"i1\",\"done_when\":\"d1\",\"open\":true}",
   "{\"issue\":3,\"title\":\"C\",\"intent\":\"i3\",\"done_when\":\"d3\",\"open\":false}", "{\"issue\":7}", "{\"title\":\"no number\"}", "not json", "", "[1,2]",
   "{\"issue\":\"4\",\"title\":\"string number\"}", "{\"issue\":9,\"title\":5,\"open\":\"yes\"}", "{\"issue\":0,\"open\":true}", "{\"issue\":5,\"title\":\"E\",\"open\":true}"]

def ghBodies : List String :=
  ["[{\"number\":5,\"state\":\"open\",\"title\":\"T5\",\"body\":\"## Intent\\n\\nDo five.\\n\\nDone when: five done\"},{\"number\":6,\"state\":\"closed\",\"title\":\"T6\",\"body\":\"x\"}]",
   "[]", "{}", "null", "oops", "", "[{\"number\":1},{\"state\":\"open\"},{\"number\":2,\"state\":\"merged\"},{\"number\":4,\"title\":\"no state\",\"body\":5}]",
   "[{\"number\":8,\"state\":\"open\",\"title\":\"T\",\"body\":\"## Intent\\nI\\nDone when: D\"},{\"number\":3,\"state\":\"open\"}]", "[1,\"a\",null]", "[][]"]

def eqErr (a b : Except String (Array Ask)) : Bool :=
  match a, b with
  | .ok x, .ok y => sameAsks x y
  | .error x, .error y => x == y
  | _, _ => false

def selfTest : IO UInt32 := do
  let mut bad := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[asks check] FAILED: {what}"
    pure (if c then 0 else 1)
  for b in bodies do
    bad := bad + (← chk s!"parseBody {repr b}" (parseBody b == oldParseBody b))
  for (s, w) in envs do
    let n : Option (Sum String (String × Nat × Bool)) := (parseEnv s w).map fun
      | .file d => .inl d
      | .gh r c wr => .inr (r, c, wr)
    bad := bad + (← chk s!"parseEnv {repr s} {repr w}" (n == oldOfEnv s w))
  for t in askTexts do
    let j := Json.parse t
    let o := j.toOption.bind oldAskOfJson
    let n := j.toOption.bind Ask.ofJson
    bad := bad + (← chk s!"Ask.ofJson {repr t}" (o == n))
  -- the offline listing: every order of the files gives the old listing's issues in order, and the same asks when the issues are distinct
  let named := askTexts.zipIdx.map fun (t, i) => (s!"f{i}.json", t)
  let l1 := fileAsks named
  let l2 := fileAsks named.reverse
  bad := bad + (← chk "fileAsks does not depend on the order the directory gave" (sameAsks l1 l2))
  bad := bad + (← chk "fileAsks lists the old listing's issues in order" (l1.map (·.issue) == (oldFileList askTexts).map (·.issue)))
  bad := bad + (← chk "fileAsks lists the old listing (distinct issues)" (sameAsks l1 (oldFileList askTexts)))
  bad := bad + (← chk "fileAsks: no directory, no asks" ((fileAsks []).size == 0))
  for b in ghBodies do
    bad := bad + (← chk s!"ghAsks {repr b}" (eqErr (ghAsks b) (oldGhList b)))
  -- paginated output (`gh api --paginate`: one array per page): a one-page answer is read as before, several pages are joined in order, a bad page refuses the whole answer
  for b in ghBodies do
    bad := bad + (← chk s!"ghPaged on one document {repr b}" ((pages b).length != 1 || eqErr (ghPaged b) (ghAsks b)))
  let pg (n : Nat) : String := s!"[\{\"number\":{n},\"state\":\"open\",\"title\":\"t\",\"body\":\"## Intent\\nx ] [ \\\" y\\nDone when: z\"}]"
  let three := pg 1 ++ "\n" ++ pg 2 ++ "\n" ++ pg 3
  bad := bad + (← chk "ghPaged joins three pages in order" (match ghPaged three with | .ok a => a.map (·.issue) == #[1, 2, 3] | .error _ => false))
  bad := bad + (← chk "ghPaged refuses a bad page" (match ghPaged (pg 1 ++ "\nboom") with | .error _ => true | .ok _ => false))
  bad := bad + (← chk "ghPaged refuses an answer with nothing in it" (match ghPaged "" with | .error _ => true | .ok _ => false))
  bad := bad + (← chk "ghAsks alone still refuses several pages (it reads one document)" (match ghAsks three with | .error _ => true | .ok _ => false))
  -- what a note and a decision request are, byte for byte as the old code wrote them
  let f := Target.file "/d"
  let on := Target.gh "o/r" 1 true
  let off := Target.gh "o/r" 1 false
  let n1 := f.note 4 "hello"
  bad := bad + (← chk "file note" (n1.mkdir == some "/d/out" && n1.append == some ("/d/out/4.log", "hello\n") && n1.write.isNone && n1.gh.isEmpty && n1.warn.isNone))
  let d1 := f.decision 2 7 "Which colour?"
  bad := bad + (← chk "file decision" (d1.mkdir == some "/d/decisions" && d1.write == some ("/d/decisions/2-7.md", "## Decision required (key 7)\n\nWhich colour?\n") && d1.append.isNone && d1.gh.isEmpty))
  bad := bad + (← chk "gh note on" ((on.note 5 "posted").gh == [["issue", "comment", "5", "--repo", "o/r", "--body", "posted"]] && (on.note 5 "posted").warn.isNone))
  bad := bad + (← chk "gh note off" ((off.note 5 "quiet").gh.isEmpty && (off.note 5 "quiet").warn == some "[ledger] (writes off) would comment on #5: quiet"))
  let long := String.ofList (List.replicate 100 'x')
  bad := bad + (← chk "gh note off cuts the text at 80" ((off.note 5 long).warn == some s!"[ledger] (writes off) would comment on #5: {String.ofList (List.replicate 80 'x')}"))
  bad := bad + (← chk "gh decision on" ((on.decision 5 2 "q2").gh == [["issue", "comment", "5", "--repo", "o/r", "--body", "## Decision required (key 2)\n\nq2"], ["issue", "edit", "5", "--repo", "o/r", "--add-label", "awaiting-user"]]))
  bad := bad + (← chk "gh decision off" ((off.decision 5 1 "q").gh.isEmpty && (off.decision 5 1 "q").warn == some "[ledger] (writes off) would request decision 1 on #5"))
  bad := bad + (← chk "what is read" (f.reads.dir == some "/d/asks" && f.reads.gh.isNone && on.reads.dir.isNone && on.reads.gh == some ["api", "repos/o/r/issues/1/sub_issues", "--paginate"]))
  bad := bad + (← chk "gh's failure words" (ghFailure 1 ["issue", "comment"] "  boom\n" == some "gh issue failed: boom" && ghFailure 0 ["x"] "e" == none && ghFailure 2 [] "e" == some "gh  failed: e"))
  IO.println s!"asks check: {if bad == 0 then "all checks ok (the spec's environment parse, issue bodies, asks, listings, notes and decision requests are the handler's old code's, byte for byte)" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.AsksCheck
