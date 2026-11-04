import Lung.Instances
import Lung.Store
/-! # The instance index and the excerpt, pinned (decision 0007: the deciding code moved into the spec) -/
namespace Lung.InstancesCheck
open Lean

/-- Two journal paths (in `d`) whose hashes fall in the same bucket of the index, found by search (the hash is Lean's own: deterministic). -/
def collidingPair (d : System.FilePath) : IO (String × String) := do
  let abs ← IO.FS.realPath d
  let mut seen : Std.HashMap Nat String := {}
  for i in [0:20000] do
    let p := (abs / s!"j{i}.journal").toString
    let b := (hash p).toNat % 100000
    match seen[b]? with
    | some q => return (q, p)
    | none => seen := seen.insert b p
  throw (IO.userError "no colliding pair found")

/-! ### Pinned against the code they replaced (verbatim copies: test code, not part of what `lung-agent` executes) -/

/-- `Store.excerpt`'s decision and text as they were, given the path the whole is saved at. -/
def oldExcerpt (budget : Nat) (path : String) (out : String) : String :=
  if out.utf8ByteSize ≤ budget then out else
  let (h, m, t) := LungSpec.Policy.excerptCut budget out.toList
  String.ofList h ++ s!"\n[... {m.length} characters omitted; the full text ({out.length} characters) is saved at {path}: read(path, offset=..) pages it ...]\n" ++ String.ofList t

def oldToJson (i : LungSpec.Instances.Instance) : Json :=
  Json.mkObj [("id", i.id), ("role", i.role), ("journal", i.journal), ("inbox", i.inbox), ("started", i.started)]

def oldOfJson (j : Json) : Option LungSpec.Instances.Instance := do
  some { id := ← (j.getObjVal? "id").toOption.bind (·.getStr?.toOption), role := ← (j.getObjVal? "role").toOption.bind (·.getStr?.toOption),
         journal := ← (j.getObjVal? "journal").toOption.bind (·.getStr?.toOption), inbox := ← (j.getObjVal? "inbox").toOption.bind (·.getStr?.toOption),
         started := (← (j.getObjVal? "started").toOption.bind (·.getNat?.toOption)) }

/-- `Instances.stop`'s refusal as it was. -/
def oldStop (rows : List (LungSpec.Instances.Instance × Bool)) (id : String) : Except String String :=
  match rows.find? (·.1.id == id) with
  | none => .error s!"no instance {id}"
  | some (_, false) => .error s!"{id} is not running"
  | some (i, true) => .ok i.inbox

def pinned : IO Bool := do
  let mut bad := 0
  -- the excerpt: every width, budgets around the text's size, odd budgets, and the file written exactly when the text is cut
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-excheck-{← IO.monoNanosNow}"
  let texts := ["", "short", String.ofList (List.replicate 50 'x'), String.ofList (List.replicate 50 'é'), String.ofList (List.replicate 50 '€'),
    String.ofList (List.replicate 50 '😀'), "ab€cd😀ef\n\"q\" gh é " ++ String.ofList (List.replicate 40 'z')]
  let mut cut := 0
  for t in texts do
    for budget in [0, 1, 2, 3, 7, 8, 9, 40, 99, 100, 101, 150, 151, 199, 200, 201, 600] do
      for n in [0, 7] do
        let path := (d / s!"out-{n}.txt").toString
        let got ← Lung.Store.excerpt budget d n t
        if got != oldExcerpt budget path t then bad := bad + 1; IO.eprintln s!"[instances check] excerpt differs: budget {budget} {repr t}"
        let written ← (d / s!"out-{n}.txt").pathExists
        if t.utf8ByteSize > budget then
          cut := cut + 1
          if !written || (← IO.FS.readFile (d / s!"out-{n}.txt")) != t then bad := bad + 1; IO.eprintln s!"[instances check] whole not saved: budget {budget}"
        else if written then bad := bad + 1; IO.eprintln s!"[instances check] a file was written for a text within the budget {budget}"
        if written then IO.FS.removeFile (d / s!"out-{n}.txt")
  -- the entry codec: the written bytes and every shape of file read
  let sample : List LungSpec.Instances.Instance := [{ id := "solo-1", role := "solo", journal := "/a/b.journal", inbox := "/a/b.journal.inbox", started := 5 },
    { id := "", role := "", journal := "", inbox := "", started := 0 }, { id := "é\"-2", role := "r\n", journal := "/ü", inbox := "x", started := 123456789012345 }]
  for i in sample do
    if i.toJson.compress != (oldToJson i).compress then bad := bad + 1; IO.eprintln s!"[instances check] entry bytes differ for {i.id}"
    if oldOfJson i.toJson != some i then bad := bad + 1
  let shapes := ["{}", "[]", "1", "{\"id\":\"a\"}", "{\"id\":1,\"role\":\"r\",\"journal\":\"j\",\"inbox\":\"i\",\"started\":3}",
    "{\"id\":\"a\",\"role\":\"r\",\"journal\":\"j\",\"inbox\":\"i\"}", "{\"id\":\"a\",\"role\":\"r\",\"journal\":\"j\",\"inbox\":\"i\",\"started\":-3}",
    "{\"id\":\"a\",\"role\":\"r\",\"journal\":\"j\",\"inbox\":\"i\",\"started\":3.5}", "{\"id\":\"a\",\"role\":\"r\",\"journal\":\"j\",\"inbox\":\"i\",\"started\":3,\"extra\":true}",
    "{\"id\":\"a\",\"role\":\"r\",\"journal\":\"j\",\"inbox\":\"i\",\"started\":\"3\"}"]
  for sh in shapes do
    match Json.parse sh with
    | .ok j => if LungSpec.Instances.Instance.ofJson j != oldOfJson j then bad := bad + 1; IO.eprintln s!"[instances check] read differs for {sh}"
    | .error _ => bad := bad + 1
  -- stop: every row set against known, unknown, stopped and running ids
  let rows : List (LungSpec.Instances.Instance × Bool) := [(sample[0]!, true), ({ sample[1]! with id := "b" }, false), ({ sample[2]! with id := "c", inbox := "ib" }, true)]
  for id in ["solo-1", "b", "c", "nope", "", "solo"] do
    let want := oldStop rows id
    let got := match LungSpec.Instances.stopVerdict rows id with | .refuse m => Except.error m | .send ib => .ok ib
    if want.toOption != got.toOption || (match want, got with | .error a, .error b => a != b | _, _ => false) then
      bad := bad + 1; IO.eprintln s!"[instances check] stop differs for {id}"
  IO.eprintln s!"[instances check] {texts.length * 17 * 2} excerpts ({cut} cut), {sample.length} entries, {shapes.length} file shapes, 6 stop ids: {if bad == 0 then "identical to the code they replaced" else "FAILED"}"
  pure (bad == 0 && cut > 0)

def selfTest : IO UInt32 := do
  let mut ok := (← pinned)
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[instances check] FAILED: {what}"
    pure c
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instcheck-{← IO.monoNanosNow}"
  IO.FS.createDirAll d
  let (p, q) ← collidingPair d
  let idx := d / "idx"
  let a ← Lung.Instances.register idx "solo" p s!"{p}.inbox"
  let b ← Lung.Instances.register idx "solo" q s!"{q}.inbox"
  let rows ← Lung.Instances.list idx (fun _ => pure false)
  ok := (← chk "two journals whose hashes collide are two entries (neither overwrites the other)" (rows.size == 2 && a.id != b.id)) && ok
  ok := (← chk "both journals are listed" (rows.any (·.1.journal == p) && rows.any (·.1.journal == q))) && ok
  let a2 ← Lung.Instances.register idx "solo" p s!"{p}.inbox"
  ok := (← chk "registering the same journal again keeps its one entry and its id" ((← Lung.Instances.list idx (fun _ => pure false)).size == 2 && a2.id == a.id)) && ok
  IO.println s!"[instances check] ids {a.id} {b.id}: {if ok then "ok" else "FAILED"}"
  return if ok then 0 else 1

end Lung.InstancesCheck
