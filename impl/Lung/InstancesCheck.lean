import LeanJson.Compat
import Lung.Instances
import Lung.Store
/-! # The instance index and the excerpt, pinned to the library (decision 0007: the deciding code moved into the spec) -/
namespace Lung.InstancesCheck
open LeanJson.Compat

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
  -- the excerpt: every width, budgets around the text's size, odd budgets; the text shown is the pinned library's view under the handle the whole was stored at, and the whole is stored exactly when it is cut
  let texts := ["", "short", String.ofList (List.replicate 50 'x'), String.ofList (List.replicate 50 'é'), String.ofList (List.replicate 50 '€'),
    String.ofList (List.replicate 50 '😀'), "ab€cd😀ef\n\"q\" gh é " ++ String.ofList (List.replicate 40 'z')]
  let mut cut := 0
  for t in texts do
    for budget in [0, 1, 2, 3, 7, 8, 9, 40, 99, 100, 101, 150, 151, 199, 200, 201, 600] do
      let store ← IO.mkRef #["sys", "p"]
      let got ← Lung.Store.excerpt "python" budget store none t
      let stored := (← store.get).size
      if t.utf8ByteSize > budget then
        cut := cut + 1
        if got != VbmContext.excerpt "python" budget 2 t then bad := bad + 1; IO.eprintln s!"[instances check] excerpt differs: budget {budget} {repr t}"
        if stored != 3 || (← store.get)[2]? != some t then bad := bad + 1; IO.eprintln s!"[instances check] whole not stored: budget {budget}"
      else if got != t || stored != 2 then bad := bad + 1; IO.eprintln s!"[instances check] a text within the budget {budget} was changed or stored"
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
  IO.eprintln s!"[instances check] {texts.length * 17} excerpts ({cut} cut), {sample.length} entries, {shapes.length} file shapes, 6 stop ids: {if bad == 0 then "identical to the code they replaced" else "FAILED"}"
  pure (bad == 0 && cut > 0)

/-- The suite: registered instances are listed; running is read from the lock; a stopped one stays listed; stop reaches a running one only. -/
def conformance (live : String → IO Bool := Lung.Jnl.writerLive) (quiet := false) : IO Bool := do
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instances-{← IO.monoNanosNow}"
  let jp := s!"{d}/a.journal"
  IO.FS.createDirAll d
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[instances conformance] FAILED: {what}"
    pure c
  let i ← Lung.Instances.register (d / "idx") "solo" jp s!"{jp}.inbox"
  ok := (← chk "a registered instance is listed" ((← Lung.Instances.list (d / "idx") live).size == 1)) && ok
  ok := (← chk "no writer: stopped" ((← Lung.Instances.list (d / "idx") live)[0]!.2 == false)) && ok
  ok := (← chk "stop is refused for a stopped instance" (match ← Lung.Instances.stop (d / "idx") i.id "x" live with | .error _ => true | .ok _ => false)) && ok
  let b ← Lung.Jnl.fileLogFenced jp
  b.acquire
  ok := (← chk "a held lock reads as running" ((← Lung.Instances.list (d / "idx") live)[0]!.2 == true)) && ok
  ok := (← chk "stop reaches a running instance" (match ← Lung.Instances.stop (d / "idx") i.id "enough" live with | .ok _ => true | .error _ => false)) && ok
  ok := (← chk "the stop request is in the inbox" ((← (Lung.InboxPort.dirBackend i.inbox).list).any (·.id.startsWith "halt-"))) && ok
  b.release
  ok := (← chk "after release it is stopped again, and still listed" ((← Lung.Instances.list (d / "idx") live)[0]!.2 == false)) && ok
  ok := (← chk "an unknown id is refused" (match ← Lung.Instances.stop (d / "idx") "nope" "x" live with | .error _ => true | .ok _ => false)) && ok
  pure ok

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
  let good ← conformance
  let blind ← conformance (fun _ => pure false) (quiet := true)      -- an index that cannot see a live writer must be rejected
  if blind then IO.eprintln "instances conformance: the suite accepted an index blind to live writers (it cannot fail)"; ok := false
  if good then IO.println "instances conformance: the index lists, reads liveness from the lock, keeps stopped instances, and stop reaches only running ones: ok" else ok := false
  IO.println s!"[instances check] ids {a.id} {b.id}: {if ok then "ok" else "FAILED"}"
  return if ok then 0 else 1

end Lung.InstancesCheck
