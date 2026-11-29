import LungSpec
/-! # The tool ports' words as the handler had them before the spec did (`LungSpec.ToolPorts`)

The theorems say the whole stored text is served exactly for a handle that exists, and what the arguments say. They do not say the words and the defaults are those of `Ports.recallPort`,
`pythonPort` and `verbPorts`. This suite writes that code out as it stands (`old*`: the oracle) and compares the spec over stored texts of every length that matters (empty, a character, the length a
page used to be, several of them, text outside ASCII), handles that exist and handles that do not, arguments that fit and arguments that do not. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ToolPortsCheck
open LeanJson.Compat LungSpec.ToolPorts

/-- `recallPort`'s runner, over the stored texts: the handle, and the whole text it names. -/
def oldRecall (st : Array String) (args : String) : Bool × String :=
  let j := (Json.parse args).toOption.getD Json.null
  let h := ((j.getObjVal? "handle").toOption.bind (·.getNat?.toOption)).getD 0
  match st[h]? with
  | none => (false, s!"[recall: there is no stored text with handle {h}]")
  | some t => (true, t)

def oldRecallValid (j : Json) : Bool := ((j.getObjVal? "handle").toOption.bind (·.getNat?.toOption)).isSome

def oldPyCode (args : String) : String :=
  ((Json.parse args).toOption.bind fun j => (j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).getD ""

def oldSchemaName (entry : Json) : String :=
  ((entry.getObjVal? "function").toOption.bind fun f => (f.getObjVal? "name").toOption.bind (·.getStr?.toOption)).getD ""

def texts : Array String :=
  #["", "a", String.ofList (List.replicate 1999 'a'), String.ofList (List.replicate 2000 'b'), String.ofList (List.replicate 2001 'c'), String.ofList (List.replicate 4500 'd'),
    "héllo wörld ✓ ".pushn 'x' 4000, "line\nbreak"]

def argTexts : List String :=
  ["{\"handle\":0}", "{\"handle\":1}", "{\"handle\":2}", "{\"handle\":3}", "{\"handle\":4}", "{\"handle\":5}", "{\"handle\":6}", "{\"handle\":7}", "{\"handle\":99}", "{\"handle\":\"1\"}",
   "{\"handle\":-1}", "{\"handle\":1.5}", "{}", "[]", "null", "", "nope", "{\"handle\":true}",
   "{\"handle\":1,\"page\":0}", "{\"handle\":5,\"page\":2}", "{\"handle\":1,\"page\":\"x\"}", "{\"page\":1}"]

def schemas : List Json :=
  [recallSchema, Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "v1")])], Json.mkObj [("type", "function")], Json.mkObj [("function", Json.str "x")],
   Json.mkObj [("function", Json.mkObj [("name", Json.num 5)])], Json.null, Json.arr #[], Json.mkObj [("function", Json.mkObj [("name", "")])]]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[tool ports check] FAILED: {what}"
    pure (if c then 0 else 1)
  for a in argTexts do
    let h := recallArgs a
    n := n + 1
    bad := bad + (← chk s!"recall of {repr a}" (readBack texts h == oldRecall texts a))
    let j := (Json.parse a).toOption.getD Json.null
    bad := bad + (← chk s!"recall valid {repr a}" (recallValid j == oldRecallValid j))
    bad := bad + (← chk s!"python valid {repr a}" (pyValid j == ((j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).isSome))
  for a in argTexts ++ ["{\"code\":\"1+1\"}", "{\"code\":5}", "{\"code\":\"\"}", "{\"code\":\"a\\nb\",\"x\":1}"] do
    n := n + 1
    bad := bad + (← chk s!"python code of {repr a}" (pyCode a == oldPyCode a))
  for s in schemas do
    n := n + 1
    bad := bad + (← chk s!"schema name of {s.compress}" (schemaName s == oldSchemaName s))
  for t in [Json.arr #[Json.num 1, Json.str "x"], Json.null, Json.mkObj [("a", 1)], Json.arr #[]] do
    bad := bad + (← chk s!"declarations of {t.compress}" (declared t == t.getArr?.toOption.getD #[]))
  bad := bad + (← chk "the first declaration" (firstDeclared (Json.arr #[Json.str "p", Json.str "q"]) == Json.str "p"))
  bad := bad + (← chk "the names a verb set declares, in order" (portNames (Json.arr #[Json.mkObj [("function", Json.mkObj [("name", "a")])], Json.mkObj [("function", Json.mkObj [("name", "b")])]]) == ["a", "b"]
    && portNames Json.null == []))
  bad := bad + (← chk "a verb's line" (verbLog "chief" "take_ask" "ok" == "[chief] take_ask -> ok" && (verbLog "fleet" "x" (String.ofList (List.replicate 300 'z'))).length == "[fleet] x -> ".length + 110))
  if bad == 0 then IO.println s!"tool ports check: the spec answers {n} recall, python and schema cases exactly as the handler did: ok"; return 0
  else return 1

end Lung.ToolPortsCheck
