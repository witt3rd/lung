import LungSpec
/-! # The typed outcome, on corpora (`LungSpec.Outcome`)

The spec proves the alphabet closed, what the parser reads and refuses, the journal round trip and that every end is an outcome. This suite pins what the proofs do not reach: the *words* on the wire and in
the report byte for byte, the character-level behaviour of the reader on the ways a model writes a `finish` (missing fields, wrong types, an unknown tag or kind, a harness-only kind, an empty assumptions
list, over-long text, extra fields), and `ofReport` on the real shape of a stored reply (the assistant envelope of `Stored`). Test code: not part of what `lung-agent` executes. -/
namespace Lung.OutcomeCheck
open LungSpec LungSpec.Outcome Lean

def j (s : String) : Json := (Json.parse s).toOption.getD Json.null

def envelope (content : String) (calls : Array Stored.Call) : String := Stored.encodeAssistant content calls

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef 0
  let nR ← IO.mkRef 0
  let expect := fun (what : String) (ok : Bool) => do
    nR.modify (· + 1)
    if !ok then IO.eprintln s!"[outcome] {what}"; badR.modify (· + 1)
  -- what a model's finish reads as
  expect "done" (parse (j "{\"outcome\":\"done\"}") == some (.done []))
  expect "done with evidence" (parse (j "{\"outcome\":\"done\",\"evidence\":[{\"call\":\"c1\",\"span\":\"ok\"},{\"call\":\"c2\"}]}") == some (.done [⟨"c1", "ok"⟩, ⟨"c2", ""⟩]))
  expect "assumptions" (parse (j "{\"outcome\":\"done_with_assumptions\",\"assumptions\":[\"a\",\"b\"]}") == some (.doneWithAssumptions ["a", "b"] []))
  expect "blocked" (parse (j "{\"outcome\":\"blocked\",\"kind\":\"missingInput\",\"reason\":\"no such file\"}") == some (.blocked .missingInput "no such file" []))
  expect "needs clarification" (parse (j "{\"outcome\":\"needs_clarification\",\"question\":\"q?\",\"default\":\"go\"}") == some (.needsClarification "q?" "go" []))
  -- what it refuses (each is an answered bad call, so the model tries again)
  for (what, s) in [("no tag", "{}"), ("unknown tag", "{\"outcome\":\"won\"}"), ("tag not a string", "{\"outcome\":1}"), ("not an object", "[1]"),
      ("empty assumptions", "{\"outcome\":\"done_with_assumptions\",\"assumptions\":[]}"), ("empty assumption", "{\"outcome\":\"done_with_assumptions\",\"assumptions\":[\"\"]}"),
      ("assumption not text", "{\"outcome\":\"done_with_assumptions\",\"assumptions\":[1]}"), ("assumptions missing", "{\"outcome\":\"done_with_assumptions\"}"),
      ("blocked without kind", "{\"outcome\":\"blocked\",\"reason\":\"r\"}"), ("unknown kind", "{\"outcome\":\"blocked\",\"kind\":\"sad\",\"reason\":\"r\"}"),
      ("harness kind budget", "{\"outcome\":\"blocked\",\"kind\":\"budget\",\"reason\":\"r\"}"), ("harness kind badPath", "{\"outcome\":\"blocked\",\"kind\":\"badPath\",\"reason\":\"r\"}"),
      ("harness kind runFailed", "{\"outcome\":\"blocked\",\"kind\":\"runFailed\",\"reason\":\"r\"}"), ("harness kind noFinish", "{\"outcome\":\"blocked\",\"kind\":\"noFinish\",\"reason\":\"r\"}"),
      ("blocked without reason", "{\"outcome\":\"blocked\",\"kind\":\"redBase\"}"), ("empty reason", "{\"outcome\":\"blocked\",\"kind\":\"redBase\",\"reason\":\"\"}"),
      ("question without default", "{\"outcome\":\"needs_clarification\",\"question\":\"q?\"}"), ("empty default", "{\"outcome\":\"needs_clarification\",\"question\":\"q?\",\"default\":\"\"}"),
      ("evidence not a list", "{\"outcome\":\"done\",\"evidence\":1}"), ("evidence entry without call", "{\"outcome\":\"done\",\"evidence\":[{\"span\":\"x\"}]}"),
      ("empty call id", "{\"outcome\":\"done\",\"evidence\":[{\"call\":\"\"}]}")] do
    expect s!"refused: {what}" (parse (j s) == none)
  -- the four kinds a model may claim all read; the typed fields alone decide (extra fields and wrong-tag fields are ignored)
  for k in ["readOnlyPath", "protectedPath", "redBase", "missingInput", "noAccess", "contradiction"] do
    expect s!"model kind {k}" (match parse (j s!"\{\"outcome\":\"blocked\",\"kind\":\"{k}\",\"reason\":\"r\"}") with | some (.blocked kk _ _) => kk.name == k | _ => false)
  expect "extra and wrong-tag fields are ignored" (parse (j "{\"outcome\":\"done\",\"reason\":\"x\",\"kind\":\"budget\",\"extra\":[1]}") == some (.done []))
  -- the bounds: a model's long text is cut, never refused
  let long := String.ofList (List.replicate 700 'x')
  match parse (j s!"\{\"outcome\":\"blocked\",\"kind\":\"noAccess\",\"reason\":\"{long}\"}") with
  | some (.blocked _ r _) => expect "a long reason is cut to maxText" (r.length == maxText)
  | _ => expect "a long reason parses" false
  match parse (j s!"\{\"outcome\":\"done_with_assumptions\",\"assumptions\":[{",".intercalate ((List.range 12).map fun _ => "\"a\"")}]}") with
  | some (.doneWithAssumptions as _) => expect "assumptions are cut to maxItems" (as.length == maxItems)
  | _ => expect "twelve assumptions parse" false
  -- the report, byte for byte
  expect "render done" (render (.done []) == "[done]")
  expect "render assumptions" (render (.doneWithAssumptions ["a", "b"] []) == "[done with assumptions: a; b]")
  expect "render blocked" (render (.blocked .readOnlyPath "scripts/x is read-only" []) == "[blocked(readOnlyPath): scripts/x is read-only]")
  expect "render clarification" (render (.needsClarification "which?" "the first" []) == "[needs clarification: which? Default if no answer: the first]")
  -- the journal's record: every outcome reads back, the record is one `outcome` entry
  for o in [Outcome.done [], .done [⟨"c", "s"⟩], .doneWithAssumptions ["x", "é日本 \"q\""] [], .blocked .budget "spent" [⟨"c", ""⟩], .blocked .noFinish "r" [], .needsClarification "q" "d" []] do
    expect s!"journal round trip {repr o}" ((Json.parse (record o |> fun | .record _ t => t | _ => "")).toOption.bind decode == some o)
    expect s!"the record is an outcome entry {repr o}" (match record o with | .record "outcome" _ => true | _ => false)
  expect "the harness's kinds read from the journal" (decode (Outcome.toJson (.blocked .runFailed "r" [])) == some (.blocked .runFailed "r" []))
  expect "a journal record out of bounds is refused" (decode (Outcome.toJson (.blocked .runFailed "" [])) == none)
  -- the end of a run, from the stored reply
  let fin (args : String) : Stored.Call := ⟨"call_9", "finish", args⟩
  let py : Stored.Call := ⟨"call_1", "python", "{\"code\":\"1\"}"⟩
  let store : Array String := #["sys", "plain words",
    envelope "" #[py, fin "{\"outcome\":\"done\",\"evidence\":[{\"call\":\"call_1\"}]}"],
    envelope "" #[fin "{\"outcome\":\"done_with_assumptions\",\"assumptions\":[]}"],
    envelope "" #[py], envelope "" #[fin "not json"], "{\"calls\":[]}"]
  expect "a reply with a valid finish ends in it, after other calls" (ofReport store false (.ref 2 1) == .done [⟨"call_1", ""⟩])
  expect "the same on the final call" (ofReport store true (.ref 2 1) == .done [⟨"call_1", ""⟩])
  expect "a finish with bad fields is no finish: noFinish" (match ofReport store false (.ref 3 1) with | .blocked .noFinish _ _ => true | _ => false)
  expect "a final call without a valid finish is blocked(budget): a cut-off is forced into one" (match ofReport store true (.ref 3 1) with | .blocked .budget _ _ => true | _ => false)
  expect "plain words on the final call: blocked(budget), carrying them" (match ofReport store true (.ref 1 1) with | .blocked .budget r _ => (r.splitOn "plain words").length == 2 | _ => false)
  expect "plain words otherwise: blocked(noFinish)" (match ofReport store false (.ref 1 1) with | .blocked .noFinish _ _ => true | _ => false)
  expect "a tool call without finish: noFinish" (match ofReport store false (.ref 4 1) with | .blocked .noFinish _ _ => true | _ => false)
  expect "a finish with unreadable arguments: noFinish" (match ofReport store false (.ref 5 1) with | .blocked .noFinish _ _ => true | _ => false)
  expect "a handle past the store: noFinish, never a crash" (match ofReport store false (.ref 99 1) with | .blocked .noFinish _ _ => true | _ => false)
  expect "a spent budget is blocked(budget)" (match ofReport store false (.failure .budgetExhausted) with | .blocked .budget _ _ => true | _ => false)
  expect "a refused credential is blocked(noAccess)" (match ofReport store false (.failure .auth) with | .blocked .noAccess _ _ => true | _ => false)
  expect "any other failure is blocked(runFailed)" (match ofReport store false (.failure .provider) with | .blocked .runFailed r _ => r == "the run failed: provider" | _ => false)
  expect "every end is well formed" ([Payload.ref 1 1, .ref 2 1, .ref 3 1, .ref 99 1, .failure .doomLoop, .failure .queueFull].all fun p => (ofReport store true p).ok && (ofReport store false p).ok)
  -- evidence naming a call the run did not make
  expect "unknown refs" (unknownRefs ["call_1"] (.done [⟨"call_1", ""⟩, ⟨"call_7", ""⟩]) == ["call_7"] && unknownRefs ["call_1"] (.done [⟨"call_1", ""⟩]) == [])
  -- the one end
  expect "the first end is recorded and reported, a second is not" ((finalize none (.done [])).isSome && (finalize (some "[done]") (.done [])).isNone)
  let bad ← badR.get
  let n ← nR.get
  if bad == 0 then IO.println s!"outcome check: {n} cases (the finish reader, the bounds, the report words, the journal record, the end of a run): ok"; return 0
  else IO.eprintln s!"[outcome] {bad} of {n} cases failed"; return 1

end Lung.OutcomeCheck
