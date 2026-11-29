import LungSpec
import LeanJson.Compat
/-! # The typed outcome across the boundaries the proofs stop at (`LungSpec.Outcome`)

The proofs cover the reader on JSON *values* (`decodeRaw_tag`, `parse_ok`, `parse_byModel`), the record's round trip on values (`decode_toJson`) and the stored envelope on values (`Stored.asst_roundtrip`). They assume the
toolchain's JSON text functions (`Json.parse`, `Json.compress`) are inverse and that a provider's argument text is read as written (`outcomeOf_record`'s hypothesis `hp`; `Stored`'s "what is not proved"). This suite
checks exactly that, on real text: the arguments a provider sends (compact JSON with escapes and non-ASCII), the journal's record line through `compress` and `parse`, and a stored reply's text carrying a `finish`.
Admission (the new-test discipline): oracle is the toolchain's own text codec and the recorded shape of a provider's call and arbitrarily large text (no cap exists, so the whole must survive); scripts/mock_llm.py emits `json.dumps` arguments, as providers do; every case here fails if
the codec or the escapes change behaviour, and no theorem covers it. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OutcomeCheck
open LungSpec LungSpec.Outcome LeanJson.Compat
open VbmWork (Outcome)   -- the vocabulary package's typed outcome (decision 0037)

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef 0
  let nR ← IO.mkRef 0
  let expect := fun (what : String) (ok : Bool) => do
    nR.modify (· + 1)
    if !ok then IO.eprintln s!"[outcome] {what}"; badR.modify (· + 1)
  -- the arguments as a provider sends them (Python's json.dumps: ASCII escapes for non-ASCII, escaped quotes and newlines)
  let args := "{\"outcome\": \"done_with_assumptions\", \"assumptions\": [\"the values are out of scope: \\u00e9\\u65e5\\u672c, a \\\"quoted\\\" word\\nsecond line\"], \"evidence\": [{\"call\": \"call_1_0\", \"span\": \"ok\"}]}"
  expect "provider arguments (escapes, non-ASCII) read as the outcome they say" (((Json.parse args).toOption.bind parse) ==
    some (.doneWithAssumptions ["the values are out of scope: é日本, a \"quoted\" word\nsecond line"] [⟨"call_1_0", "ok"⟩]))
  expect "arguments that are not JSON are no outcome" (((Json.parse "{\"outcome\": \"done\"").toOption.bind parse) == none)
  -- the journal record through the real text codec: what a run writes is what --recover reads
  for o in [Outcome.done [], .doneWithAssumptions ["é日本 \"q\" \\ \n\t end"] [⟨"c\"1", "s\u0001"⟩], .blocked .readOnlyPath "paths: a, b" [], .needsClarification "q?" "go" [⟨"c", ""⟩]] do
    let entry := record o
    expect s!"the journal record of {repr o} reads back through compress and parse" (outcomeOf [.header "h", entry] == some o)
    -- and through the journal's own line codec
    expect s!"the journal line of {repr o} reads back" ((Entry.ofJson (Entry.toJson entry)).toOption.bind (fun e => outcomeOf [e]) == some o)
  -- NO CAPS: a huge reason and thousands of assumptions are stored whole, through the real text codec (a limit anywhere in parse, compress, the line codec or the reader would cut them)
  let hugeReason := String.ofList (List.replicate 2000000 'x') ++ "é日本 end"
  let hugeAs := (List.range 5000).map fun i => s!"assumption {i}: " ++ String.ofList (List.replicate 200 'a')
  let hugeArgs := (Json.mkObj [("outcome", "done_with_assumptions"), ("assumptions", Json.arr (hugeAs.map Json.str).toArray)]).compress
  expect "thousands of assumptions are read whole" (((Json.parse hugeArgs).toOption.bind parse) == some (.doneWithAssumptions hugeAs []))
  let hugeO := Outcome.blocked .missingInput hugeReason []
  expect "a 2 MB reason is read whole from the arguments" (((Json.parse (Outcome.toJson hugeO).compress).toOption.bind parse) == some hugeO)
  expect "and through the journal record and its line codec" ((Entry.ofJson (Entry.toJson (record hugeO))).toOption.bind (fun e => outcomeOf [e]) == some hugeO)
  expect "and the report carries all of it" ((render hugeO).length == hugeReason.length + "[blocked(missingInput): ]".length)
  -- a stored reply with a python call and a finish, as the store holds it (text), read by the report
  let calls : Array Stored.Call := #[⟨"call_1", "python", "{\"code\":\"open('a','w').write('é')\"}"⟩, ⟨"call_2", "finish", "{\"outcome\":\"done\",\"evidence\":[{\"call\":\"call_1\"}]}"⟩]
  let store := #["sys", Stored.encodeAssistant "" calls]
  expect "a stored reply's text carrying a finish ends in that outcome" (ofReport store false (.ref 1 1) == .done [⟨"call_1", ""⟩])
  -- the declaration the provider is sent is JSON with the tool's name (a provider refuses anything else)
  expect "the schema is JSON naming the tool" (match Json.parse schema.compress with
    | .ok j => getS (((j.getObjVal? "function").toOption).getD Json.null) "name" == some "finish"
    | .error _ => false)
  let bad ← badR.get
  let n ← nR.get
  if bad == 0 then IO.println s!"outcome check: the finish arguments, the journal record and a stored finish through the real text codec ({n} checks): ok"; return 0
  else IO.eprintln s!"[outcome] {bad} of {n} checks failed"; return 1

end Lung.OutcomeCheck
