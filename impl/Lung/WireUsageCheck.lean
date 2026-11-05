import LungSpec
import LeanJson.Parse
import Lean.Data.Json
/-! # The provider's usage report as `Llm.parseCache` read it before the pinned parser (`LungSpec.WireUsage`)

The theorems say what `cache` picks out of a `LeanJson.Value`. They do not say the pair (`LeanJson.parseFast`, then `cache`) answers what the `Lean.Json` code answered. This suite writes the old
code out (`oldCache`: the oracle) and compares the pair with it over replies of every shape the usage field takes. Where the two parsers may differ, the strict pinned one refuses and the old
one accepted (lone surrogates, depth past 512), and a count in exponent form (`1e2`) is no count: those inputs are listed apart and judged by the documented rule (a refused reply reports no usage). Test code: not part of what `lung-agent` executes. -/
namespace Lung.WireUsageCheck
open Lean LungSpec

/-- `Llm.parseCache` as it was. -/
def oldCache (resp : String) : Option (Nat × Nat) := do
  let j ← (Json.parse resp).toOption
  let u ← (j.getObjVal? "usage").toOption
  let pt ← (u.getObjVal? "prompt_tokens").toOption >>= fun t => t.getNat?.toOption
  let ct := ((u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  pure (pt, ct)

/-- The pair the new `Llm.parseCache` is: the pinned parser, then the spec's pick. -/
def newCache (resp : String) : Option (Nat × Nat) := (LeanJson.parseFast resp.toUTF8).toOption.bind WireUsage.cache

def usage (body : String) : String := "{\"id\":\"x\",\"usage\":" ++ body ++ "}"

/-- Replies the usage field takes in practice and at its edges (a reply of any JSON text: the top level need not be an object). -/
def corpus : List String :=
  [ usage "{\"prompt_tokens\":120,\"prompt_tokens_details\":{\"cached_tokens\":100}}"
  , usage "{\"prompt_tokens\":120}"
  , usage "{\"prompt_tokens\":0,\"prompt_tokens_details\":{\"cached_tokens\":0}}"
  , usage "{\"prompt_tokens\":7,\"completion_tokens\":3,\"total_tokens\":10,\"prompt_tokens_details\":{\"cached_tokens\":5,\"audio_tokens\":0}}"
  , usage "{\"prompt_tokens\":12345678901234567890,\"prompt_tokens_details\":{\"cached_tokens\":1}}"
  , usage "{\"prompt_tokens\":-1}", usage "{\"prompt_tokens\":1.5}", usage "{\"prompt_tokens\":\"12\"}", usage "{\"prompt_tokens\":null}", usage "{\"prompt_tokens\":true}"
  , usage "{\"prompt_tokens\":[1]}", usage "{\"completion_tokens\":3}", usage "{}", usage "[]", usage "null", usage "\"usage\"", usage "12"
  , usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":{\"cached_tokens\":-4}}", usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":{\"cached_tokens\":2.5}}"
  , usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":{\"cached_tokens\":\"4\"}}", usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":{\"cached_tokens\":null}}"
  , usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":{}}", usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":null}", usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":[]}"
  , usage "{\"prompt_tokens\":9,\"prompt_tokens_details\":5}"
  , usage "{\"prompt_tokens\":1,\"prompt_tokens\":2}", usage "{\"prompt_tokens\":1,\"prompt_tokens_details\":{\"cached_tokens\":1,\"cached_tokens\":2}}"
  , "{\"usage\":{\"prompt_tokens\":3},\"usage\":{\"prompt_tokens\":4}}"
  , "{}", "[]", "null", "", "   ", "{", "{\"usage\":", "not json", "{\"usage\":{\"prompt_tokens\":5}} trailing", "  {\"usage\":{\"prompt_tokens\":5}}  \n"
  , "{\"choices\":[{\"message\":{\"content\":\"hi\"}}],\"usage\":{\"prompt_tokens\":42,\"completion_tokens\":1,\"prompt_tokens_details\":{\"cached_tokens\":40}}}"
  , "{\"usage\":{\"prompt_tokens\":01}}", "{\"usage\":{\"prompt_tokens\":100.0}}"
  , "{\"u\\u0073age\":{\"prompt_tokens\":8}}", "{\"usage\":{\"prompt_tokens\":8,}}", "{'usage':{}}" ]

/-- Inputs where the strict pinned parser refuses what `Lean.Json` accepted: the rule is that no usage is reported. -/
def strictOnly : List String :=
  [ "{\"usage\":{\"prompt_tokens\":5},\"x\":\"\\ud800\"}"                          -- a lone surrogate escape
  , String.join (List.replicate 600 "[") ++ String.join (List.replicate 600 "]") ] -- nested past maxDepth (512)

/-- The one place the pick differs on purpose: `Lean.Json` reads the exponent form `1e2` as the natural 100; a count is a plain natural (`natOf_exp`), so the spec reads none. -/
def exponentForm : String := "{\"usage\":{\"prompt_tokens\":1e2}}"

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for s in corpus do
    n := n + 1
    if oldCache s != newCache s then
      IO.eprintln s!"[wire-usage check] FAILED: {s.take 80}: old {repr (oldCache s)}, new {repr (newCache s)}"; bad := bad + 1
  for s in strictOnly do
    n := n + 1
    if newCache s != none then IO.eprintln s!"[wire-usage check] FAILED: a refused text reports a usage: {s.take 60}"; bad := bad + 1
  n := n + 1
  if oldCache exponentForm != some (100, 0) || newCache exponentForm != none then IO.eprintln "[wire-usage check] FAILED: the exponent form is not the documented difference"; bad := bad + 1
  -- the corpus is not vacuous: it has reports, refusals and the default cached count
  let somes := corpus.filter fun s => (newCache s).isSome
  if somes.length < 10 || (corpus.length - somes.length) < 20 then IO.eprintln s!"[wire-usage check] FAILED: the corpus is lopsided ({somes.length} reports of {corpus.length})"; bad := bad + 1
  if newCache (usage "{\"prompt_tokens\":120,\"prompt_tokens_details\":{\"cached_tokens\":100}}") != some (120, 100) then IO.eprintln "[wire-usage check] FAILED: the usual report"; bad := bad + 1
  if bad == 0 then IO.println s!"wire usage: the pinned parser and the spec's pick answer {n} replies exactly as Lean.Json and the string-keyed lookups did (and refuse what it is strict about): ok"; return 0
  else return 1

end Lung.WireUsageCheck
