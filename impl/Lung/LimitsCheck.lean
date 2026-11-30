import LungSpec
/-! # The limits of a run as `Limits.lean` decided them before the spec did (`LungSpec.RunLimits`)

The theorems say the environment's window wins, the provider is asked only when it did not name one, and a header reads back what a run wrote. They do not say the words, the
defaults and the order are those of `resolveLimits`, `discoverWindow` and `Limits.ofJson` as they stood. This suite writes the old code out (`old*`: the oracle) and compares
the spec's functions with it over the environments, headers and provider answers a run meets. Test code: not part of what `lung-agent` executes. -/
namespace Lung.LimitsCheck
open Lean LungSpec.RunLimits

/-- `Limits.ofJson` as it was, **plus the members later changes added**: the two cost weights (a header records them; an older one reads the defaults, `LungSpec.Policy.cachedPerMilleDefault`
and `outputPerMilleDefault`), the cache marker's setting (`cache`, `LungSpec.CacheMark`: absent in an older header, so it reads as no marker) and the money settings
(`spend`, this change's: an older header has none, which reads as off — read back by the spec's own `LungSpec.RunLimits.spendOf`, since the record of the money settings is the spec's
and not a second decision). Those are the only differences from the code it replaced (an older header names neither fixed budget either: they read as the values that reproduce what that run did). -/
def oldOfJson (j : Json) : Option Limits := do
  let n (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)
  let w ← n "window"
  pure { window := w, ctxBudget := (n "ctx_budget").getD (w / 2), excerptBudget := (n "excerpt_bytes").getD (3 * (w / 4) - 300), windowFrom := ((j.getObjVal? "window_from").toOption.bind (·.getStr?.toOption)).getD "journal",
         budget := ← n "budget", httpMs := ← n "http_ms", pyMs := ← n "py_ms", callsPerHour := ← n "calls_per_hour", followCap := (n "follow_cap").getD 16,
         cachedPerMille := (n "cost_cached_per_mille").getD LungSpec.Policy.cachedPerMilleDefault,
         outputPerMille := (n "cost_output_per_mille").getD LungSpec.Policy.outputPerMilleDefault,
         maxTokens := n "max_tokens", reasoning := (j.getObjVal? "reasoning").toOption.bind (·.getStr?.toOption),
         cache := (j.getObjVal? "cache").toOption.bind (·.getStr?.toOption), spend := LungSpec.RunLimits.spendOf (LungSpec.JsonBridge.ofLean j) }

/-- `Limits.toJson` as it was, **plus the members later changes added**: the header now says what a cached and an output token cost, and which cache marker the run's requests carry. -/
def oldToJson (l : Limits) : Json :=
  Json.mkObj [("window", l.window), ("window_from", l.windowFrom), ("budget", l.budget), ("http_ms", l.httpMs),
    ("py_ms", l.pyMs), ("calls_per_hour", l.callsPerHour), ("follow_cap", l.followCap),
    ("ctx_budget", l.ctxBudget), ("excerpt_bytes", l.excerptBudget),
    ("cost_cached_per_mille", l.cachedPerMille), ("cost_output_per_mille", l.outputPerMille),
    ("max_tokens", match l.maxTokens with | some n => Json.num n | none => Json.null),
    ("reasoning", match l.reasoning with | some s => Json.str s | none => Json.null),
    ("cache", match l.cache with | some s => Json.str s | none => Json.null),
    -- the money settings (decision 0032, this change's): allowance, fuse and prices, written as the spec's
    -- `LungSpec.RunLimits.spendJson` writes them and read back by `spendOf` (the oracle reads none: off is the old header)
    ("spend", match l.spend with | some s => LungSpec.JsonBridge.toLean (LungSpec.RunLimits.spendJson s) | none => Json.null)]

/-- `resolveLimits` as it was, over the environment and what the provider said when it was asked (`prov` is only read when no window was named, as the old code only asked then). -/
def oldResolve (env : String → Option String) (prov : Option Nat) : Limits :=
  let nat (k : String) : Option Nat := (env k).bind String.toNat?
  let d : Limits := {}
  let winEnv := nat "LUNG_WINDOW" <|> nat "LUNG_LIMIT"
  let provider := if winEnv.isSome then none else prov
  let (window, from_) := match LungSpec.Policy.windowChoice winEnv provider d.window with
    | (w, .env) => (w, "LUNG_WINDOW")
    | (w, .provider) => (w, "the provider's model list")
    | (w, .fallback) => (w, "fallback: the provider did not say")
  { maxTokens := nat "LUNG_MAX_TOKENS", reasoning := (env "LUNG_REASONING").bind fun s => if s.isEmpty then none else some s, window, windowFrom := from_,
    budget := (nat "LUNG_BUDGET").getD d.budget, httpMs := (nat "LUNG_TIMEOUT_MS").getD d.httpMs,
    pyMs := (nat "LUNG_PY_TIMEOUT_MS").getD d.pyMs, callsPerHour := (nat "LUNG_CALLS_PER_HOUR").getD d.callsPerHour,
    followCap := (nat "LUNG_FOLLOW_CAP").getD d.followCap,
    ctxBudget := (nat "LUNG_CTX_BUDGET").getD window, excerptBudget := (nat "LUNG_EXCERPT_BYTES").getD (3 * (window / 4)),
    -- the two cost weights are this change's: the environment's per mille, or the default that reproduces the weights that were there
    cachedPerMille := (nat "LUNG_COST_CACHED_PERMILLE").getD LungSpec.Policy.cachedPerMilleDefault,
    outputPerMille := (nat "LUNG_COST_OUTPUT_PERMILLE").getD LungSpec.Policy.outputPerMilleDefault,
    -- and the cache marker's setting (this change's): `LUNG_CACHE`, read by `LungSpec.CacheMark.ofVar` (`cacheOf`)
    cache := LungSpec.CacheMark.record (LungSpec.RunLimits.cacheOf [("LUNG_CACHE", env "LUNG_CACHE")]) }

/-- `discoverWindow` as it was, after the request: what a body says (the debug line is none for a plain provider and when no model matched). -/
def oldDiscover (copilot : Bool) (model body : String) : Option Nat × Option String := Id.run do
  let .ok j := Json.parse body | return (none, none)
  let data := ((j.getObjVal? "data").toOption.bind (·.getArr?.toOption)).getD #[]
  if !copilot then
    for m in data do
      if ((m.getObjVal? "id").toOption.bind (·.getStr?.toOption)) == some model then
        if let some n := (m.getObjVal? "context_length").toOption.bind (·.getNat?.toOption) then return (some n, none)
    return (none, none)
  for m in data do
    if ((m.getObjVal? "id").toOption.bind (·.getStr?.toOption)) == some model then
      let lim := (m.getObjVal? "capabilities").toOption.bind (·.getObjVal? "limits" |>.toOption)
      let dbg := s!"[limits] {model}: {(lim.map (·.compress)).getD "no limits"}"
      let ctx := lim.bind (·.getObjVal? "max_context_window_tokens" |>.toOption) |>.bind (·.getNat?.toOption)
      let prompt := lim.bind (·.getObjVal? "max_prompt_tokens" |>.toOption) |>.bind (·.getNat?.toOption)
      match ctx, prompt with
      | some c, some p => return (some (min c p), some dbg)
      | some c, none => return (some c, some dbg)
      | none, some p => return (some p, some dbg)
      | none, none => return (none, some dbg)
  return (none, none)

def bodies : List String :=
  [ "not json", "", "{}", "[]", "{\"data\":[]}", "{\"data\":5}",
    "{\"data\":[{\"id\":\"m\",\"context_length\":1000}]}",
    "{\"data\":[{\"id\":\"m\"},{\"id\":\"m\",\"context_length\":2000}]}",
    "{\"data\":[{\"id\":\"x\",\"context_length\":7},{\"id\":\"m\",\"context_length\":8},{\"id\":\"m\",\"context_length\":9}]}",
    "{\"data\":[{\"id\":\"m\",\"context_length\":\"big\"}]}",
    "{\"data\":[{\"id\":7,\"context_length\":1}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{\"limits\":{\"max_context_window_tokens\":200000,\"max_prompt_tokens\":128000}}}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{\"limits\":{\"max_context_window_tokens\":100,\"max_prompt_tokens\":128000}}}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{\"limits\":{\"max_context_window_tokens\":300}}}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{\"limits\":{\"max_prompt_tokens\":400}}}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{\"limits\":{}}}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{}}]}",
    "{\"data\":[{\"id\":\"m\",\"capabilities\":{\"limits\":{\"max_context_window_tokens\":1}}},{\"id\":\"m\",\"capabilities\":{\"limits\":{\"max_context_window_tokens\":2}}}]}",
    "{\"data\":[{\"id\":\"other\",\"capabilities\":{\"limits\":{\"max_context_window_tokens\":9}}}]}",
    "{\"data\":[{\"id\":\"m\",\"context_length\":1000,\"capabilities\":{\"limits\":{\"max_context_window_tokens\":5}}}]}" ]

def values : List (Option String) := [none, some "", some "0", some "7", some "123456", some "abc", some "12x", some "-3", some " 5", some "99999999999999999999"]

def headers : List String :=
  [ (oldToJson {}).compress, (oldToJson { window := 4096, budget := 77, maxTokens := some 9, windowFrom := "LUNG_WINDOW", followCap := 3 }).compress,
    "{}", "not json", "{\"window\":1,\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5}",
    "{\"window\":1,\"window_from\":\"x\",\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5,\"follow_cap\":6,\"max_tokens\":7}",
    "{\"window\":1,\"budget\":2,\"http_ms\":3,\"py_ms\":4}", "{\"window\":\"1\",\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5}",
    "{\"window\":1,\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5,\"max_tokens\":null,\"follow_cap\":\"x\",\"window_from\":3}",
    "{\"window\":1,\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5,\"cost_cached_per_mille\":3,\"cost_output_per_mille\":600}",
    "{\"window\":1,\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5,\"cost_cached_per_mille\":\"x\",\"cost_output_per_mille\":null}",
    "{\"window\":1,\"budget\":2,\"http_ms\":3,\"py_ms\":4,\"calls_per_hour\":5,\"cost_cached_per_mille\":0,\"cost_output_per_mille\":0}" ]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let fail (s : String) : IO Unit := IO.eprintln s!"[limits] {s}"
  for h in headers do
    n := n + 1
    match Json.parse h with
    | .error _ => pure ()
    | .ok j =>
      let jc := LungSpec.JsonBridge.ofLean j
      if (oldOfJson j).map (·.toJson.compress) != (Limits.ofJson jc).map (·.toJson.compress) || ((oldOfJson j).isSome != (Limits.ofJson jc).isSome) then
        fail s!"header {h}: differs"; bad := bad + 1
  for l in [({} : Limits), { window := 1, budget := 0, maxTokens := some 0 }, { maxTokens := some 5, windowFrom := "the provider's model list", followCap := 0 }] do
    n := n + 1
    if (oldToJson l).compress != l.toJson.compress || (Limits.ofJson l.toJson) != some l then fail s!"limits {l.toJson.compress}: differs or does not read back"; bad := bad + 1
  for b in bodies do for cp in [false, true] do
    n := n + 1
    let (w, d) := oldDiscover cp "m" b
    let f := discover cp "m" b
    if f.window != w || f.debug != d then fail s!"discover {cp} {b}: differs"; bad := bad + 1
  -- nothing below the model's window is invented: unset, the working context IS the window (and so the prompt limit), and the caps scale from it
  for w in [1, 400, 4000, 79999, 80000, 80001, 128000, 1000000, 9000000] do
    n := n + 1
    let l := fromEnv [("LUNG_WINDOW", some (toString w))] none
    if l.window != w || l.ctxBudget != w || l.ctxLimit != w then
      fail s!"window {w}: the unset working context is not the window ({l.ctxBudget}, limit {l.ctxLimit})"; bad := bad + 1
    if l.ctxLimit > w || l.admitCap > l.ctxLimit / 4 || LungSpec.Policy.estimateTokens l.excerptBytes > l.admitCap then fail s!"window {w}: the ceiling or the cap is broken"; bad := bad + 1
    let named := fromEnv [("LUNG_WINDOW", some (toString w)), ("LUNG_CTX_BUDGET", some "1000")] none
    if named.ctxBudget != 1000 then fail s!"window {w}: a named LUNG_CTX_BUDGET did not win"; bad := bad + 1
  -- the environment: every variable on its own, the window names together, and each value shape
  let ks := vars
  for k in ks do for v in values do for pv in [none, some 4242] do
    n := n + 1
    let e : Env := ks.map fun k' => (k', if k' == k then v else none)
    if fromEnv e pv != oldResolve (fun q => (e.lookup q).bind id) pv then fail s!"env {k}={v} provider {pv}: differs"; bad := bad + 1
    if (askProvider e).isSome != (oldResolve (fun q => (e.lookup q).bind id) (some 1)).windowFrom.startsWith "the provider" then
      fail s!"env {k}={v}: the provider is asked wrongly"; bad := bad + 1
  for w1 in values do for w2 in values do for pv in [none, some 4242] do
    n := n + 1
    let e : Env := [("LUNG_WINDOW", w1), ("LUNG_LIMIT", w2), ("LUNG_BUDGET", some "5"), ("LUNG_FOLLOW_CAP", some "2")]
    if fromEnv e pv != oldResolve (fun q => (e.lookup q).bind id) pv then fail s!"windows {w1} {w2} provider {pv}: differs"; bad := bad + 1
  if (askProvider []).map (·.path) != some "/models" || (askProvider []).map (·.timeoutMs) != some 20000 then fail "the request changed"; bad := bad + 1
  -- the cost weights are the run's (`fromEnv_costWeights`): the environment's per mille, or the default that reproduces the weights that were there, junk and unset alike
  for kv in [[], [("LUNG_COST_CACHED_PERMILLE", some "3"), ("LUNG_COST_OUTPUT_PERMILLE", some "600")], [("LUNG_COST_CACHED_PERMILLE", some "abc")],
             [("LUNG_COST_OUTPUT_PERMILLE", some "-1")], [("LUNG_COST_CACHED_PERMILLE", some ""), ("LUNG_COST_OUTPUT_PERMILLE", some "0")]] do
    n := n + 1
    let e : Env := kv
    let d : Limits := {}
    if (fromEnv e none).cachedPerMille != (Env.nat e "LUNG_COST_CACHED_PERMILLE").getD d.cachedPerMille ||
        (fromEnv e none).outputPerMille != (Env.nat e "LUNG_COST_OUTPUT_PERMILLE").getD d.outputPerMille then
      fail s!"cost weights {kv}: not the run's"; bad := bad + 1
  if bad == 0 then IO.println s!"limits: the environment's window, the provider's list and the header read the same as the code they replaced on {n} cases: ok"
  return if bad == 0 then 0 else 1

end Lung.LimitsCheck
