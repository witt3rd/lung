import LeanJson.Compat
import LungSpec.Policy
import LungSpec.SpendRun
import LungSpec.CacheMark
import LungSpec.JsonRead
import LungSpec.WireReply
/-! # The limits of a run, and where each comes from, as functions (glue F1a: `Lung.Limits`'s deciding code)

`Lung.resolveLimits` read eight environment variables, chose where the context window comes from, and `discoverWindow` asked the provider for its model list, found the
model in it and picked a number out of what the provider said (the window, or the smaller of the window and the prompt cap for a Copilot model). `Limits.ofJson` read the
limits back from a journal's header. Here each is a function; the handler reads the variables `vars` names, performs the one request `askProvider` asks for, and hands the
text it got back to `discover`.

* **Lung does not limit what a model may produce or read** (`fromEnv_maxTokens`): `max_tokens` is the environment's or nothing, never invented; the defaults are written once.
* **The window is the environment's, then the provider's, then the fallback** (`fromEnv_window_env`, `fromEnv_window_provider`, `fromEnv_window_fallback`), and the provider is
  asked exactly when the environment did not name one (`askProvider_iff`): a named window never costs a request.
* **What the provider says** (`discover_plain`, `discover_copilot`, `promptWindow_le_ctx`, `promptWindow_le_prompt`, `promptWindow_ctx`, `promptWindow_prompt`): for a plain provider the first
  entry of the list that names the model *and* says its `context_length`; for Copilot the first entry that names the model, and the smaller of its context window and its prompt cap when it
  gives both. An answer that is not JSON, or has no such model, is no window (`discover_unparsed`), never a made-up one.
* **What a run writes, a replay reads back** (`ofJson_toJson`): the header's limits round-trip, so a recovery uses the limits the run had.

What is **not** proved: that the handler reads the variables `vars` names and sends the request `windowAsk` is; that the provider answers what it answered; that a request that
fails is no window (the handler's `try`). `impl/Lung/LimitsCheck.lean` pins every function against the code `Limits.lean` held. -/
-- The header's round trip is one `simp` over a fifteen-field record: the default heartbeat budget does not reach it.
set_option maxHeartbeats 1000000

namespace LungSpec.RunLimits
open LeanJson.Compat LungSpec LungSpec.Records
open VbmLlm.OpenAI (Usage)

/-! ### The limits -/

structure Limits where
  /-- Output cap sent to the provider. `none` (the default) sends no `max_tokens`: the model decides. -/
  maxTokens   : Option Nat := none
  /-- The reasoning effort asked of the model (`LUNG_REASONING`: the model's own word, `low`, `none`, ...; its model list says which it takes). None: nothing is sent and the model's default stands. -/
  reasoning   : Option String := none
  /-- The model's context window, in tokens. -/
  window      : Nat := 0
  /-- Where `window` came from (`LUNG_WINDOW` or the provider's model list). -/
  windowFrom  : String := "LUNG_WINDOW"
  /-- Cost units an agent may spend (cost-weighted tokens). Bounds a run when exact-dollar accounting is not supplied;
  with `spend` active it is **not enforced**: one limit, not two (decision 0032). -/
  budget      : Nat := 5000000
  /-- The **money** settings (decision 0032): `none` when no fuse or prices are supplied; `some` holds the dollar
  allowance, the dollar fuse and the route's prices, read exactly (`LungSpec.SpendRun.settingsOf`). -/
  spend       : Option SpendRun.Settings := none
  /-- HTTP deadline per model call: how long a route may be silent (no byte received), not how long an answer may take: a route that never answers
  is a stall (`FailureKind.providerStall`) after this and one retry. -/
  httpMs      : Nat := 90000
  /-- Python strike wall clock. -/
  pyMs        : Nat := 600000
  /-- Model calls per hour on this machine, all processes (a safety breaker, `Breaker.lean`). -/
  callsPerHour : Nat := 300
  /-- Follow-ups (input from anyone but the commissioner) an agent holds at once, in a fixed ring (decision 0009). Its own bound, separate from every other
  queue: a full ring refuses the next follow-up with the typed `queueFull`, journaled, and never blocks a steer. Memory is at most this times the admission cap. -/
  followCap   : Nat := 16
  /-- The working-context budget, in tokens (`LUNG_CTX_BUDGET`): past it old blocks are elided to store handles. Unset, it is the model's window (`fromEnv`): nothing below the window is invented. -/
  ctxBudget   : Nat := 0
  /-- The bytes of head and tail one tool output may show before its whole is spilled out of line (`LUNG_EXCERPT_BYTES`); fixed, never derived from the window. -/
  excerptBudget : Nat := 0
  /-- What a cached prompt token costs, in per mille of an uncached one (`LUNG_COST_CACHED_PERMILLE`): the model's price, not a cap. -/
  cachedPerMille : Nat := Policy.cachedPerMilleDefault
  /-- What a completion token costs, in per mille of an uncached prompt token (`LUNG_COST_OUTPUT_PERMILLE`): the model's price, not a cap. -/
  outputPerMille : Nat := Policy.outputPerMilleDefault
  /-- The cache marker the requests carry (`LUNG_CACHE`, `LungSpec.CacheMark`): the word of the setting in force, `none` for a route that needs no marker.
  Nothing related to what a model may read or produce: a hint that makes a later request read the prefix the earlier one sent. -/
  cache : Option String := none
  deriving DecidableEq

/-- The prompt limit the machine works under (the agent's `limit`): twice the working budget, the model's window only a ceiling over it (`Policy.ctxLimitOf`). Every threshold the machine derives
(elision at half of it, compaction at three quarters, the note an eighth, the kept tail a quarter) comes from this, so none reads the window except through the ceiling (`Policy.ctxLimitOf_window_free`). -/
def Limits.ctxLimit (l : Limits) : Nat := Policy.ctxLimitOf l.ctxBudget l.window

/-- The largest single input the agent admits, in tokens: a quarter of the prompt limit (the commission and every steer must fit it; a tool result is excerpted to the fixed budget long before). -/
def Limits.admitCap (l : Limits) : Nat := Policy.admitCapOf l.ctxLimit

/-- The bytes of head and tail one text bound for the context shows, in UTF-8 bytes (the unit sizes are estimated in), with room for the excerpt note: the fixed budget (a small limit makes it smaller). -/
def Limits.excerptBytes (l : Limits) : Nat := Policy.excerptBytesOf l.excerptBudget l.ctxLimit

/-- Reserve kept for the final call. -/
def Limits.reserve (l : Limits) : Nat := Policy.reserveOf l.budget

/-- **What a call costs the run**: `Policy.weightedCost` under the run's weights, of the prompt and cached tokens the provider reported, its completion tokens or the ones its total leaves, else
its bare total. `refold` supplies what a report left out (`Lung.Native.refold` reads a report the library models, `LungSpec.AnthropicReply` one that also carries cache writes and a fresh input). -/
def limitsCost (l : Limits) (refold : Option Usage → Option Nat → Option Nat × Option Nat) : Option Usage → Nat :=
  WireReply.cost refold l.cachedPerMille l.outputPerMille

/-- **The cost of a call under the run's weights**: the report's own counts when it gives both, else the recovered pair, else the bare total. -/
theorem limitsCost_split (l : Limits) (refold : Option Usage → Option Nat → Option Nat × Option Nat) (u : Usage) (p c : Nat)
    (hp : u.promptTokens = some p) (hc : u.completionTokens = some c) :
    limitsCost l refold (some u) = Policy.weightedCost l.cachedPerMille l.outputPerMille p (u.cachedTokens.getD 0) c :=
  WireReply.cost_split refold l.cachedPerMille l.outputPerMille u p c hp hc

/-- **A run that sets no weights charges what `weightedCost` charges**: the run's cost is the old function of the report's own prompt and completion counts. -/
theorem limitsCost_default (refold : Option Usage → Option Nat → Option Nat × Option Nat) (u : Usage) (p c : Nat)
    (hp : u.promptTokens = some p) (hc : u.completionTokens = some c) :
    limitsCost {} refold (some u) = Policy.weightedCost Policy.cachedPerMilleDefault Policy.outputPerMilleDefault p (u.cachedTokens.getD 0) c := by
  simp [limitsCost, WireReply.cost, hp, hc]

/-- **The money settings as the journal's header writes them**: the allowance and the fuse in picodollars, and the route's
three prices (a JSON `null` where there is none, so an absence is never read as a zero price). -/
def spendJson (s : SpendRun.Settings) : Json :=
  Json.mkObj
    [ ("allowance_pico", (s.allowance : Json)), ("fuse_pico", (s.fuse : Json))
    , ("price_in", match s.prices with | some p => (p.inP : Json) | none => Json.null)
    , ("price_cached", match s.prices with | some p => (p.cachedP : Json) | none => Json.null)
    , ("price_out", match s.prices with | some p => (p.outP : Json) | none => Json.null) ]

/-- **The money settings of one `spend` object**: its allowance and fuse (in picodollars) and the route's three prices,
when it carries any. A missing amount is `none` — a `spend` object that says nothing is no setting. -/
def spendObj (o : Json) : Option SpendRun.Settings :=
  match jreq o "allowance_pico", jreq o "fuse_pico" with
  | some allowance, some fuse =>
    let p (k : String) : Option Nat := jreq o k
    let prices :=
      if (p "price_in").isNone ∧ (p "price_cached").isNone ∧ (p "price_out").isNone then none
      else some { inP := (p "price_in").getD 0, cachedP := (p "price_cached").getD 0, outP := (p "price_out").getD 0 }
    some { allowance, fuse, prices }
  | _, _ => none

/-- **The money settings a header records** (`spend`): the object `spendObj` reads, and `none` when the header carries no
object at all (a run with the feature off, which is what every header written before this setting means). -/
def spendOf (j : Json) : Option SpendRun.Settings :=
  match (j.getObjVal? "spend").toOption with
  | none => none
  | some o => spendObj o

/-- The limits a header records: the five numbers are required; the source reads as `journal` and the follow-up bound as 16 where an older header has none. An older header has no context budget or
excerpt budget either: they read as the values that reproduce what that run did (half the window, so the limit is the window; the excerpt a quarter of the window, less the note's room). An older
header has no cost weights either: they read as the defaults, the weights that run's `weightedCost` charged. -/
def Limits.ofJson (j : Json) : Option Limits := do
  let n (k : String) : Option Nat := jreq j k
  let w ← n "window"
  pure { window := w, windowFrom := ((j.getObjVal? "window_from").toOption.bind (·.getStr?.toOption)).getD "journal",
         budget := ← n "budget", httpMs := ← n "http_ms", pyMs := ← n "py_ms", callsPerHour := ← n "calls_per_hour", followCap := (n "follow_cap").getD 16,
         ctxBudget := (n "ctx_budget").getD (w / 2), excerptBudget := (n "excerpt_bytes").getD (Policy.bytesForTokens (w / 4) - Policy.noteBytes),
         cachedPerMille := (n "cost_cached_per_mille").getD Policy.cachedPerMilleDefault,
         outputPerMille := (n "cost_output_per_mille").getD Policy.outputPerMilleDefault,
         maxTokens := n "max_tokens", reasoning := (j.getObjVal? "reasoning").toOption.bind (·.getStr?.toOption),
         cache := (j.getObjVal? "cache").toOption.bind (·.getStr?.toOption), spend := spendOf j }

/-- What the journal's header records of a run's limits. -/
def Limits.fields (l : Limits) : List (String × Json) :=
  [("window", (l.window : Json)), ("window_from", Json.str l.windowFrom), ("budget", (l.budget : Json)), ("http_ms", (l.httpMs : Json)),
   ("py_ms", (l.pyMs : Json)), ("calls_per_hour", (l.callsPerHour : Json)), ("follow_cap", (l.followCap : Json)),
   ("ctx_budget", (l.ctxBudget : Json)), ("excerpt_bytes", (l.excerptBudget : Json)),
   ("cost_cached_per_mille", (l.cachedPerMille : Json)), ("cost_output_per_mille", (l.outputPerMille : Json)),
   ("max_tokens", match l.maxTokens with | some n => (n : Json) | none => Json.null),
   ("reasoning", match l.reasoning with | some s => Json.str s | none => Json.null),
   ("cache", match l.cache with | some s => Json.str s | none => Json.null),
   ("spend", match l.spend with | some s => spendJson s | none => Json.null)]

def Limits.keys : List String :=
  ["window", "window_from", "budget", "http_ms", "py_ms", "calls_per_hour", "follow_cap", "ctx_budget", "excerpt_bytes", "cost_cached_per_mille", "cost_output_per_mille", "max_tokens", "reasoning", "cache", "spend"]

def Limits.toJson (l : Limits) : Json := Json.mkObj l.fields

/-- A key of a header reads back its value, when the keys are distinct. -/
theorem Limits.get {l : Limits} {k : String} {v : Json} (hm : (k, v) ∈ l.fields) : l.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get l.fields Limits.keys (by simp [Limits.fields, Limits.keys]) (by decide) hm

private theorem spendJson_get (s : SpendRun.Settings) {k : String} {v : Json}
    (hm : (k, v) ∈ [ ("allowance_pico", (s.allowance : Json)), ("fuse_pico", (s.fuse : Json))
    , ("price_in", match s.prices with | some p => (p.inP : Json) | none => Json.null)
    , ("price_cached", match s.prices with | some p => (p.cachedP : Json) | none => Json.null)
    , ("price_out", match s.prices with | some p => (p.outP : Json) | none => Json.null) ]) :
    (spendJson s).getObjVal? k = .ok v :=
  Records.mkObj_get _ ["allowance_pico", "fuse_pico", "price_in", "price_cached", "price_out"] rfl (by decide) hm

/-- **The header's allowance is the run's**: the number a `spend` object carries under `allowance_pico` reads back as
exactly the picodollars the settings hold. -/
theorem spendJson_allowance (s : SpendRun.Settings) : jreq (spendJson s) "allowance_pico" = some s.allowance :=
  Records.jreq_of (spendJson_get s (by simp))

/-- **The header's fuse is the run's**. -/
theorem spendJson_fuse (s : SpendRun.Settings) : jreq (spendJson s) "fuse_pico" = some s.fuse :=
  Records.jreq_of (spendJson_get s (by simp))

/-- **A `spend` object reads back the settings it was written from**: the allowance, the fuse and the prices a header
records are the ones the run had. -/
theorem spendObj_spendJson (s : SpendRun.Settings) : spendObj (spendJson s) = some s := by
  obtain ⟨a, f, pr⟩ := s
  have ha : jreq (spendJson ⟨a, f, pr⟩) "allowance_pico" = some a := spendJson_allowance ⟨a, f, pr⟩
  have hf : jreq (spendJson ⟨a, f, pr⟩) "fuse_pico" = some f := spendJson_fuse ⟨a, f, pr⟩
  cases pr with
  | none =>
    have g1 : (spendJson ⟨a, f, none⟩).getObjVal? "price_in" = .ok Json.null := spendJson_get ⟨a, f, none⟩ (by simp)
    have g2 : (spendJson ⟨a, f, none⟩).getObjVal? "price_cached" = .ok Json.null := spendJson_get ⟨a, f, none⟩ (by simp)
    have g3 : (spendJson ⟨a, f, none⟩).getObjVal? "price_out" = .ok Json.null := spendJson_get ⟨a, f, none⟩ (by simp)
    have h1 : jreq (spendJson ⟨a, f, none⟩) "price_in" = none := by rw [jreq, g1]; rfl
    have h2 : jreq (spendJson ⟨a, f, none⟩) "price_cached" = none := by rw [jreq, g2]; rfl
    have h3 : jreq (spendJson ⟨a, f, none⟩) "price_out" = none := by rw [jreq, g3]; rfl
    simp [spendObj, ha, hf, h1, h2, h3]
  | some p =>
    obtain ⟨i, c, o⟩ := p
    have h1 : jreq (spendJson ⟨a, f, some ⟨i, c, o⟩⟩) "price_in" = some i := Records.jreq_of (spendJson_get _ (by simp))
    have h2 : jreq (spendJson ⟨a, f, some ⟨i, c, o⟩⟩) "price_cached" = some c := Records.jreq_of (spendJson_get _ (by simp))
    have h3 : jreq (spendJson ⟨a, f, some ⟨i, c, o⟩⟩) "price_out" = some o := Records.jreq_of (spendJson_get _ (by simp))
    simp [spendObj, ha, hf, h1, h2, h3]

/-- **A header's money settings read back what a run wrote**: `spendOf` on the header `spendJson` wrote is the run's
settings, so a recovery spends under the settings the run had. -/
theorem spendOf_fields (s : SpendRun.Settings) : spendOf (Limits.toJson { spend := some s }) = some s := by
  have hget : (Limits.toJson { spend := some s }).getObjVal? "spend" = .ok (spendJson s) :=
    Limits.get (by simp [Limits.fields])
  simp only [spendOf, hget, Except.toOption, spendObj_spendJson]

/-- **What a run writes, a replay reads back.** -/
theorem ofJson_toJson (l : Limits) : Limits.ofJson l.toJson = some l := by
  have h0 : l.toJson.getObjVal? "window" = .ok (l.window : Json) := Limits.get (by simp [Limits.fields])
  have h1 : l.toJson.getObjVal? "window_from" = .ok (Json.str l.windowFrom) := Limits.get (by simp [Limits.fields])
  have h2 : l.toJson.getObjVal? "budget" = .ok (l.budget : Json) := Limits.get (by simp [Limits.fields])
  have h3 : l.toJson.getObjVal? "http_ms" = .ok (l.httpMs : Json) := Limits.get (by simp [Limits.fields])
  have h4 : l.toJson.getObjVal? "py_ms" = .ok (l.pyMs : Json) := Limits.get (by simp [Limits.fields])
  have h5 : l.toJson.getObjVal? "calls_per_hour" = .ok (l.callsPerHour : Json) := Limits.get (by simp [Limits.fields])
  have h6 : l.toJson.getObjVal? "follow_cap" = .ok (l.followCap : Json) := Limits.get (by simp [Limits.fields])
  have h8 : l.toJson.getObjVal? "ctx_budget" = .ok (l.ctxBudget : Json) := Limits.get (by simp [Limits.fields])
  have h9 : l.toJson.getObjVal? "excerpt_bytes" = .ok (l.excerptBudget : Json) := Limits.get (by simp [Limits.fields])
  have h11 : l.toJson.getObjVal? "cost_cached_per_mille" = .ok (l.cachedPerMille : Json) := Limits.get (by simp [Limits.fields])
  have h12 : l.toJson.getObjVal? "cost_output_per_mille" = .ok (l.outputPerMille : Json) := Limits.get (by simp [Limits.fields])
  have h7 : jreq l.toJson "max_tokens" = l.maxTokens := by
    cases hm : l.maxTokens with
    | none =>
      have : l.toJson.getObjVal? "max_tokens" = .ok Json.null := Limits.get (by simp [Limits.fields, hm])
      simp only [jreq, this]; rfl
    | some n =>
      have : l.toJson.getObjVal? "max_tokens" = .ok (n : Json) := Limits.get (by simp [Limits.fields, hm])
      exact Records.jreq_of this
  have h10 : (l.toJson.getObjVal? "reasoning").toOption.bind (·.getStr?.toOption) = l.reasoning := by
    cases hr : l.reasoning with
    | none =>
      have : l.toJson.getObjVal? "reasoning" = .ok Json.null := Limits.get (by simp [Limits.fields, hr])
      simp only [this]; rfl
    | some s =>
      have : l.toJson.getObjVal? "reasoning" = .ok (Json.str s) := Limits.get (by simp [Limits.fields, hr])
      simp only [this]; rfl
  have h14 : spendOf l.toJson = l.spend := by
    cases hs : l.spend with
    | none =>
      have hnull : l.toJson.getObjVal? "spend" = .ok Json.null := Limits.get (by simp [Limits.fields, hs])
      simp only [spendOf, hnull, Except.toOption]
      rfl
    | some s =>
      have hsp : l.toJson.getObjVal? "spend" = .ok (spendJson s) := Limits.get (by simp [Limits.fields, hs])
      simp only [spendOf, hsp, Except.toOption, spendObj_spendJson]
  have h13 : (l.toJson.getObjVal? "cache").toOption.bind (·.getStr?.toOption) = l.cache := by
    cases hc : l.cache with
    | none =>
      have : l.toJson.getObjVal? "cache" = .ok Json.null := Limits.get (by simp [Limits.fields, hc])
      simp only [this]; rfl
    | some s =>
      have : l.toJson.getObjVal? "cache" = .ok (Json.str s) := Limits.get (by simp [Limits.fields, hc])
      simp only [this]; rfl
  simp only [Limits.ofJson, Records.jreq_of h0, Records.jreq_of h2, Records.jreq_of h3, Records.jreq_of h4, Records.jreq_of h5, Records.jreq_of h6, Records.jreq_of h8, Records.jreq_of h9, Records.jreq_of h11, Records.jreq_of h12, h7, h10, h1, h13, h14]
  simp [Except.toOption, Json.getStr?, pure, Except.pure]

/-! ### Where the window comes from -/

/-- What the handler read: the environment as a list of the variables `vars` names and what each held. -/
abbrev Env := List (String × Option String)

/-- The variables `resolveLimits` reads, in the order it read them. -/
def vars : List String :=
  ["LUNG_WINDOW", "LUNG_LIMIT", "LUNG_MAX_TOKENS", "LUNG_BUDGET", "LUNG_TIMEOUT_MS", "LUNG_PY_TIMEOUT_MS", "LUNG_CALLS_PER_HOUR", "LUNG_FOLLOW_CAP", "LUNG_CTX_BUDGET", "LUNG_EXCERPT_BYTES",
   "LUNG_COST_CACHED_PERMILLE", "LUNG_COST_OUTPUT_PERMILLE", "LUNG_REASONING",
   -- the money settings (decision 0032): the two dollar amounts and the route's three prices
   "LUNG_ALLOWANCE_USD", "LUNG_FUSE_USD", "LUNG_PRICE_IN", "LUNG_PRICE_CACHED", "LUNG_PRICE_OUT"]

/-- A variable as a natural: unset, or not a decimal, is none. -/
def Env.nat (e : Env) (k : String) : Option Nat := ((e.lookup k).bind id).bind String.toNat?

/-- A variable as text: unset or empty is none. -/
def Env.str (e : Env) (k : String) : Option String := ((e.lookup k).bind id).bind fun s => if s.isEmpty then none else some s

/-- The window the environment names: `LUNG_WINDOW`, or the old name `LUNG_LIMIT`. -/
def windowEnv (e : Env) : Option Nat := e.nat "LUNG_WINDOW" <|> e.nat "LUNG_LIMIT"

/-- The one request that asks a provider for its model list: the path under its base, and the deadline (a hung connection, not a long answer). -/
structure WindowAsk where
  path      : String := "/models"
  timeoutMs : Nat := 20000

/-- The provider is asked exactly when the environment names no window. -/
def askProvider (e : Env) : Option WindowAsk :=
  match windowEnv e with
  | some _ => none
  | none => some {}

theorem askProvider_iff (e : Env) : (askProvider e).isSome = (windowEnv e).isNone := by
  unfold askProvider; cases windowEnv e <;> rfl

/-- The words of where a window came from. -/
def fromWords : Policy.WindowFrom → String
  | .env => "LUNG_WINDOW"
  | .provider => "the provider's model list"

/-- **The refusal when neither `LUNG_WINDOW` nor the provider gives a context window**: a usage error naming `LUNG_WINDOW`, never a guessed default. -/
def windowRefusal : String := "usage: context window is unknown; set LUNG_WINDOW or use a provider whose model list reports it"

/-- The cache marker's setting, read from route data (`Lung.Models.Route.cache`): `LungSpec.CacheMark.settingOf`. -/
def cacheOf (routeCache : Option String) : Option CacheMark.Setting := CacheMark.settingOf routeCache

/-- **Off unless the route asks for it**: no cache setting (or an empty one, or a word the set does not hold) means no cache marker, so a run without it sends today's
requests. A word outside the set is refused before anything is sent (`CacheMark.verdict`), never read as off. -/
theorem cacheOf_unset : cacheOf none = none := rfl

/-- **The value of the set turns the marker on.** -/
theorem cacheOf_breakpoint : cacheOf (some "breakpoint") = some .breakpoint := rfl

/-- An empty value is off, and so is an unset one. -/
theorem cacheOf_empty : cacheOf (some "") = none := rfl

/-- **A word outside the set reads as no setting here** — and the handler refuses it (`CacheMark.verdict`) before any request is made, so it is never silently off. -/
theorem cacheOf_other : cacheOf (some "on") = none := rfl

/-- **The money settings the environment names** (`LungSpec.SpendRun.settingsOf`):
`none` when no fuse or prices are supplied, and the refusal (a usage error's line) when a setting cannot be read. -/
def spendOfEnv (e : Env) : Except String (Option SpendRun.Settings) :=
  SpendRun.settingsOf fun k => (e.lookup k).bind id

/-- The limits of a run: the environment's overrides first, then what the provider said (`provider`, none when it was not asked or did not say); when neither names a window, a typed refusal naming `LUNG_WINDOW` (`windowRefusal`) rather than a guessed fallback. The cache marker comes from
route data (`cacheOf routeCache`, `Lung.Models.Route.cache`), and is an explicit setting — not a limit: it caps nothing a model reads or does. The money settings (`LungSpec.SpendRun`) are the environment's,
and with them active the cost units of `budget` are not enforced. A money setting that cannot be read leaves `spend` as `none` here: the handler refuses it before a run
starts (`Lung.Limits.moneyRefusal`), which is where a usage error belongs. -/
def fromEnv (e : Env) (provider : Option Nat) (routeCache : Option String := none) : Except String Limits :=
  match Policy.windowChoice (windowEnv e) provider with
  | none => .error windowRefusal
  | some (window, from_) =>
    let d : Limits := {}
    .ok { maxTokens := e.nat "LUNG_MAX_TOKENS"
          reasoning := e.str "LUNG_REASONING"
          window := window
          windowFrom := fromWords from_
          budget := (e.nat "LUNG_BUDGET").getD d.budget
          httpMs := (e.nat "LUNG_TIMEOUT_MS").getD d.httpMs
          pyMs := (e.nat "LUNG_PY_TIMEOUT_MS").getD d.pyMs
          callsPerHour := (e.nat "LUNG_CALLS_PER_HOUR").getD d.callsPerHour
          followCap := (e.nat "LUNG_FOLLOW_CAP").getD d.followCap
          ctxBudget := (e.nat "LUNG_CTX_BUDGET").getD window
          excerptBudget := (e.nat "LUNG_EXCERPT_BYTES").getD (Policy.bytesForTokens (Policy.admitCapOf window))
          cachedPerMille := (e.nat "LUNG_COST_CACHED_PERMILLE").getD d.cachedPerMille
          outputPerMille := (e.nat "LUNG_COST_OUTPUT_PERMILLE").getD d.outputPerMille
          cache := CacheMark.record (cacheOf routeCache)
          spend := (spendOfEnv e).toOption.bind id }

/-- **No reasoning level is invented**: it is the environment's, or none (the model's own default stands). -/
theorem fromEnv_reasoning (e : Env) (p : Option Nat) (l : Limits) (h : fromEnv e p = .ok l) :
    l.reasoning = e.str "LUNG_REASONING" := by
  unfold fromEnv at h
  cases hc : Policy.windowChoice (windowEnv e) p with
  | none => simp [hc] at h
  | some wf => simp [hc] at h; subst h; rfl

/-- **No cap is invented**: the output cap is the environment's, or none. -/
theorem fromEnv_maxTokens (e : Env) (p : Option Nat) (l : Limits) (h : fromEnv e p = .ok l) :
    l.maxTokens = e.nat "LUNG_MAX_TOKENS" := by
  unfold fromEnv at h
  cases hc : Policy.windowChoice (windowEnv e) p with
  | none => simp [hc] at h
  | some wf => simp [hc] at h; subst h; rfl

/-- The environment's window wins, and names itself. -/
theorem fromEnv_window_env (e : Env) (p : Option Nat) (w : Nat) (h : windowEnv e = some w) :
    ∃ l, fromEnv e p = .ok l ∧ l.window = w ∧ l.windowFrom = "LUNG_WINDOW" :=
  ⟨{ maxTokens := e.nat "LUNG_MAX_TOKENS"
     reasoning := e.str "LUNG_REASONING"
     window := w
     windowFrom := "LUNG_WINDOW"
     budget := (e.nat "LUNG_BUDGET").getD 5000000
     spend := (spendOfEnv e).toOption.bind id
     httpMs := (e.nat "LUNG_TIMEOUT_MS").getD 90000
     pyMs := (e.nat "LUNG_PY_TIMEOUT_MS").getD 600000
     callsPerHour := (e.nat "LUNG_CALLS_PER_HOUR").getD 300
     followCap := (e.nat "LUNG_FOLLOW_CAP").getD 16
     ctxBudget := (e.nat "LUNG_CTX_BUDGET").getD w
     excerptBudget := (e.nat "LUNG_EXCERPT_BYTES").getD (Policy.bytesForTokens (Policy.admitCapOf w))
     cachedPerMille := (e.nat "LUNG_COST_CACHED_PERMILLE").getD Policy.cachedPerMilleDefault
     outputPerMille := (e.nat "LUNG_COST_OUTPUT_PERMILLE").getD Policy.outputPerMilleDefault
     cache := CacheMark.record (cacheOf none) },
   by simp [fromEnv, h, Policy.windowChoice, fromWords], rfl, rfl⟩

/-- With none named, the provider's. -/
theorem fromEnv_window_provider (e : Env) (w : Nat) (h : windowEnv e = none) :
    ∃ l, fromEnv e (some w) = .ok l ∧ l.window = w ∧ l.windowFrom = "the provider's model list" :=
  ⟨{ maxTokens := e.nat "LUNG_MAX_TOKENS"
     reasoning := e.str "LUNG_REASONING"
     window := w
     windowFrom := "the provider's model list"
     budget := (e.nat "LUNG_BUDGET").getD 5000000
     spend := (spendOfEnv e).toOption.bind id
     httpMs := (e.nat "LUNG_TIMEOUT_MS").getD 90000
     pyMs := (e.nat "LUNG_PY_TIMEOUT_MS").getD 600000
     callsPerHour := (e.nat "LUNG_CALLS_PER_HOUR").getD 300
     followCap := (e.nat "LUNG_FOLLOW_CAP").getD 16
     ctxBudget := (e.nat "LUNG_CTX_BUDGET").getD w
     excerptBudget := (e.nat "LUNG_EXCERPT_BYTES").getD (Policy.bytesForTokens (Policy.admitCapOf w))
     cachedPerMille := (e.nat "LUNG_COST_CACHED_PERMILLE").getD Policy.cachedPerMilleDefault
     outputPerMille := (e.nat "LUNG_COST_OUTPUT_PERMILLE").getD Policy.outputPerMilleDefault
     cache := CacheMark.record (cacheOf none) },
   by simp [fromEnv, h, Policy.windowChoice, fromWords], rfl, rfl⟩

/-- With neither, a typed refusal naming `LUNG_WINDOW`. -/
theorem fromEnv_window_unknown (e : Env) (h : windowEnv e = none) :
    fromEnv e none = .error windowRefusal := by
  simp [fromEnv, h, Policy.windowChoice]

/-- **No cap is invented below the model's window**: the working-context budget is the environment's, or the model's window itself; the excerpt size is the environment's or the default. -/
theorem fromEnv_ctxBudget (e : Env) (p : Option Nat) (l : Limits) (h : fromEnv e p = .ok l) :
    l.ctxBudget = (e.nat "LUNG_CTX_BUDGET").getD l.window ∧
    l.excerptBudget = (e.nat "LUNG_EXCERPT_BYTES").getD (Policy.bytesForTokens (Policy.admitCapOf l.window)) := by
  unfold fromEnv at h
  cases hc : Policy.windowChoice (windowEnv e) p with
  | none => simp [hc] at h
  | some wf => simp [hc] at h; subst h; exact ⟨rfl, rfl⟩

/-- **The cache marker is the route's setting, and its own word is what the journal records**: off unless the route asks for it (`CacheMark.record`). -/
theorem fromEnv_cache (e : Env) (p : Option Nat) (rc : Option String) (l : Limits) (h : fromEnv e p rc = .ok l) :
    l.cache = CacheMark.record (cacheOf rc) := by
  unfold fromEnv at h
  cases hc : Policy.windowChoice (windowEnv e) p with
  | none => simp [hc] at h
  | some wf => simp [hc] at h; subst h; rfl

/-- **Off, the limits record no marker**: a run with no route cache writes `cache: null`, and the request carries no index. -/
theorem fromEnv_cache_off (e : Env) (p : Option Nat) (rc : Option String) (l : Limits)
    (hl : fromEnv e p rc = .ok l) (h : cacheOf rc = none) : l.cache = none := by
  rw [fromEnv_cache e p rc l hl, h]
  rfl

/-- **The cost weights are the run's settings**: the environment's per mille, or the default that reproduces the weights that were there. -/
theorem fromEnv_costWeights (e : Env) (p : Option Nat) (l : Limits) (h : fromEnv e p = .ok l) :
    l.cachedPerMille = (e.nat "LUNG_COST_CACHED_PERMILLE").getD Policy.cachedPerMilleDefault ∧
    l.outputPerMille = (e.nat "LUNG_COST_OUTPUT_PERMILLE").getD Policy.outputPerMilleDefault := by
  unfold fromEnv at h
  cases hc : Policy.windowChoice (windowEnv e) p with
  | none => simp [hc] at h
  | some wf => simp [hc] at h; subst h; exact ⟨rfl, rfl⟩

/-- With nothing set, `fromEnv` refuses with `windowRefusal`. -/
theorem fromEnv_nil : fromEnv [] none = .error windowRefusal := rfl

/-! ### What the provider says -/

/-- The models of a provider's answer: its `data` list; none when the text is not JSON. -/
def models (body : String) : Option (Array Json) :=
  (Json.parse body).toOption.map fun j => ((j.getObjVal? "data").toOption.bind (·.getArr?.toOption)).getD #[]

def idIs (model : String) (m : Json) : Bool := ((m.getObjVal? "id").toOption.bind (·.getStr?.toOption)) == some model

def natAt (j : Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

/-- A plain provider: the first model that names the model and says its `context_length`. -/
def plainWindow (model : String) (data : Array Json) : Option Nat :=
  data.findSome? fun m => if idIs model m then natAt m "context_length" else none

/-- What a prompt may hold can be smaller than the context window (the window also holds the output): the smaller of the two the provider gives. -/
def promptWindow : Option Nat → Option Nat → Option Nat
  | some c, some p => some (min c p)
  | some c, none => some c
  | none, some p => some p
  | none, none => none

theorem promptWindow_le_ctx (c p : Nat) : ∀ w, promptWindow (some c) (some p) = some w → w ≤ c := by
  intro w h; simp [promptWindow] at h; omega

theorem promptWindow_le_prompt (c p : Nat) : ∀ w, promptWindow (some c) (some p) = some w → w ≤ p := by
  intro w h; simp [promptWindow] at h; omega

theorem promptWindow_ctx (c : Nat) : promptWindow (some c) none = some c := rfl

theorem promptWindow_prompt (p : Nat) : promptWindow none (some p) = some p := rfl

/-- The limits a Copilot model lists, as `capabilities.limits`. -/
def copilotLimits (m : Json) : Option Json := (m.getObjVal? "capabilities").toOption.bind (·.getObjVal? "limits" |>.toOption)

/-- What the handler learns of a provider: the window, and the line the debug switch prints. -/
structure Found where
  window : Option Nat := none
  debug  : Option String := none

/-- A Copilot provider: the first model that names the model, its window the smaller of the context window and the prompt cap it gives. -/
def copilotFound (model : String) (data : Array Json) : Found :=
  match data.find? (idIs model) with
  | none => {}
  | some m =>
    let lim := copilotLimits m
    { window := promptWindow (lim.bind (natAt · "max_context_window_tokens")) (lim.bind (natAt · "max_prompt_tokens")),
      debug := some s!"[limits] {model}: {(lim.map (·.compress)).getD "no limits"}" }

/-- What a provider's model list says of `model`, for a Copilot profile or a plain provider. -/
def discover (copilot : Bool) (model body : String) : Found :=
  match models body with
  | none => {}
  | some data => if copilot then copilotFound model data else { window := plainWindow model data }

theorem discover_unparsed (copilot : Bool) (model body : String) (h : models body = none) : discover copilot model body = {} := by
  simp [discover, h]

theorem discover_plain (model body : String) (data : Array Json) (h : models body = some data) :
    (discover false model body).window = plainWindow model data ∧ (discover false model body).debug = none := by
  simp [discover, h]

theorem discover_copilot (model body : String) (data : Array Json) (h : models body = some data) :
    discover true model body = copilotFound model data := by
  simp [discover, h]

/-- A plain window is a model's own: the entry that says it names the model. -/
theorem plainWindow_mem (model : String) (data : Array Json) (n : Nat) (h : plainWindow model data = some n) :
    ∃ m ∈ data, idIs model m = true ∧ natAt m "context_length" = some n := by
  unfold plainWindow at h
  rw [Array.findSome?_eq_some_iff] at h
  obtain ⟨_, m, _, hm, hn, _⟩ := h
  refine ⟨m, ?_, ?_⟩
  · have : m ∈ data := by rw [hm]; simp
    exact this
  · by_cases hi : idIs model m = true <;> simp_all

/-! ### Describing a run's limits and refusing unreadable money settings -/

/-- **The money settings' line**: off, what the run's limit is (the cost units, unchanged), or — on — the dollar allowance,
the fuse and the route's prices, as decimals (`LungSpec.Money.toDecimal`: exact, no float), with the harm each prevents.
Decision 0032: the allowance is what a task is expected to need (a checkpoint, not a kill), the fuse is the ceiling nothing
extends, and with them on the cost units are not enforced. A price is held per token and printed per MILLION tokens, which
is the unit `LUNG_PRICE_*` is given in. -/
def Limits.describeMoney (l : Limits) : String :=
  match l.spend with
  | none => "off (no LUNG_ALLOWANCE_USD / LUNG_FUSE_USD / LUNG_PRICE_* supplied: the cost units above are the limit)"
  | some s =>
    -- a price is held in picodollars PER TOKEN (a price in micro-dollars per million tokens is numerically one in
    -- picodollars per token); the line prints the dollars per MILLION tokens, which is what the setting is given in
    let perMillion (p : Nat) : String := LungSpec.Money.toDecimal (p * 1000000)
    let prices := match s.prices with
      | none => "none given (a provider that reports no cost stops the run: unpriced)"
      | some p => s!"LUNG_PRICE_IN {perMillion p.inP}, LUNG_PRICE_CACHED {perMillion p.cachedP}, LUNG_PRICE_OUT {perMillion p.outP} per million tokens"
    s!"ON: allowance {LungSpec.Money.toDecimal s.allowance} USD (a checkpoint asks the decision model; a confident low answer stops the run), fuse {LungSpec.Money.toDecimal s.fuse} USD (nothing extends it; a call may overshoot by at most its own cost), prices {prices}; the cost units are not enforced"

/-- **When money accounting is off, `describeMoney` says so.** -/
theorem Limits.describeMoney_off (l : Limits) (h : l.spend = none) :
    l.describeMoney = "off (no LUNG_ALLOWANCE_USD / LUNG_FUSE_USD / LUNG_PRICE_* supplied: the cost units above are the limit)" := by
  simp [Limits.describeMoney, h]

/-- **When money accounting is on, `describeMoney` includes the allowance and fuse.** -/
theorem Limits.describeMoney_on (l : Limits) (s : SpendRun.Settings) (h : l.spend = some s) :
    l.describeMoney =
      let perMillion (p : Nat) : String := LungSpec.Money.toDecimal (p * 1000000)
      let prices := match s.prices with
        | none => "none given (a provider that reports no cost stops the run: unpriced)"
        | some p => s!"LUNG_PRICE_IN {perMillion p.inP}, LUNG_PRICE_CACHED {perMillion p.cachedP}, LUNG_PRICE_OUT {perMillion p.outP} per million tokens"
      s!"ON: allowance {LungSpec.Money.toDecimal s.allowance} USD (a checkpoint asks the decision model; a confident low answer stops the run), fuse {LungSpec.Money.toDecimal s.fuse} USD (nothing extends it; a call may overshoot by at most its own cost), prices {prices}; the cost units are not enforced" := by
  simp [Limits.describeMoney, h]

/-- **When money accounting is on with no prices, `describeMoney` notes unpriced runs.** -/
theorem Limits.describeMoney_on_unpriced (l : Limits) (s : SpendRun.Settings) (h : l.spend = some s) (hp : s.prices = none) :
    l.describeMoney =
      let prices := "none given (a provider that reports no cost stops the run: unpriced)"
      s!"ON: allowance {LungSpec.Money.toDecimal s.allowance} USD (a checkpoint asks the decision model; a confident low answer stops the run), fuse {LungSpec.Money.toDecimal s.fuse} USD (nothing extends it; a call may overshoot by at most its own cost), prices {prices}; the cost units are not enforced" := by
  simp [Limits.describeMoney, h, hp]

/-- **The 13 lines of a run's limits summary** (`lung-agent limits`). -/
def Limits.describeLines (l : Limits) : List String :=
  let mt := match l.maxTokens with | some n => s!"{n} (LUNG_MAX_TOKENS)" | none => "none sent: the model decides"
  let rs := match l.reasoning with | some s => s!"{s} (LUNG_REASONING)" | none => "none sent: the model's own default"
  let cache := match l.cache with
    | some w => s!"{w} (route data: the last markable message of each request's history carries the marker)"
    | none => "off (route cache unset: no request carries a cache marker)"
  [ s!"max output tokens : {mt}"
  , s!"reasoning effort  : {rs}"
  , s!"cache marker      : {cache}"
  , s!"context window    : {l.window} tokens ({l.windowFrom}); only a ceiling: nothing below is derived from it"
  , s!"working context   : {l.ctxBudget} tokens (LUNG_CTX_BUDGET: past it old blocks are elided to store handles; the prompt limit is {l.ctxLimit}, compaction past three quarters of it)"
  , s!"admission cap     : {l.admitCap} tokens per input (a quarter of the prompt limit; a tool result is excerpted to the fixed size below long before, the whole is kept)"
  , s!"excerpt size      : {l.excerptBytes} bytes of head and tail per tool output (LUNG_EXCERPT_BYTES, fixed; the whole is stored and read back with recall)"
  , s!"budget            : {l.budget} cost units, reserve {l.reserve} for the final call"
  , s!"money             : {l.describeMoney}"
  , s!"http deadline     : {l.httpMs / 1000} s per model call"
  , s!"python strike     : {l.pyMs / 1000} s"
  , s!"model calls/hour  : {l.callsPerHour} on this machine (the breaker)"
  , s!"follow-up queue   : {l.followCap} at once, a fixed ring (a full queue refuses with queueFull, journaled; steers have their own bound; at most {l.followCap * l.admitCap} tokens held)" ]

/-- **Human-readable summary of a run's limits** (`lung-agent limits`). -/
def Limits.describe (l : Limits) : String :=
  "\n".intercalate l.describeLines

theorem Limits.describeLines_length (l : Limits) : l.describeLines.length = 13 := rfl

theorem Limits.describeLines_head_none (l : Limits) (h : l.maxTokens = none) :
    l.describeLines.head? = some "max output tokens : none sent: the model decides" := by
  simp [Limits.describeLines, h]; rfl

theorem Limits.describe_eq_intercalate (l : Limits) :
    l.describe = "\n".intercalate l.describeLines := rfl

/-- **A money setting that cannot be read, as the refusal it is**: the usage error's one line (`LungSpec.SpendRun.refusal`),
or `none` when the settings read (or none are supplied). Pure over the captured environment pairs. -/
def moneyRefusalOfEnv (env : Env) : Option String :=
  match spendOfEnv env with
  | .error e => some e
  | .ok _ => none

/-- **No money variables set means no refusal.** -/
theorem moneyRefusalOfEnv_nil : moneyRefusalOfEnv [] = none := rfl

/-- **An unreadable money variable produces its exact refusal.** -/
theorem moneyRefusalOfEnv_eq_some_iff (env : Env) (e : String) :
    moneyRefusalOfEnv env = some e ↔ spendOfEnv env = .error e := by
  unfold moneyRefusalOfEnv
  cases spendOfEnv env <;> simp

/-! ### Monadic orchestration over pure effect ports -/

/-- Pure effect hooks for resolving run limits and discovering a provider's context window
without assembling `try ... catch` / adapter lambdas in `impl/Lung/Limits.lean`. -/
structure LimitsHooks (m : Type → Type) where
  tryOpt         : {α : Type} → m α → m (Option α)
  copilotBearer  : String → m (String × String)
  copilotHeaders : String
  httpGet        : String → String → String → UInt32 → m String

/-- Assemble `LimitsHooks` from `MonadExcept` (`try ... catch _ => pure none`), a Copilot bearer
resolver `bearer profile force mint`, a mint callback `mint`, Copilot headers, and a general HTTP
request primitive `httpRequest method url bearer headers ctype body timeoutMs cancel`. -/
def mkLimitsHooks {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (bearer : String → Bool → (String → m (String × Nat)) → m (String × String))
    (mint : String → m (String × Nat))
    (copilotHeaders : String)
    (httpRequest : String → String → String → String → String → String → UInt32 → m String) :
    LimitsHooks m where
  tryOpt         := fun act => try pure (some (← act)) catch _ => pure none
  copilotBearer  := fun prof => bearer prof false mint
  copilotHeaders := copilotHeaders
  httpGet        := fun url tok hdrs ms => httpRequest "GET" url tok hdrs "" "" ms

/-- Capture a list of environment variables as `(name, value)` pairs via `get`. -/
def captureEnvM {m : Type → Type} [Monad m] (get : String → m (Option String)) (ks : List String) : m Env :=
  ks.mapM fun k => do pure (k, ← get k)

/-- Resolve the `(bearer, base, extraHeaders)` triple for a `/models` window-discovery request,
or delegate to `copilotBearer` when a Copilot profile is supplied. -/
def windowAuthM {m : Type → Type} [Monad m]
    (copilotBearer : String → m (String × String))
    (copilotHeaders : String)
    (base key : String) : Option String → m (String × String × String)
  | none => pure (key, base, "")
  | some prof => do
    let (t, b) ← copilotBearer prof
    pure (t, b, copilotHeaders)

/-- Query a provider's `/models` endpoint over pure effect ports and extract the model's context window.
Any error caught by `tryOpt` yields `none`, never a guessed default. -/
def discoverWindowM {m : Type → Type} [Monad m]
    (tryOpt : {α : Type} → m α → m (Option α))
    (copilotBearer : String → m (String × String))
    (copilotHeaders : String)
    (httpGet : String → String → String → UInt32 → m String)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) : m (Option Nat) := do
  let res ← tryOpt do
    let (tok, b, hdrs) ← windowAuthM copilotBearer copilotHeaders base key copilot
    let body ← httpGet (b ++ ask.path) tok hdrs ask.timeoutMs.toUInt32
    pure (discover copilot.isSome model body).window
  pure (res.bind id)

/-- Check `LungSpec.SpendRun.vars` via `get` and return the usage-error refusal line if any money setting cannot be read. -/
def moneyRefusalM {m : Type → Type} [Monad m] (get : String → m (Option String)) : m (Option String) := do
  let env ← captureEnvM get SpendRun.vars
  pure (moneyRefusalOfEnv env)

/-- Resolve a run's `Limits` over pure effect ports: capture `vars`, query the provider iff `askProvider env = some ask`,
and run `fromEnv`. -/
def resolveLimitsM {m : Type → Type} [Monad m]
    (tryOpt : {α : Type} → m α → m (Option α))
    (copilotBearer : String → m (String × String))
    (copilotHeaders : String)
    (httpGet : String → String → String → UInt32 → m String)
    (get : String → m (Option String))
    (base key model : String) (copilot : Option String) (cache : Option String := none) :
    m (Except String Limits) := do
  let env ← captureEnvM get vars
  let provider ← match askProvider env with
    | some ask => discoverWindowM tryOpt copilotBearer copilotHeaders httpGet ask base key model copilot
    | none => pure none
  pure (fromEnv env provider cache)

/-- Hook-bundled `discoverWindowM`. -/
def discoverWindowH {m : Type → Type} [Monad m] (h : LimitsHooks m)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) : m (Option Nat) :=
  discoverWindowM h.tryOpt h.copilotBearer h.copilotHeaders h.httpGet ask base key model copilot

/-- Hook-bundled `resolveLimitsM`. -/
def resolveLimitsH {m : Type → Type} [Monad m] (h : LimitsHooks m)
    (get : String → m (Option String))
    (base key model : String) (copilot : Option String) (cache : Option String := none) :
    m (Except String Limits) :=
  resolveLimitsM h.tryOpt h.copilotBearer h.copilotHeaders h.httpGet get base key model copilot cache

/-- Plain `windowAuthM` uses `key`, `base`, and empty headers without calling `copilotBearer`. -/
theorem windowAuthM_none {m : Type → Type} [Monad m]
    (copilotBearer : String → m (String × String)) (copilotHeaders base key : String) :
    windowAuthM copilotBearer copilotHeaders base key none = pure (key, base, "") := rfl

/-- Copilot `windowAuthM` exchanges via `copilotBearer` and attaches `copilotHeaders`. -/
theorem windowAuthM_some {m : Type → Type} [Monad m]
    (copilotBearer : String → m (String × String)) (copilotHeaders base key prof : String) :
    windowAuthM copilotBearer copilotHeaders base key (some prof) =
      (do let (t, b) ← copilotBearer prof; pure (t, b, copilotHeaders)) := rfl

/-- When `tryOpt` returns `none` (transport/auth failure), `discoverWindowM` returns `none`. -/
theorem discoverWindowM_fail {m : Type → Type} [Monad m] [LawfulMonad m]
    (copilotBearer : String → m (String × String)) (copilotHeaders : String)
    (httpGet : String → String → String → UInt32 → m String)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) :
    discoverWindowM (m := m) (fun _ => pure none) copilotBearer copilotHeaders httpGet ask base key model copilot =
      pure none := by
  simp [discoverWindowM]

/-- When `tryOpt` succeeds, `discoverWindowM` returns `(discover copilot.isSome model body).window`. -/
theorem discoverWindowM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (copilotBearer : String → m (String × String)) (copilotHeaders : String)
    (body : String) (ask : WindowAsk) (base key model : String) :
    discoverWindowM (m := m) (fun act => some <$> act) copilotBearer copilotHeaders
      (fun _ _ _ _ => pure body) ask base key model none =
      pure (discover false model body).window := by
  simp [discoverWindowM, windowAuthM]

/-- With no money variables set, `moneyRefusalM` returns `none`. -/
theorem moneyRefusalM_none {m : Type → Type} [Monad m] [LawfulMonad m] :
    moneyRefusalM (m := m) (fun _ => pure none) = pure none := by
  have hcap : captureEnvM (m := m) (fun _ => pure none) SpendRun.vars =
      pure (SpendRun.vars.map fun k => (k, none)) := by
    simp [captureEnvM, List.mapM_pure]
  have href : moneyRefusalOfEnv (SpendRun.vars.map fun k => (k, none)) = none := by decide +kernel
  simp [moneyRefusalM, hcap, href]

/-- When the environment already sets a valid window, `resolveLimitsM` does not query the provider. -/
theorem resolveLimitsM_env_window {m : Type → Type} [Monad m] [LawfulMonad m]
    (tryOpt : {α : Type} → m α → m (Option α))
    (copilotBearer : String → m (String × String)) (copilotHeaders : String)
    (httpGet : String → String → String → UInt32 → m String)
    (env : Env) (get : String → m (Option String))
    (hcap : captureEnvM get vars = pure env)
    (w : Nat) (hw : windowEnv env = some w)
    (base key model : String) (copilot : Option String) (cache : Option String) :
    resolveLimitsM (m := m) tryOpt copilotBearer copilotHeaders httpGet get base key model copilot cache =
      pure (fromEnv env none cache) := by
  have hask : askProvider env = none := by
    unfold askProvider; rw [hw]
  simp [resolveLimitsM, hcap, hask]

/-- When neither the environment nor the provider gives a window, `resolveLimitsM` returns `.error windowRefusal`. -/
theorem resolveLimitsM_unknown {m : Type → Type} [Monad m] [LawfulMonad m]
    (copilotBearer : String → m (String × String)) (copilotHeaders : String)
    (httpGet : String → String → String → UInt32 → m String)
    (env : Env) (get : String → m (Option String))
    (hcap : captureEnvM get vars = pure env)
    (hw : windowEnv env = none)
    (base key model : String) (copilot : Option String) (cache : Option String) :
    resolveLimitsM (m := m) (fun _ => pure none) copilotBearer copilotHeaders httpGet get base key model copilot cache =
      pure (.error windowRefusal) := by
  have hask : askProvider env = some {} := by
    unfold askProvider; rw [hw]
  have hdisc : discoverWindowM (m := m) (fun _ => pure none) copilotBearer copilotHeaders httpGet {} base key model copilot =
      pure none := discoverWindowM_fail _ _ _ _ _ _ _ _
  have herr : fromEnv env none cache = .error windowRefusal := by
    simp [fromEnv, hw, Policy.windowChoice]
  simp [resolveLimitsM, hcap, hask, hdisc, herr]

/-! ### Non-vacuity witnesses for monadic orchestration -/

example : Id.run (windowAuthM (m := Id) (fun _ => pure ("ctok", "https://c")) "H" "https://b" "k" none) =
    ("k", "https://b", "") := rfl

example : Id.run (discoverWindowM (m := Id) (fun _ => none) (fun _ => pure ("", "")) ""
    (fun _ _ _ _ => "") {} "b" "k" "m" none) = none := rfl

example : Id.run (discoverWindowM (m := Id) (fun x => some x) (fun _ => pure ("", "")) ""
    (fun _ _ _ _ => "{\"data\":[{\"id\":\"m\",\"context_length\":128000}]}") {} "b" "k" "m" none) =
    (discover false "m" "{\"data\":[{\"id\":\"m\",\"context_length\":128000}]}").window := rfl

example : Id.run (moneyRefusalM (m := Id) (fun _ => none)) = none := by decide +kernel

example : Id.run (resolveLimitsM (m := Id) (fun x => some x) (fun _ => pure ("", "")) ""
    (fun _ _ _ _ => "{\"data\":[{\"id\":\"m\",\"context_length\":32000}]}")
    (fun _ => none) "b" "k" "m" none) =
    fromEnv (vars.map fun k => (k, none))
      (discover false "m" "{\"data\":[{\"id\":\"m\",\"context_length\":32000}]}").window none := rfl

example : Id.run (resolveLimitsM (m := Id) (fun _ => none) (fun _ => pure ("", "")) ""
    (fun _ _ _ _ => "") (fun _ => none) "b" "k" "m" none) =
    .error windowRefusal := rfl

/-! ### Hook-bundle theorems and non-vacuity witnesses (`LimitsHooks`) -/

/-- `mkLimitsHooks` forwards `copilotBearer prof = bearer prof false mint`, `copilotHeaders`,
`httpGet`, and `tryOpt` (`try pure (some (← act)) catch _ => pure none`). -/
theorem mkLimitsHooks_fields {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (bearer : String → Bool → (String → m (String × Nat)) → m (String × String))
    (mint : String → m (String × Nat)) (copilotHeaders : String)
    (httpRequest : String → String → String → String → String → String → UInt32 → m String)
    (prof url tok hdrs : String) (ms : UInt32) :
    let h := mkLimitsHooks (m := m) (ε := ε) bearer mint copilotHeaders httpRequest
    h.copilotBearer prof = bearer prof false mint ∧
    h.copilotHeaders = copilotHeaders ∧
    h.httpGet url tok hdrs ms = httpRequest "GET" url tok hdrs "" "" ms :=
  ⟨rfl, rfl, rfl⟩

/-- When `act` throws `e`, `(mkLimitsHooks ...).tryOpt act` catches it and returns `pure none`. -/
theorem mkLimitsHooks_tryOpt_err {ε α : Type}
    (bearer : String → Bool → (String → Except ε (String × Nat)) → Except ε (String × String))
    (mint : String → Except ε (String × Nat)) (copilotHeaders : String)
    (httpRequest : String → String → String → String → String → String → UInt32 → Except ε String)
    (e : ε) :
    (mkLimitsHooks (m := Except ε) bearer mint copilotHeaders httpRequest).tryOpt (α := α) (throw e) =
      pure none := rfl

/-- When `act` succeeds with `a` in `Except ε`, `(mkLimitsHooks ...).tryOpt act` returns `pure (some a)`. -/
theorem mkLimitsHooks_tryOpt_ok {ε α : Type}
    (bearer : String → Bool → (String → Except ε (String × Nat)) → Except ε (String × String))
    (mint : String → Except ε (String × Nat)) (copilotHeaders : String)
    (httpRequest : String → String → String → String → String → String → UInt32 → Except ε String)
    (a : α) :
    (mkLimitsHooks (m := Except ε) bearer mint copilotHeaders httpRequest).tryOpt (pure a) =
      pure (some a) := rfl

/-- `discoverWindowH` equals `discoverWindowM` applied to `h`'s fields. -/
theorem discoverWindowH_eq {m : Type → Type} [Monad m] (h : LimitsHooks m)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) :
    discoverWindowH h ask base key model copilot =
      discoverWindowM (fun {α} => h.tryOpt (α := α)) h.copilotBearer h.copilotHeaders h.httpGet ask base key model copilot := rfl

/-- `resolveLimitsH` equals `resolveLimitsM` applied to `h`'s fields. -/
theorem resolveLimitsH_eq {m : Type → Type} [Monad m] (h : LimitsHooks m)
    (get : String → m (Option String))
    (base key model : String) (copilot : Option String) (cache : Option String) :
    resolveLimitsH h get base key model copilot cache =
      resolveLimitsM (fun {α} => h.tryOpt (α := α)) h.copilotBearer h.copilotHeaders h.httpGet get base key model copilot cache := rfl

/-- When `h.tryOpt` returns `none`, `discoverWindowH` returns `none`. -/
theorem discoverWindowH_fail {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : LimitsHooks m) (htry : ∀ {α : Type} (act : m α), h.tryOpt act = pure none)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) :
    discoverWindowH h ask base key model copilot = pure none := by
  have hfn : (fun {α : Type} (act : m α) => h.tryOpt act) = (fun {α : Type} (_ : m α) => pure none) := by
    funext α act; exact htry act
  unfold discoverWindowH
  rw [hfn]
  exact discoverWindowM_fail h.copilotBearer h.copilotHeaders h.httpGet ask base key model copilot

/-- When the environment already sets a valid window, `resolveLimitsH` does not query the provider. -/
theorem resolveLimitsH_env_window {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : LimitsHooks m) (env : Env) (get : String → m (Option String))
    (hcap : captureEnvM get vars = pure env)
    (w : Nat) (hw : windowEnv env = some w)
    (base key model : String) (copilot : Option String) (cache : Option String) :
    resolveLimitsH h get base key model copilot cache = pure (fromEnv env none cache) :=
  resolveLimitsM_env_window (fun {α} => h.tryOpt (α := α)) h.copilotBearer h.copilotHeaders h.httpGet env get hcap w hw base key model copilot cache

/-- When `h.tryOpt` returns `none` and the environment names no window, `resolveLimitsH` returns `.error windowRefusal`. -/
theorem resolveLimitsH_unknown {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : LimitsHooks m) (htry : ∀ {α : Type} (act : m α), h.tryOpt act = pure none)
    (env : Env) (get : String → m (Option String))
    (hcap : captureEnvM get vars = pure env)
    (hw : windowEnv env = none)
    (base key model : String) (copilot : Option String) (cache : Option String) :
    resolveLimitsH h get base key model copilot cache = pure (.error windowRefusal) := by
  have hfn : (fun {α : Type} (act : m α) => h.tryOpt act) = (fun {α : Type} (_ : m α) => pure none) := by
    funext α act; exact htry act
  unfold resolveLimitsH
  rw [hfn]
  exact resolveLimitsM_unknown h.copilotBearer h.copilotHeaders h.httpGet env get hcap hw base key model copilot cache

private def sampleLimitsHooks (body : Except String String) : LimitsHooks (Except String) :=
  mkLimitsHooks (m := Except String)
    (fun _ _ _ => pure ("ctok", "https://c"))
    (fun _ => pure ("mtok", 0))
    "H"
    (fun _ _ _ _ _ _ _ => body)

example : discoverWindowH (sampleLimitsHooks (throw "boom")) {} "b" "k" "m" none = .ok none := rfl

example : discoverWindowH (sampleLimitsHooks (pure "{\"data\":[{\"id\":\"m\",\"context_length\":64000}]}"))
    {} "b" "k" "m" none =
    .ok (discover false "m" "{\"data\":[{\"id\":\"m\",\"context_length\":64000}]}").window := rfl

example : resolveLimitsH (sampleLimitsHooks (throw "boom")) (fun _ => pure none) "b" "k" "m" none =
    .ok (.error windowRefusal) := rfl

example : resolveLimitsH (sampleLimitsHooks (pure "{\"data\":[{\"id\":\"m\",\"context_length\":64000}]}"))
    (fun _ => pure none) "b" "k" "m" none =
    .ok (fromEnv (vars.map fun k => (k, none))
      (discover false "m" "{\"data\":[{\"id\":\"m\",\"context_length\":64000}]}").window none) := rfl

/-! ### `IO` wrappers and default env reader -/

/-- Default `IO` environment reader (`IO.getEnv k`), lifted to `IO` in `LungSpec` so `impl/Lung/Limits.lean`
never constructs the default-argument lambda inline. -/
def ioGetEnv (k : String) : IO (Option String) :=
  IO.getEnv k

/-- Assemble `LimitsHooks IO` in `LungSpec` from `bearer`, `mint`, `copilotHeaders`, and a `httpRequest`
taking `(method, url, bearer, headers, ctype, body, timeoutMs, cancel)` with `cancel` defaulting to `0xFFFFFFFF`. -/
def ioLimitsHooks
    (bearer : String → Bool → (String → IO (String × Nat)) → IO (String × String))
    (mint : String → IO (String × Nat))
    (copilotHeaders : String)
    (httpRequest : String → String → String → String → String → String → UInt32 → UInt32 → IO String) :
    LimitsHooks IO :=
  mkLimitsHooks bearer mint copilotHeaders (fun m u t h c b ms => httpRequest m u t h c b ms 0xFFFFFFFF)

/-- `IO` wrapper for `discoverWindowH`. -/
def ioDiscoverWindow (h : LimitsHooks IO)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) : IO (Option Nat) :=
  discoverWindowH h ask base key model copilot

/-- `IO` wrapper for `moneyRefusalM`. -/
def ioMoneyRefusal (get : String → IO (Option String)) : IO (Option String) :=
  moneyRefusalM get

/-- `IO` wrapper for `resolveLimitsH` using `ioGetEnv` as the default environment reader. -/
def ioResolveLimits (h : LimitsHooks IO)
    (base key model : String) (copilot : Option String)
    (get : String → IO (Option String) := ioGetEnv)
    (cache : Option String := none) : IO (Except String Limits) :=
  resolveLimitsH h get base key model copilot cache

/-- `ioLimitsHooks` builds `mkLimitsHooks` passing `0xFFFFFFFF` as the cancel fd to `httpRequest`. -/
theorem ioLimitsHooks_fields
    (bearer : String → Bool → (String → IO (String × Nat)) → IO (String × String))
    (mint : String → IO (String × Nat))
    (copilotHeaders : String)
    (httpRequest : String → String → String → String → String → String → UInt32 → UInt32 → IO String)
    (prof url tok hdrs : String) (ms : UInt32) :
    let h := ioLimitsHooks bearer mint copilotHeaders httpRequest
    h.copilotBearer prof = bearer prof false mint ∧
    h.copilotHeaders = copilotHeaders ∧
    h.httpGet url tok hdrs ms = httpRequest "GET" url tok hdrs "" "" ms 0xFFFFFFFF :=
  ⟨rfl, rfl, rfl⟩

/-- `ioDiscoverWindow` equals `discoverWindowH`. -/
theorem ioDiscoverWindow_eq (h : LimitsHooks IO)
    (ask : WindowAsk) (base key model : String) (copilot : Option String) :
    ioDiscoverWindow h ask base key model copilot = discoverWindowH h ask base key model copilot := rfl

/-- `ioMoneyRefusal` equals `moneyRefusalM`. -/
theorem ioMoneyRefusal_eq (get : String → IO (Option String)) :
    ioMoneyRefusal get = moneyRefusalM get := rfl

/-- `ioResolveLimits` equals `resolveLimitsH` with `get` defaulting to `ioGetEnv`. -/
theorem ioResolveLimits_eq (h : LimitsHooks IO)
    (base key model : String) (copilot : Option String)
    (get : String → IO (Option String)) (cache : Option String) :
    ioResolveLimits h base key model copilot get cache =
      resolveLimitsH h get base key model copilot cache := rfl

/-- `ioResolveLimits` with omitted `get` and `cache` uses `ioGetEnv` and `none`. -/
theorem ioResolveLimits_default (h : LimitsHooks IO) (base key model : String) (copilot : Option String) :
    ioResolveLimits h base key model copilot =
      resolveLimitsH h ioGetEnv base key model copilot none := rfl

/-- Non-vacuity witness for `ioLimitsHooks_fields`, `ioDiscoverWindow_eq`, `ioMoneyRefusal_eq`, and `ioResolveLimits_default`. -/
example (h : LimitsHooks IO) :
    (ioLimitsHooks (fun _ _ _ => pure ("", "")) (fun _ => pure ("", 0)) "H"
      (fun _ _ _ _ _ _ _ _ => pure "")).copilotHeaders = "H" ∧
    ioDiscoverWindow h {} "b" "k" "m" none = discoverWindowH h {} "b" "k" "m" none ∧
    ioMoneyRefusal ioGetEnv = moneyRefusalM ioGetEnv ∧
    ioResolveLimits h "b" "k" "m" none = resolveLimitsH h ioGetEnv "b" "k" "m" none none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Shell command timeout clamp against remaining round budget -/

/-- Clamp a shell command's requested timeout (`cmdTimeout`) to at most `remainingRoundBudget`,
preventing a single `sh()` call from outliving the remaining round budget. When `cmdTimeout` is
`none`, the remaining round budget itself is the effective timeout. -/
def clampCmdTimeout (cmdTimeout : Option Nat) (remainingRoundBudget : Nat) : Nat :=
  match cmdTimeout with
  | none => remainingRoundBudget
  | some t => min t remainingRoundBudget

/-- Optional-budget form of `clampCmdTimeout`: when a round budget `some b` is active, clamps
`cmdTimeout` to at most `b` via `clampCmdTimeout`; when no round budget is configured (`none`),
leaves `cmdTimeout` unchanged. -/
def clampCmdTimeoutOpt (cmdTimeout remainingRoundBudget : Option Nat) : Option Nat :=
  match cmdTimeout, remainingRoundBudget with
  | _, some b => some (clampCmdTimeout cmdTimeout b)
  | t, none => t

/-- **The effective timeout never exceeds the remaining round budget.** -/
theorem clampCmdTimeout_le_budget (cmdTimeout : Option Nat) (b : Nat) :
    clampCmdTimeout cmdTimeout b ≤ b := by
  cases cmdTimeout with
  | none => exact Nat.le_refl b
  | some t => exact Nat.min_le_right t b

/-- **An explicit command timeout is never extended beyond what the caller asked for.** -/
theorem clampCmdTimeout_le_cmd (t b : Nat) :
    clampCmdTimeout (some t) b ≤ t :=
  Nat.min_le_left t b

/-- **When no command timeout is specified, the remaining round budget is used.** -/
theorem clampCmdTimeout_none (b : Nat) :
    clampCmdTimeout none b = b := rfl

/-- **A command timeout within the remaining round budget is preserved.** -/
theorem clampCmdTimeout_some_le {t b : Nat} (h : t ≤ b) :
    clampCmdTimeout (some t) b = t :=
  Nat.min_eq_left h

/-- **A command timeout above the remaining round budget is clamped to the budget.** -/
theorem clampCmdTimeout_some_gt {t b : Nat} (h : b ≤ t) :
    clampCmdTimeout (some t) b = b :=
  Nat.min_eq_right h

/-- **An exhausted round budget (`0`) clamps any command timeout to `0`.** -/
theorem clampCmdTimeout_zero (cmdTimeout : Option Nat) :
    clampCmdTimeout cmdTimeout 0 = 0 := by
  cases cmdTimeout <;> simp [clampCmdTimeout]

/-- **When a round budget `some b` is active, `clampCmdTimeoutOpt` returns `some (clampCmdTimeout cmdTimeout b)`.** -/
theorem clampCmdTimeoutOpt_some (cmdTimeout : Option Nat) (b : Nat) :
    clampCmdTimeoutOpt cmdTimeout (some b) = some (clampCmdTimeout cmdTimeout b) := by
  cases cmdTimeout <;> rfl

/-- **When no round budget is configured (`none`), `clampCmdTimeoutOpt` leaves `cmdTimeout` unchanged.** -/
theorem clampCmdTimeoutOpt_none (cmdTimeout : Option Nat) :
    clampCmdTimeoutOpt cmdTimeout none = cmdTimeout := by
  cases cmdTimeout <;> rfl

/-- **Any effective timeout produced under an active round budget `some b` is at most `b`.** -/
theorem clampCmdTimeoutOpt_le_budget {cmdTimeout : Option Nat} {b eff : Nat}
    (h : clampCmdTimeoutOpt cmdTimeout (some b) = some eff) : eff ≤ b := by
  rw [clampCmdTimeoutOpt_some] at h
  cases h
  exact clampCmdTimeout_le_budget cmdTimeout b

/-- **Any effective timeout produced for an explicit request `some t` is at most `t`.** -/
theorem clampCmdTimeoutOpt_le_cmd {t : Nat} {rb : Option Nat} {eff : Nat}
    (h : clampCmdTimeoutOpt (some t) rb = some eff) : eff ≤ t := by
  cases rb with
  | none =>
    rw [clampCmdTimeoutOpt_none] at h
    cases h
    exact Nat.le_refl t
  | some b =>
    rw [clampCmdTimeoutOpt_some] at h
    cases h
    exact clampCmdTimeout_le_cmd t b

/-! ### Non-vacuity witnesses for command timeout clamping -/

example : clampCmdTimeout (some 120) 30 = 30 := rfl
example : clampCmdTimeout (some 10) 30 = 10 := rfl
example : clampCmdTimeout none 30 = 30 := rfl
example : clampCmdTimeout (some 10) 0 = 0 := rfl

example : clampCmdTimeoutOpt (some 120) (some 30) = some 30 := rfl
example : clampCmdTimeoutOpt (some 120) none = some 120 := rfl
example : clampCmdTimeoutOpt none none = none := rfl

-- Non-vacuity witnesses for conditional theorems
example : 10 ≤ 30 ∧ clampCmdTimeout (some 10) 30 = 10 := ⟨by decide, rfl⟩
example : 30 ≤ 120 ∧ clampCmdTimeout (some 120) 30 = 30 := ⟨by decide, rfl⟩
example : clampCmdTimeoutOpt (some 120) (some 30) = some 30 ∧ 30 ≤ 30 := ⟨rfl, by decide⟩
example : clampCmdTimeoutOpt (some 10) none = some 10 ∧ 10 ≤ 10 := ⟨rfl, by decide⟩

end LungSpec.RunLimits
