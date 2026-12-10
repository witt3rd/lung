
import LungSpec.RouteRun
import LeanJson.Compat
/-! # ClaimPlan: what `pool/claim` does after a claim when the host profile's `route` key is 1

`pool/claim` is a bash dispatcher. This module STATES the rules its routing step decides by — what the profile's `route` key
means, what the router's line gives the launch, and what the item's outcome event records — so that the rules are written
once, in typed data, instead of only in the shell. **The bash does not call it** (a shell cannot call a Lean module), so
`pool/claim` and its boundary check are deleted; what IS wired is the router itself
(`LungSpec.RouteRun`, `impl/Lung/Route.lean`, `lung-agent route`). Decisions 0030 section 4 (a model and a reasoning effort
are configuration, resolved by a registry that is DATA) and 0034's effort per task.

* **The switch is a host profile key, and off means off** (`RouteKey.on`, `on_iff`): absent, `0`, or any other text is
  OFF, and the claim runs exactly as it does today — the profile's single `model` and its `agent_env`.
* **With it on, the router's line decides** (`RouteOf.router`): the class, the level, the model, the provider's reasoning
  parameter and where each of the two fields came from, all of them the line's own (`Routed.ofVerdict`, carried through
  unchanged so an item's own `route_class` is reported with source `item`, and a failed judgement with source `default`).
* **A router that could not run is the host's CONFIGURED default** (`RouteOf.configured`): the profile's `model` (and the
  reasoning its `agent_env` names), tagged `default`, with no class and no level recorded — the router never guessed one,
  so the record says none (`RouteOf.json_configured`).
* **The event shows what the item was routed to** (`RouteOf.json`, `json_router`): typed members, never a sentence, so a
  later calibration reads the routing of every item from the records.

What is **not** proved here: that `pool/claim` runs the line and exports the members (bash; `scripts/test_route.sh` is the boundary check), that the agent honours `LUNG_REASONING`
(`LungSpec.RunLimits.fromEnv`), and that a provider accepts the parameter a host's registry spells for it (the provider's
contract, `docs/trust-boundary.md`). -/
namespace LungSpec
namespace ClaimPlan

/-! ## The switch: one host profile key -/

/-- **The host profile's `route` value**, as the profile spells it: the key's text, or `none` when it names it not at
all. -/
abbrev RouteKey := Option String

/-- **Does this profile ask for the router?** Exactly one value turns it on: the pool reads the key as `1`, and every
other value (and an absent one) as off. -/
def RouteKey.on (k : RouteKey) : Bool :=
  match k with
  | some "1" => true
  | _ => false

/-- **An absent key is OFF**: a host that never heard of the router claims and runs as it always has. -/
theorem on_of_absent : RouteKey.on none = false := rfl

/-- **`0` is OFF** (and so is every other text: `on_iff`, which states it for every value a profile can hold). -/
theorem on_of_zero : RouteKey.on (some "0") = false := rfl

/-- **`1` is ON**: the one value that routes. -/
theorem on_of_one : RouteKey.on (some "1") = true := rfl

/-- **Only `1` turns the router on**: for every value a profile can hold, `on` holds exactly when the value is `1`. -/
theorem on_iff (v : RouteKey) : RouteKey.on v = true ↔ v = some "1" := by
  cases v with
  | none => simp [RouteKey.on]
  | some s =>
    by_cases h : s = "1"
    · subst h; simp [RouteKey.on]
    · simp [RouteKey.on, h]

/-! ## What the router's line says, as typed data -/

/-- **The routing of one item**: the class the registry served, the level the decision names, the model id and the
provider's reasoning parameter the registry spells for that pair, and where each of the two fields came from
(`RouteRun.sourceName`: `item`, `router` or `default`). -/
structure Routed where
  /-- The model class the registry served. -/
  «class» : Route.Class
  /-- The reasoning level the decision names. -/
  level : Route.Level
  /-- The model id the host's registry spells for that pair. -/
  model : String
  /-- The provider's reasoning parameter, when the registry spells one. -/
  reasoning : Option String
  /-- Where the class came from. -/
  classSource : Route.Source
  /-- Where the level came from. -/
  levelSource : Route.Source
  deriving Repr, DecidableEq

/-- **A routing verdict as the claim's record would carry it**: the line's own values, and the host's two fallbacks when the
router refused (a refusal names no route, so there is no model of its own to run). -/
def Routed.ofVerdict (v : RouteRun.Verdict) (fallback : Route.Class × Route.Level) : Routed :=
  match v with
  | .routed _ d r => ⟨d.class, d.level, r.model, r.reasoning, d.classSource, d.levelSource⟩
  | .refused _ => ⟨fallback.1, fallback.2, "", none, .default, .default⟩

/-- **A refusal is the host's configured default, tagged `default`**, and carries no model of its own: the caller then
runs what the profile names (`RouteOf.configured`). -/
theorem ofVerdict_refused (why : String) (fallback : Route.Class × Route.Level) :
    Routed.ofVerdict (.refused why) fallback =
      ⟨fallback.1, fallback.2, "", none, .default, .default⟩ := rfl

/-- **A routing verdict is carried through unchanged**: what the line said is what the event records, so an item's own
`route_class` keeps source `item` and a failed judgement keeps source `default`. -/
theorem ofVerdict_routed (c : Route.Class) (d : Route.Decision) (r : Route.Route)
    (fallback : Route.Class × Route.Level) :
    Routed.ofVerdict (.routed c d r) fallback =
      ⟨d.class, d.level, r.model, r.reasoning, d.classSource, d.levelSource⟩ := rfl

/-! ## What the claim does: the router's route, or the host's own -/

/-- **What a claim launches**: the router's route (`router`), or the host's CONFIGURED route (`configured`: the profile's
`model` and the reasoning its `agent_env` names, which is what every item got before the router existed). -/
inductive RouteOf where
  /-- The router decided: the class, the level, the model and the parameter are the line's. -/
  | router (r : Routed)
  /-- The router could not run: the host's configured route, tagged `default`. -/
  | configured (model : String) (reasoning : Option String)
  deriving Repr, DecidableEq

/-- **The plan of a claim**: the router's line when there is one, the configured route when there is not. -/
def plan (configuredModel : String) (configuredReasoning : Option String) (line : Option Routed) : RouteOf :=
  match line with
  | some r => .router r
  | none => .configured configuredModel configuredReasoning

/-- **A claim the router routed is the routed plan**. -/
theorem plan_router (m : String) (v : Option String) (r : Routed) : plan m v (some r) = .router r := rfl

/-- **A claim whose router did not run is the host's configured route**, never a guess at a class or a level: the
item's event then says `default` and the agent runs what the profile names. -/
theorem plan_configured (m : String) (v : Option String) : plan m v none = .configured m v := rfl

/-- **The members a launch adds**: `LUNG_MODEL` and, when there is one, `LUNG_REASONING`. A route with no parameter gives
`LUNG_MODEL` alone, so nothing is invented to send and the model's own default stands (`LungSpec.RunLimits.fromEnv`). The
claim appends these AFTER the profile's own members, so the last assignment wins. -/
def envOf (model : String) (reasoning : Option String) : List (String × String) :=
  [("LUNG_MODEL", model)] ++ (reasoning.map fun v => [("LUNG_REASONING", v)]).getD []

/-- **The launch names the route's model under `LUNG_MODEL`**. -/
theorem envOf_model (m : String) (v : Option String) :
    (envOf m v).find? (fun p => p.1 == "LUNG_MODEL") = some ("LUNG_MODEL", m) := by
  unfold envOf
  cases v <;> rfl

/-- **No parameter, no member**: a route the registry spells no reasoning for launches the agent with `LUNG_MODEL`
alone. -/
theorem envOf_no_reasoning (m : String) : envOf m none = [("LUNG_MODEL", m)] := rfl

/-- **A parameter is the member's value, spelled as the registry spelled it** (the spec never reads it:
`LungSpec.Route.Route.reasoning` is an opaque string). -/
theorem envOf_reasoning (m v : String) : envOf m (some v) = [("LUNG_MODEL", m), ("LUNG_REASONING", v)] := rfl

/-- **The members of a plan**: the routed route's own, or the configured route's (the two are the same shape: a model and an
optional parameter). -/
def RouteOf.launch : RouteOf → List (String × String)
  | .router r => envOf r.model r.reasoning
  | .configured m v => envOf m v

/-- **A routed claim launches the registry's model, and the parameter it spells for it**. -/
theorem RouteOf.launch_router (r : Routed) : (RouteOf.router r).launch = envOf r.model r.reasoning := rfl

/-- **A configured claim launches the profile's own model and parameter**, the two members every item was launched with
before the router existed. -/
theorem RouteOf.launch_configured (m : String) (v : Option String) :
    (RouteOf.configured m v).launch = envOf m v := rfl

/-! ## The item's outcome event -/

/-- **The routing, as the item's outcome event spells it**: typed members — the class, the level, the model, the
parameter and the two sources — or, for the host's configured route, the model and the parameter with both sources
`default` and no class and no level (the router named none, so the record says none: a `null`, never a class read out of
the profile's shell env). `pool/claim` writes this object under the event's `route` member (`{"route": {…}}`, beside
`review`), and only when its `route` key is 1. -/
def RouteOf.json : RouteOf → LeanJson.Compat.Json
  | .router r =>
    LeanJson.Compat.Json.mkObj
      [ ("routeClass", LeanJson.Compat.Json.str (RouteRun.className r.class))
      , ("routeLevel", LeanJson.Compat.Json.str (RouteRun.levelName r.level))
      , ("routeModel", LeanJson.Compat.Json.str r.model)
      , ("routeReasoning", r.reasoning.map LeanJson.Compat.Json.str |>.getD LeanJson.Compat.Json.null)
      , ("routeClassSource", LeanJson.Compat.Json.str (RouteRun.sourceName r.classSource))
      , ("routeLevelSource", LeanJson.Compat.Json.str (RouteRun.sourceName r.levelSource)) ]
  | .configured m v =>
    LeanJson.Compat.Json.mkObj
      [ ("routeClass", LeanJson.Compat.Json.null)
      , ("routeLevel", LeanJson.Compat.Json.null)
      , ("routeModel", LeanJson.Compat.Json.str m)
      , ("routeReasoning", v.map LeanJson.Compat.Json.str |>.getD LeanJson.Compat.Json.null)
      , ("routeClassSource", LeanJson.Compat.Json.str "default")
      , ("routeLevelSource", LeanJson.Compat.Json.str "default") ]

/-- **The event shows the routing of a routed item**: its class, its level, its model, its parameter and each field's
source, all of them the line's. -/
theorem json_router (r : Routed) :
    (RouteOf.json (.router r)).getObjVal? "routeClass" = .ok (LeanJson.Compat.Json.str (RouteRun.className r.class)) ∧
      (RouteOf.json (.router r)).getObjVal? "routeLevel" = .ok (LeanJson.Compat.Json.str (RouteRun.levelName r.level)) ∧
      (RouteOf.json (.router r)).getObjVal? "routeModel" = .ok (LeanJson.Compat.Json.str r.model) ∧
      (RouteOf.json (.router r)).getObjVal? "routeReasoning"
        = .ok (r.reasoning.map LeanJson.Compat.Json.str |>.getD LeanJson.Compat.Json.null) ∧
      (RouteOf.json (.router r)).getObjVal? "routeClassSource"
        = .ok (LeanJson.Compat.Json.str (RouteRun.sourceName r.classSource)) ∧
      (RouteOf.json (.router r)).getObjVal? "routeLevelSource"
        = .ok (LeanJson.Compat.Json.str (RouteRun.sourceName r.levelSource)) :=
  by simp +decide [RouteOf.json, LeanJson.Compat.Json.mkObj, LeanJson.Compat.Json.getObjVal?,
    LeanJson.Compat.SMap.ofList, LeanJson.Compat.SMap.insert, LeanJson.Compat.SMap.get?,
    LeanJson.Compat.SMap.insertEntry, LeanJson.Compat.SMap.lookup, LeanJson.Compat.SMap.empty,
    pure, Except.pure]

/-- **An item the host's configured route ran says so**: both sources are `default`, the model is the profile's, and the
class and the level are `null` — the router decided nothing, so the record claims nothing. -/
theorem json_configured (m : String) (v : Option String) :
    (RouteOf.json (.configured m v)).getObjVal? "routeClass" = .ok LeanJson.Compat.Json.null ∧
      (RouteOf.json (.configured m v)).getObjVal? "routeLevel" = .ok LeanJson.Compat.Json.null ∧
      (RouteOf.json (.configured m v)).getObjVal? "routeModel" = .ok (LeanJson.Compat.Json.str m) ∧
      (RouteOf.json (.configured m v)).getObjVal? "routeClassSource" = .ok (LeanJson.Compat.Json.str "default") ∧
      (RouteOf.json (.configured m v)).getObjVal? "routeLevelSource" = .ok (LeanJson.Compat.Json.str "default") :=
  by simp +decide [RouteOf.json, LeanJson.Compat.Json.mkObj, LeanJson.Compat.Json.getObjVal?,
    LeanJson.Compat.SMap.ofList, LeanJson.Compat.SMap.insert, LeanJson.Compat.SMap.get?,
    LeanJson.Compat.SMap.insertEntry, LeanJson.Compat.SMap.lookup, LeanJson.Compat.SMap.empty,
    pure, Except.pure]

/-! ### Non-vacuity: the data a claim can hold

`on_iff` takes no hypothesis; the two `ofVerdict` theorems are `rfl` at every verdict. The record below is the concrete
shape a claim writes, so the event's members above are shown on a value a run can produce. -/

/-- **A run's event, shown on both shapes**: an item the router routed (its own class and level from the item, its model
from the host's registry) and an item the host's configured route ran (`default`/`default`, no class, no level). -/
theorem json_both_witness :
    RouteOf.json (.router ⟨.fast, .high, "m-everyday", some "high", .item, .router⟩) = LeanJson.Compat.Json.mkObj
        [ ("routeClass", LeanJson.Compat.Json.str "fast"), ("routeLevel", LeanJson.Compat.Json.str "high")
        , ("routeModel", LeanJson.Compat.Json.str "m-everyday"), ("routeReasoning", LeanJson.Compat.Json.str "high")
        , ("routeClassSource", LeanJson.Compat.Json.str "item"), ("routeLevelSource", LeanJson.Compat.Json.str "router") ] ∧
      RouteOf.json (.configured "m-configured" (some "low")) = LeanJson.Compat.Json.mkObj
        [ ("routeClass", LeanJson.Compat.Json.null), ("routeLevel", LeanJson.Compat.Json.null)
        , ("routeModel", LeanJson.Compat.Json.str "m-configured"), ("routeReasoning", LeanJson.Compat.Json.str "low")
        , ("routeClassSource", LeanJson.Compat.Json.str "default"), ("routeLevelSource", LeanJson.Compat.Json.str "default") ] :=
  ⟨rfl, rfl⟩

end ClaimPlan
end LungSpec
