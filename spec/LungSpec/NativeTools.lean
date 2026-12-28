import LeanJson.Compat
import VbmLlm.OpenAI.Response
import LungSpec.JsonRead
import LungSpec.RunLimits
import LungSpec.ToolPorts
/-! # LungSpec.NativeTools: native tool declaration and usage weighing (moved from `Lung.Native`)

`Lung.Native` binds the native tool calling codec and streaming reply decoder to `vbm-llm` and `vbm-json`.
The pure policy and declarations that lived there are here, as total functions with theorems:

* **`tools` (`pythonSchema`, `pythonFunction`)**: the provider function declaration for the `python` sandbox tool;
  its first declared entry has schema name `"python"` (`python_schema_name`, `tools_portNames`).
* **`refold`**: recovers missing completion token counts from `totalTokens - promptTokens` when `promptTokens` is
  present and `completionTokens` is absent, while always preserving an explicit `completionTokens` (`refold_explicit`,
  `refold_recovered`, `refold_no_prompt`).
* **`weigh`**: the cost of a call under a run's `RunLimits.Limits` weights using `refold` (`weigh_none`, `weigh_split`,
  `weigh_recovered`, `weigh_no_prompt_total`, `weigh_default_split`).

Not proved: that `Lung.Native.decodeReply` feeds `WireReply.read` the parse of the provider's bytes. -/
namespace LungSpec.NativeTools
open LeanJson.Compat LungSpec
open LungSpec.Records (mkObj_get)
open VbmLlm.OpenAI (Usage)

/-! ### The native `python` tool declaration -/

/-- The `function` object of the native `python` tool declaration. -/
def pythonFunction : Json := Json.mkObj [
  ("name", "python"),
  ("description", "Run Python in the sandbox. Stdout, the last expression and errors are returned. Variables persist: assign large results, then print relevant lines only. Helpers: rg(pattern, path='.', glob=None, ignore_case=False, literal=False, context=0) runs ripgrep; use literal=True for identifiers. grep is a compatibility helper. read(path, offset=1, limit=None) returns numbered lines (limit is a count); read_many(items) reads paths or inclusive (path, start, end) ranges in one call. par([('rg', symbol, path, {'literal': True}), ('read', path)]) runs independent reads concurrently; each result is a dict with keys 'ok', 'out', 'error'. recall(handle, offset=1, limit=None); write(path, content); edit(path, old, new, replace_all=False); find(glob, path='.'); ls(path='.'); sh(cmd, timeout=None)."),
  ("parameters", Json.mkObj [("type", "object"),
    ("properties", Json.mkObj [("code", Json.mkObj [("type", "string"), ("description", "The Python code to run")])]),
    ("required", Json.arr #["code"])])]

/-- The provider schema entry for the native `python` tool. -/
def pythonSchema : Json := Json.mkObj [("type", "function"), ("function", pythonFunction)]

/-- The one native tool: run Python in the jail. -/
def tools : Json := Json.arr #[pythonSchema]

/-- `tools` declares one entry. -/
theorem tools_size : (ToolPorts.declared tools).size = 1 := rfl

/-- The first declared entry of `tools` is `pythonSchema`. -/
theorem tools_first : ToolPorts.firstDeclared tools = pythonSchema := rfl

/-- The first declared entry of `tools` has schema name `"python"`. -/
theorem python_schema_name : ToolPorts.schemaName (ToolPorts.firstDeclared tools) = "python" := by
  have h1 : pythonSchema.getObjVal? "function" = .ok pythonFunction :=
    mkObj_get _ ["type", "function"] rfl (by decide) (by simp)
  have h2 : pythonFunction.getObjVal? "name" = .ok (Json.str "python") :=
    mkObj_get _ ["name", "description", "parameters"] rfl (by decide) (by simp)
  simp [tools_first, ToolPorts.schemaName, h1, h2, Json.getStr?, Except.toOption, pure, Except.pure]

/-- The declared port names of `tools` are `["python"]`. -/
theorem tools_portNames : ToolPorts.portNames tools = ["python"] := by
  have h : ToolPorts.schemaName pythonSchema = "python" := python_schema_name
  simp [ToolPorts.portNames, ToolPorts.declared_arr, tools, h]

/-- `pythonFunction` requires `"code"`. -/
theorem pythonFunction_required :
    (pythonFunction.getObjVal? "parameters").toOption.bind (fun p => (p.getObjVal? "required").toOption) = some (Json.arr #["code"]) := by
  have hp : pythonFunction.getObjVal? "parameters" =
      .ok (Json.mkObj [("type", "object"),
        ("properties", Json.mkObj [("code", Json.mkObj [("type", "string"), ("description", "The Python code to run")])]),
        ("required", Json.arr #["code"])]) :=
    mkObj_get _ ["name", "description", "parameters"] rfl (by decide) (by simp)
  have hr : (Json.mkObj [("type", "object"),
        ("properties", Json.mkObj [("code", Json.mkObj [("type", "string"), ("description", "The Python code to run")])]),
        ("required", Json.arr #["code"])]).getObjVal? "required" = .ok (Json.arr #["code"]) :=
    mkObj_get _ ["type", "properties", "required"] rfl (by decide) (by simp)
  simp [hp, hr, Except.toOption]

example : ToolPorts.portNames tools = ["python"] := tools_portNames

/-! ### Usage refolding and weighing -/

/-- What a usage report the library models left out, recovered from its total: the prompt count it reported,
its total less that for the completion count (the pair the reply already gives wins). -/
def refold (u : Option Usage) (c : Option Nat) : Option Nat × Option Nat :=
  match u with
  | none => (none, c)
  | some x => (x.promptTokens, match x.promptTokens, c with | some p, none => x.totalTokens.map (· - p) | _, c => c)

/-- With no usage report, `refold` leaves the prompt count absent and preserves `c`. -/
theorem refold_none (c : Option Nat) : refold none c = (none, c) := rfl

/-- The first component of `refold (some x) c` is always the reported `promptTokens`. -/
theorem refold_fst (x : Usage) (c : Option Nat) : (refold (some x) c).1 = x.promptTokens := rfl

/-- An explicit completion token count already given by the reply always wins. -/
theorem refold_explicit (x : Usage) (c : Nat) : refold (some x) (some c) = (x.promptTokens, some c) := by
  simp only [refold]
  cases x.promptTokens <;> rfl

/-- When `completionTokens` is absent and `promptTokens` is `some p`, `refold` recovers `totalTokens.map (· - p)`. -/
theorem refold_recovered (x : Usage) (p : Nat) (hp : x.promptTokens = some p) :
    refold (some x) none = (some p, x.totalTokens.map (· - p)) := by
  simp [refold, hp]

/-- Without `promptTokens`, `refold` cannot recover a missing `completionTokens`. -/
theorem refold_no_prompt (x : Usage) (hp : x.promptTokens = none) :
    refold (some x) none = (none, none) := by
  simp [refold, hp]

example : refold (some ⟨some 100, none, some 140, none, none, none⟩) none = (some 100, some 40) := by decide
example : refold (some ⟨some 100, some 25, some 140, none, none, none⟩) (some 25) = (some 100, some 25) := by decide

/-- The cost of a reply under the run's weights (`LungSpec.RunLimits.limitsCost`; `WireReply.cost_split`). -/
def weigh (l : RunLimits.Limits) (u : Option Usage) : Nat := RunLimits.limitsCost l refold u

/-- With no usage report, a call costs `0`. -/
theorem weigh_none (l : RunLimits.Limits) : weigh l none = 0 := rfl

/-- When both prompt and completion tokens are reported, `weigh` charges `Policy.weightedCost` under `l`'s weights. -/
theorem weigh_split (l : RunLimits.Limits) (u : Usage) (p c : Nat)
    (hp : u.promptTokens = some p) (hc : u.completionTokens = some c) :
    weigh l (some u) = Policy.weightedCost l.cachedPerMille l.outputPerMille p (u.cachedTokens.getD 0) c :=
  RunLimits.limitsCost_split l refold u p c hp hc

/-- When `completionTokens` is absent and `totalTokens` is given alongside `promptTokens = some p`,
`weigh` recovers `t - p` as the completion count and charges `Policy.weightedCost`. -/
theorem weigh_recovered (l : RunLimits.Limits) (u : Usage) (p t : Nat)
    (hp : u.promptTokens = some p) (hc : u.completionTokens = none) (ht : u.totalTokens = some t) :
    weigh l (some u) = Policy.weightedCost l.cachedPerMille l.outputPerMille p (u.cachedTokens.getD 0) (t - p) := by
  simp [weigh, RunLimits.limitsCost, WireReply.cost, hp, hc, refold, ht]

/-- When `promptTokens` is absent, `refold` cannot split the counts, so `weigh` falls back to `totalTokens.getD 0`. -/
theorem weigh_no_prompt_total (l : RunLimits.Limits) (u : Usage) (hp : u.promptTokens = none) :
    weigh l (some u) = u.totalTokens.getD 0 := by
  apply WireReply.cost_total refold l.cachedPerMille l.outputPerMille u (Or.inl hp)
  cases hc : u.completionTokens with
  | none => exact (refold_no_prompt u hp).trans (by simp [hp])
  | some c => exact refold_explicit u c |>.trans (by simp [hp])

/-- Under default limits, `weigh` with explicit counts matches `Policy.weightedCost` with default weights. -/
theorem weigh_default_split (u : Usage) (p c : Nat)
    (hp : u.promptTokens = some p) (hc : u.completionTokens = some c) :
    weigh {} (some u) = Policy.weightedCost Policy.cachedPerMilleDefault Policy.outputPerMilleDefault p (u.cachedTokens.getD 0) c :=
  RunLimits.limitsCost_default refold u p c hp hc

example : weigh {} (some ⟨some 100, none, some 140, some 0, none, none⟩) =
    Policy.weightedCost Policy.cachedPerMilleDefault Policy.outputPerMilleDefault 100 0 40 :=
  weigh_recovered {} ⟨some 100, none, some 140, some 0, none, none⟩ 100 140 rfl rfl rfl

end LungSpec.NativeTools
