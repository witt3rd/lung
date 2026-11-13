import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import LungSpec.JsonRead
import LungSpec.Codec
import LungSpec.WireReply
/-! # The per-call numbers: what each model call took and what the harness spent around it (the instrument of the efficiency work)

STATUS: the record and its codec (part 1; the rows, the fold and the table are `LungSpec.CallTotals`); the handler that writes it and `lung-agent usage` that reads it come after.

Today the journal keeps `u`, the weighted cost units of a call, and nothing else: the prompt/cached split lived on stderr, the reasoning and the clocks nowhere.
Without them nobody can say how much of a run's wall time was the model thinking and how much was the harness. Two kinds of journal record
(`Entry.record`, an agent's own record: queue readers pick their own kinds, so these are invisible to them and to `rebuild`) carry the numbers, about 150 bytes a call, kept with the chain:

* **`usage`** (`Call`), **one per model call** (one journal append a call: each is fsynced and signed), written when the reply is complete. It is one **step** of the run, the interval between
  the previous response and this one: the **tools** that ran in it (`Tools`: wall ms, per tool wall ms, whether they ran concurrently; today the interpreter runs a batch one after another, `conc = false`),
  the **harness time** (wall ms that were neither tools, gates nor a retry wait: building the prompt, journal, parse), the retry **wait**, and the **model latency** (wall ms from request sent to response
  complete); with the prompt, cached, completion and reasoning tokens (reasoning only where the provider reports it), the cost units, the number of tool calls in the reply, **the clocks at the response** (the wall clock, the only date in a journal, and the monotonic one) and **the route**: the backend that served the call, where the provider names it (OpenRouter does, in every chunk). A call that failed is a record too
  (`ok = false`, no tokens): its latency is real time.
* **`gatetime`**: wall ms of one verifier run (the finish gate runs the repository's checks in the jail: minutes, not milliseconds); it belongs to the call that finished.

All times are whole ms from the harness's monotonic clock; a `Call` carries no wall clock. A comparator (pi, codex, opencode, through its own log or a thin wrapper) can fill: the four token counts, `modelMs`,
`waitMs`, `calls`, and per-tool `wallMs` (`conc` where it knows). `units` is ours (the budget's weighing); `harnessMs` needs the harness's own clocks.

What is proved: **the codec round trips** (`call_roundtrip`, `tools_roundtrip`, `rec_roundtrip`; through the text, given the toolchain's parse of what it wrote: `ofEntry_toEntry`); an unknown record kind
is not a number (`ofEntry_other`); and **the numbers weigh to the units the machine charged** (`ofReply_weighs`: when the provider reported both counts,
`units = weightedCost` of them under the run's weights).

What is **not** proved: that the clocks are right (a boundary: the handler's monotonic reads), that the provider's counts are what it consumed, or that `Json.compress` and `Json.parse` are inverse (the toolchain). -/
open Lean LungSpec.Records

namespace LungSpec.CallNumbers

/-- The tools that ran between the previous response and a call: the wall of the batch, each tool's wall ms. -/
structure Tools where
  conc : Bool                      -- did they run concurrently
  wallMs : Nat
  per : List (String × Nat)        -- tool, wall ms
  deriving DecidableEq

def Tools.none : Tools := ⟨false, 0, []⟩

/-- Two batches between the same two responses are one: walls add, the tools follow each other. -/
def Tools.merge (a b : Tools) : Tools := ⟨a.conc || b.conc, a.wallMs + b.wallMs, a.per ++ b.per⟩

/-- The numbers of one model call (one step of the run: what ran since the previous response, then this call). -/
structure Call where
  ok : Bool                 -- a reply arrived (false: a failed call; the tokens are 0)
  prompt : Nat
  cached : Nat
  completion : Nat
  reasoning : Option Nat    -- a part of `completion`, where the provider reports it
  units : Nat               -- the weighted cost units the machine charged
  modelMs : Nat
  harnessMs : Nat
  waitMs : Nat
  calls : Nat               -- tool calls in the reply
  tools : Tools             -- the tools that ran before this call, since the previous response
  wall : Nat                -- wall clock at the response, ms since the Unix epoch (the journal's only date)
  mono : Nat                -- the monotonic clock at the response, ms (differences are exact; the origin is the machine's boot)
  provider : Option String  -- the backend that served the call, where the provider names it
  pico : Option Nat         -- what the call cost in picodollars (`SpendRun.callCost`: the provider's own number, else the route's prices); none where it could not be known (unpriced) or the run has no money settings
  deriving DecidableEq

/-- A record of the numbers. -/
inductive Rec where
  | call (c : Call)
  | gate (ms : Nat)
  deriving DecidableEq

/-! ## The codec -/

def optJson : Option Nat → Json
  | some n => (n : Json)
  | none => Json.null

def Per.toJson (p : String × Nat) : Json := Json.mkObj [("t", Json.str p.1), ("ms", (p.2 : Json))]

def Per.ofJson (j : Json) : Option (String × Nat) := do
  pure (← (← (j.getObjVal? "t").toOption).getStr?.toOption, jnat j "ms")

def Tools.fields (t : Tools) : List (String × Json) :=
  [("conc", Json.bool t.conc), ("ms", (t.wallMs : Json)), ("per", Json.arr (t.per.toArray.map Per.toJson))]

def Tools.toJson (t : Tools) : Json := Json.mkObj t.fields

def Tools.ofJson (j : Json) : Option Tools :=
  let per := ((j.getObjVal? "per").toOption.bind (·.getArr?.toOption)).getD #[]
  some ⟨jbool j "conc", jnat j "ms", per.toList.filterMap Per.ofJson⟩

def optStr : Option String → Json
  | some t => Json.str t
  | none => Json.null

/-- An optional text field: absent, `null` or mistyped reads as none. -/
def jstrOpt (j : Json) (k : String) : Option String := (j.getObjVal? k).toOption.bind (·.getStr?.toOption)

def Call.fields (c : Call) : List (String × Json) :=
  [("ok", Json.bool c.ok), ("p", (c.prompt : Json)), ("c", (c.cached : Json)), ("o", (c.completion : Json)), ("r", optJson c.reasoning),
   ("u", (c.units : Json)), ("m", (c.modelMs : Json)), ("h", (c.harnessMs : Json)), ("w", (c.waitMs : Json)), ("n", (c.calls : Json)), ("t", c.tools.toJson), ("at", (c.wall : Json)), ("mo", (c.mono : Json)), ("pc", optJson c.pico), ("pv", optStr c.provider)]

def Call.toJson (c : Call) : Json := Json.mkObj c.fields

def Call.ofJson (j : Json) : Option Call := do
  pure ⟨jbool j "ok", jnat j "p", jnat j "c", jnat j "o", jreq j "r", jnat j "u", jnat j "m", jnat j "h", jnat j "w", jnat j "n",
    ((j.getObjVal? "t").toOption.bind Tools.ofJson).getD Tools.none, jnat j "at", jnat j "mo",
    jstrOpt j "pv", jreq j "pc"⟩

/-- The journal kinds. -/
def usageKind : String := "usage"
def gateKind : String := "gatetime"

/-- The entry a number is written as: an agent's own record, the body the compact JSON. -/
def Rec.toEntry : Rec → Entry
  | .call c => .record usageKind c.toJson.compress
  | .gate ms => .record gateKind (Json.mkObj [("ms", (ms : Json))]).compress

/-- A journal entry as a number; any other entry, or a body that does not read, is none. -/
def Rec.ofEntry : Entry → Option Rec
  | .record k j =>
    match Json.parse j with
    | .error _ => none
    | .ok v =>
      if k == usageKind then Call.ofJson v |>.map .call
      else if k == gateKind then some (.gate (jnat v "ms"))
      else none
  | _ => none

/-! ## Round trips (at the level of JSON values, as `Records`) -/

theorem Call.get {c : Call} {k : String} {v : Json} (hm : (k, v) ∈ c.fields) : c.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get c.fields ["ok", "p", "c", "o", "r", "u", "m", "h", "w", "n", "t", "at", "mo", "pc", "pv"] rfl (by decide) hm

theorem Tools.get {t : Tools} {k : String} {v : Json} (hm : (k, v) ∈ t.fields) : t.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get t.fields ["conc", "ms", "per"] rfl (by decide) hm

theorem jreq_opt {j : Json} {k : String} {o : Option Nat} (h : j.getObjVal? k = .ok (optJson o)) : jreq j k = o := by
  cases o with
  | none => simp only [optJson] at h; simp only [jreq, h]; rfl
  | some n => simpa [optJson] using jreq_of h

theorem per_roundtrip (p : String × Nat) : Per.ofJson (Per.toJson p) = some p := by
  obtain ⟨t, ms⟩ := p
  have e1 : (Per.toJson (t, ms)).getObjVal? "t" = .ok (Json.str t) := Records.mkObj_get _ ["t", "ms"] rfl (by decide) (by simp)
  have e2 : (Per.toJson (t, ms)).getObjVal? "ms" = .ok (ms : Json) := Records.mkObj_get _ ["t", "ms"] rfl (by decide) (by simp)
  simp [Per.ofJson, e1, jnat_of e2, Json.getStr?, Except.toOption, bind, pure, Except.pure]

theorem tools_roundtrip (t : Tools) : Tools.ofJson t.toJson = some t := by
  obtain ⟨c, ms, per⟩ := t
  have e0 : (Tools.toJson ⟨c, ms, per⟩).getObjVal? "conc" = .ok (Json.bool c) := Tools.get (by simp [Tools.fields])
  have e1 : (Tools.toJson ⟨c, ms, per⟩).getObjVal? "ms" = .ok (ms : Json) := Tools.get (by simp [Tools.fields])
  have e2 : (Tools.toJson ⟨c, ms, per⟩).getObjVal? "per" = .ok (Json.arr (per.toArray.map Per.toJson)) := Tools.get (by simp [Tools.fields])
  have key : (per.toArray.map Per.toJson).toList.filterMap Per.ofJson = per := by
    rw [Array.toList_map, List.toList_toArray, List.filterMap_map]
    have : (Per.ofJson ∘ Per.toJson) = some := funext per_roundtrip
    rw [this]; exact List.filterMap_some
  simp only [Tools.ofJson, jbool_of e0, jnat_of e1, e2, Except.toOption, Option.bind, Json.getArr?, Option.getD, pure, Except.pure]
  simp only [key]

theorem jstr_opt {j : Json} {k : String} {o : Option String} (h : j.getObjVal? k = .ok (optStr o)) : jstrOpt j k = o := by
  unfold jstrOpt; rw [h]; cases o <;> rfl

theorem call_roundtrip (c : Call) : Call.ofJson c.toJson = some c := by
  obtain ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩ := c
  have e0 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "ok" = .ok (Json.bool ok) := Call.get (by simp [Call.fields])
  have e1 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "p" = .ok (p : Json) := Call.get (by simp [Call.fields])
  have e2 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "c" = .ok (ca : Json) := Call.get (by simp [Call.fields])
  have e3 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "o" = .ok (o : Json) := Call.get (by simp [Call.fields])
  have e4 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "r" = .ok (optJson r) := Call.get (by simp [Call.fields])
  have e5 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "u" = .ok (u : Json) := Call.get (by simp [Call.fields])
  have e6 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "m" = .ok (m : Json) := Call.get (by simp [Call.fields])
  have e7 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "h" = .ok (h : Json) := Call.get (by simp [Call.fields])
  have e8 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "w" = .ok (w : Json) := Call.get (by simp [Call.fields])
  have e9 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "n" = .ok (n : Json) := Call.get (by simp [Call.fields])
  have e10 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "t" = .ok t.toJson := Call.get (by simp [Call.fields])
  have e11 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "at" = .ok (wl : Json) := Call.get (by simp [Call.fields])
  have e12 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "mo" = .ok (mo : Json) := Call.get (by simp [Call.fields])
  have e13 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "pv" = .ok (optStr pv) := Call.get (by simp [Call.fields])
  have e14 : (Call.toJson ⟨ok, p, ca, o, r, u, m, h, w, n, t, wl, mo, pv, pc⟩).getObjVal? "pc" = .ok (optJson pc) := Call.get (by simp [Call.fields])
  simp only [Call.ofJson, e10, jnat_of e11, jnat_of e12, jstr_opt e13, jreq_opt e14, tools_roundtrip, Except.toOption, Option.bind, Option.getD, jbool_of e0, jnat_of e1, jnat_of e2, jnat_of e3, jreq_opt e4, jnat_of e5, jnat_of e6, jnat_of e7, jnat_of e8, jnat_of e9]
  rfl

theorem gate_get (ms : Nat) : (Json.mkObj [("ms", (ms : Json))]).getObjVal? "ms" = .ok (ms : Json) :=
  Records.mkObj_get _ ["ms"] rfl (by decide) (by simp)

/-- **What is written for a number reads back as that number** (as a JSON value). -/
theorem rec_roundtrip (r : Rec) : (match r with
    | .call c => Call.ofJson c.toJson |>.map Rec.call
    | .gate ms => some (Rec.gate (jnat (Json.mkObj [("ms", (ms : Json))]) "ms"))) = some r := by
  cases r with
  | call c => simp [call_roundtrip]
  | gate ms => simp [jnat_of (gate_get ms)]

/-- Through the text, given the toolchain's fact that what `compress` wrote parses back to the value. -/
theorem ofEntry_toEntry (r : Rec)
    (hp : Json.parse (match r with
      | .call c => c.toJson.compress | .gate ms => (Json.mkObj [("ms", (ms : Json))]).compress) =
      .ok (match r with | .call c => c.toJson | .gate ms => Json.mkObj [("ms", (ms : Json))])) :
    Rec.ofEntry r.toEntry = some r := by
  cases r with
  | call c =>
    simp only [Rec.toEntry, Rec.ofEntry] at hp ⊢
    rw [hp]; simp [usageKind, call_roundtrip]
  | gate ms =>
    simp only [Rec.toEntry, Rec.ofEntry] at hp ⊢
    rw [hp]; simp [usageKind, gateKind, jnat_of (gate_get ms)]

/-- Any other kind of entry is not a number. -/
theorem ofEntry_other (k j : String) (h1 : k ≠ usageKind) (h3 : k ≠ gateKind) : Rec.ofEntry (.record k j) = none := by
  unfold Rec.ofEntry
  cases hj : Json.parse j with
  | error _ => simp [hj]
  | ok v =>
    have a1 : (k == usageKind) = false := by simpa using h1
    have a3 : (k == gateKind) = false := by simpa using h3
    simp [hj, a1, a3]

/-! ## A call from what the provider reported -/

/-- The numbers of a call that got a reply: the counts the provider reported (an unreported one is 0, reasoning stays unreported), the units the machine charged under the run's weights
(`RunLimits.limitsCost` of `units`). -/
def Call.ofReply (units : Option VbmLlm.OpenAI.Usage → Nat) (u : Option VbmLlm.OpenAI.Usage) (modelMs harnessMs waitMs calls : Nat) (tools : Tools) (wall mono : Nat)
    (provider : Option String) (pico : Option Nat) : Call :=
  ⟨true, (u.bind (·.promptTokens)).getD 0, (u.bind (·.cachedTokens)).getD 0, (u.bind (·.completionTokens)).getD 0, u.bind (·.reasoningTokens),
   units u, modelMs, harnessMs, waitMs, calls, tools, wall, mono, provider, pico⟩

/-- A call that failed: its time is real, it has no tokens. -/
def Call.failed (modelMs harnessMs waitMs : Nat) (tools : Tools) (wall mono : Nat) (provider : Option String) : Call :=
  ⟨false, 0, 0, 0, none, 0, modelMs, harnessMs, waitMs, 0, tools, wall, mono, provider, none⟩

/-- The units of a record, weighed again from its three counts at `w` and `o` (the run's weights, `LungSpec.RunLimits.limitsCost`). -/
def Call.ofWeights (w o : Nat) (c : Call) : Nat := LungSpec.Policy.weightedCost w o c.prompt c.cached c.completion

/-- **The numbers weigh to the units charged**: when the provider reported the prompt and the completion, the call's units are that weight of what the record shows. -/
theorem ofReply_weighs (w o : Nat) (x : VbmLlm.OpenAI.Usage) (p c : Nat) (hp : x.promptTokens = some p) (hc : x.completionTokens = some c)
    (units : Option VbmLlm.OpenAI.Usage → Nat) (hu : units (some x) = LungSpec.Policy.weightedCost w o p (x.cachedTokens.getD 0) c)
    (a b d e : Nat) (t : Tools) (wl mo : Nat) (pv : Option String) (pc : Option Nat) :
    (Call.ofReply units (some x) a b d e t wl mo pv pc).units = LungSpec.Policy.weightedCost w o p (x.cachedTokens.getD 0) c := by
  simp [Call.ofReply, hp, hc, hu]

/-! ## What the handler is told to write: the clocks' arithmetic and the record, as functions -/

/-- Whole ms between two monotonic readings in ns (a clock that went back reads 0). -/
def ms (t0 t1 : Nat) : Nat := (t1 - t0) / 1000000

theorem ms_self (t : Nat) : ms t t = 0 := by simp [ms]

/-- A batch of tool calls run one after another: its wall and each tool's wall ms. -/
def Tools.batch (wall : Nat) (per : List (String × Nat)) : Tools := ⟨false, wall, per⟩

/-- The harness time of a call: the gap since the previous response (read at `lastEnd`; 0 means there was none) less the tools, gates and retry wait that ran in it. -/
def harnessOf (lastEnd tSend waitMs gateMs : Nat) (tools : Tools) : Nat :=
  if lastEnd = 0 then 0 else ms lastEnd tSend - tools.wallMs - gateMs - waitMs

theorem harnessOf_first (tSend waitMs gateMs : Nat) (tools : Tools) : harnessOf 0 tSend waitMs gateMs tools = 0 := rfl

/-- **The harness is never more than the gap**: what is left of the interval after what ran in it can only be smaller. -/
theorem harnessOf_le (lastEnd tSend waitMs gateMs : Nat) (tools : Tools) : harnessOf lastEnd tSend waitMs gateMs tools ≤ ms lastEnd tSend := by
  unfold harnessOf; split <;> omega

/-- What a reply weighs for the record: the units `Call.ofReply` writes for it, whatever it reported — a report of no tokens weighs 0, and the charge (`acceptedWeight`) is the one unit a
reply is charged at least (`Agent.charge`). -/
def WeighReply (units : Option VbmLlm.OpenAI.Usage → Nat) : Option VbmLlm.OpenAI.Usage → Nat := fun u => (Call.ofReply units u 0 0 0 0 (.batch 0 []) 0 0 none none).units

/-- What a reply the machine took is charged, in cost units of the run's weights: what it weighs for the record (`WeighReply`) when it got a reply — its tool calls are not counted, and a
report of no tokens is charged the one unit `Agent.charge` charges at least — else the same one unit, so a call that got no reply still costs something and the budget falls
(`Agent.charge_spent_lt`). The per-call record (`callRec`) and the agent's charge (`finish`, `LungSpec.Reply`) take this one number: the reply has no cost of its own (`WireReply.Reply.cost`). -/
def acceptedWeight (units : Option VbmLlm.OpenAI.Usage → Nat) (reply : Option (Option VbmLlm.OpenAI.Usage × Nat)) : Nat :=
  match reply with
  | none => 1
  | some (u, _) => WeighReply units u

theorem acceptedWeight_reply (units : Option VbmLlm.OpenAI.Usage → Nat) (u : Option VbmLlm.OpenAI.Usage) (n : Nat) :
    acceptedWeight units (some (u, n)) = WeighReply units u := rfl

/-- A call that got no reply is charged the one unit: its record carries no units, and a reply may never be free of charge. -/
theorem acceptedWeight_none (units : Option VbmLlm.OpenAI.Usage → Nat) : acceptedWeight units none = 1 := rfl

/-- The record of a model call: `reply` is what the provider reported, the number of tool calls in it and the backend that served it (`none`: the call failed), weighed by `units` (the run's
`RunLimits.limitsCost`); the times are the readings of the monotonic clock in ns (request sent, response complete, the previous response), the wall clock in ms at the response, and what ran in
between. The route of a failed call is the one the failure named, if any. -/
def callRec (units : Option VbmLlm.OpenAI.Usage → Nat) (reply : Option (Option VbmLlm.OpenAI.Usage × Nat)) (route : Option String) (pico : Option Nat) (lastEnd tSend tEnd waitMs gateMs wall : Nat)
    (tools : Tools) : Rec :=
  let h := harnessOf lastEnd tSend waitMs gateMs tools
  match reply with
  | none => .call (.failed (ms tSend tEnd) h waitMs tools wall (tEnd / 1000000) route)
  | some (u, n) => .call (.ofReply units u (ms tSend tEnd) h waitMs n tools wall (tEnd / 1000000) route pico)

theorem callRec_failed (units : Option VbmLlm.OpenAI.Usage → Nat) (route : Option String) (pico : Option Nat) (lastEnd tSend tEnd waitMs gateMs wall : Nat) (tools : Tools) :
    callRec units none route pico lastEnd tSend tEnd waitMs gateMs wall tools =
      .call (.failed (ms tSend tEnd) (harnessOf lastEnd tSend waitMs gateMs tools) waitMs tools wall (tEnd / 1000000) route) := rfl

/-! ## What a run cost, read back from its records -/

/-- **What a run spent, in picodollars, and whether that is all of it**: the sum of the cost of every call record, and `true` only when every call that got a reply carries its cost. A call that got a reply and
has no cost (unpriced: the provider reported no cost and no token counts) makes the total a LOWER BOUND, never a guess; a call that failed has no reply and costs nothing. The machine that decides money reads this. -/
def spentOf : List Rec → Nat × Bool
  | [] => (0, true)
  | .call c :: rest => ((spentOf rest).1 + c.pico.getD 0, (spentOf rest).2 && (!c.ok || c.pico.isSome))
  | .gate _ :: rest => spentOf rest

theorem spentOf_nil : spentOf [] = (0, true) := rfl

/-- **A reply with no cost makes the total a lower bound**: not known, whatever follows. -/
theorem spentOf_unpriced (c : Call) (rest : List Rec) (hok : c.ok = true) (hn : c.pico = none) : (spentOf (.call c :: rest)).2 = false := by
  simp [spentOf, hok, hn]

/-- **A priced run reads exactly**: calls that all carry their cost sum to it, and the total is known. -/
theorem spentOf_priced (c : Call) (p : Nat) (hp : c.pico = some p) : spentOf [.call c] = (p, true) := by
  simp [spentOf, hp]

/-- Non-vacuity: a reply that cost 7 picodollars, then a call that failed, then a reply that cost 5. -/
example : spentOf [.call ⟨true, 1, 0, 1, none, 1, 0, 0, 0, 0, .none, 0, 0, none, some 7⟩, .call ⟨false, 0, 0, 0, none, 0, 0, 0, 0, 0, .none, 0, 0, none, none⟩, .call ⟨true, 1, 0, 1, none, 1, 0, 0, 0, 0, .none, 0, 0, none, some 5⟩] = (12, true) := by decide

/-- The record of a gate run. -/
def gateRec (wall : Nat) : Rec := .gate wall

end LungSpec.CallNumbers
