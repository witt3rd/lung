import Lean.Data.Json
import LungSpec.JsonRead
/-! # ReportedUsage: the cost a provider reports for one call, typed, read fail-closed, and checked against its own parts

**Decision 0071** (the allowance abstraction: a cost function per model and allowance, whose source is either computed
from prices or REPORTED by the provider). This module is the REPORTED source for a provider that bills per token and
says, in every chat-completion response, what the call cost and at which rates.

**The finding** (measured 2026-11-21 against the live provider). Every response carries a top-level object
`copilot_usage` with the typed shape

    {"token_details":[{"batch_size":B,"cost_per_batch":N,"model":"M","token_count":K,"token_type":T}, ...],
     "total_nano_aiu":TOTAL}

with `T` one of `input`, `cache_read`, `cache_write`, `output` (reasoning tokens are billed as output). `cost_per_batch`
is the provider's price, in nano-AIU, of `batch_size` tokens. A model priced at 150 credits per million input tokens,
7.5 cached and 750 output has `cost_per_batch` 150000000000, 7500000000, 0, 750000000000 for `batch_size` 1000000; a
call of 35 input and 16 output tokens reported `total_nano_aiu` 17250000 = 35*150e9/1e6 + 16*750e9/1e6, exactly. So the
provider tells us each call's exact cost AND the rates it used: no price table of ours is needed for it, and our
per-token prices cannot drift from it.

**Whose names these are.** The field names above (`copilot_usage`, `token_details`, `total_nano_aiu`, `batch_size`,
`cost_per_batch`, `token_count`, `token_type`, `input`, `cache_read`, `cache_write`, `output`) are a provider's WIRE
FORMAT that we read, not ours. They live in this module and nowhere else in `spec/`: the harness never sees them. The
reader (`readResponse`) is an ADAPTER behind the usage port: what crosses the port is a `Reading` (an amount in
nano-AIU, or `unreported`), and nothing else names the provider. The enumeration of token types is a closed set of
wire tokens decoded against a grammar (a JSON string against four literals), not a reading of prose.

**What is decided, and how it fails.**

* **The decoder is fail-closed** (`decode`, `readResponse`): a field that is missing or of the wrong JSON type is a typed
  refusal that names its path (`DecodeError.missing`, `.wrongType`; for example `copilot_usage.token_details[2].token_count`);
  an UNKNOWN `token_type` is a refusal (`.unknownTokenType`), never skipped (a token class we do not know is money we
  cannot place); a `batch_size` of 0 is a refusal (`.zeroBatch`: a rate per zero tokens is no rate, and the recomputation
  would divide by it). **No field has a default, and none defaults to zero.**
* **A response with NO `copilot_usage` is NOT zero cost**: it is `Reading.unreported`, a constructor of its own.
  `copilot_usage` present but `null` or not an object is a refusal, not an absence.
* **An allowance whose cost function is `reported` refuses to account for an unreported call** (`costOfReading`,
  `unreported_refused`, `unreported_ne_ok`): it is the error `unreported`, which can never be an amount, `0` included. This
  is the rule `docs/limits.md` ("never zero and never a guess") and `Spend.callCost` (`unpriced`) already state, for the
  reported source. The cost-function variant `reported` of decision 0071 §2 is this function.
* **The provider's number is the cost** (`costNano` is `total_nano_aiu`, as the provider wrote it). The parts are a CHECK on
  it, never a replacement: `recomputedNano` is the sum over the details of `token_count * cost_per_batch / batch_size`.
  That division is **exact** exactly when `batch_size` divides `token_count * cost_per_batch` (`detailExact`,
  `detailNano_exact`). When it is not exact the recomputation is the floor of each term (a lower bound that loses less
  than one nano-AIU a term, `detailNano_lt`), and **nothing is rounded silently**: the verdict (`consistency`) is then
  `inexact`, which is never `agrees` (`consistency_agrees_iff`): we do not claim a match we did not compute.
* **The unit.** One AI credit is 0.01 USD and one AIU is one credit, so one nano-AIU (1e-9 credit) is 1e-11 USD, that is
  10 picodollars (`picoPerNano`, `toPico`; 1 USD = 10^12 `Spend.Pico`). The conversion is an exact multiplication in
  `Nat` (`toPico_exact`, additive and monotone); it is a unit of the provider's credit, not a price of a model.

**What is proved** (witnesses at the end of the file, `## Non-vacuity`): decoding what `toJson` wrote returns the value for
every well-formed one (`decode_toJson`, `readResponse_wrapped`); a response without the field is `unreported`
(`readResponse_absent`); `recomputedNano` is the sum of its parts (`recomputedNano_cons`, `_append`, `_eq_sum`);
`consistency = agrees` iff every term is exact and the two totals are equal (`consistency_agrees_iff`), and when every
term is exact iff the totals are equal (`consistency_agrees_exact`); `toPico` is exact, additive, monotone and injective.

**What is not proved**: that the provider's totals and rates are true (a boundary, `docs/trust-boundary.md`); that
`Json.parse` reads the wire as the grammar says (the toolchain). **Unwired**: no `impl/` module imports this file, and
nothing here performs I/O or names a model or a limit. -/
open Lean LungSpec.Records

namespace LungSpec.ReportedUsage

/-! ## The closed types -/

/-- The class of tokens a detail bills: the four the provider names. A closed set: any other wire token is refused. -/
inductive TokenType where
  | input
  | cacheRead
  | cacheWrite
  | output
  deriving DecidableEq, Repr

/-- The provider's wire token of a type. -/
def TokenType.wire : TokenType → String
  | .input => "input"
  | .cacheRead => "cache_read"
  | .cacheWrite => "cache_write"
  | .output => "output"

/-- A wire token as a type; any other text is `none` (the decoder refuses it). -/
def TokenType.ofWire : String → Option TokenType
  | "input" => some .input
  | "cache_read" => some .cacheRead
  | "cache_write" => some .cacheWrite
  | "output" => some .output
  | _ => none

theorem TokenType.ofWire_wire (t : TokenType) : TokenType.ofWire t.wire = some t := by cases t <;> rfl

/-- One line of the provider's bill: `tokenCount` tokens of one class, at `costPerBatch` nano-AIU per `batchSize`
tokens, for a model. -/
structure TokenDetail where
  batchSize : Nat
  costPerBatch : Nat
  model : String
  tokenCount : Nat
  tokenType : TokenType
  deriving DecidableEq, Repr

/-- What the provider reported for one call: its lines and the total it states, in nano-AIU. -/
structure ReportedUsage where
  details : List TokenDetail
  totalNano : Nat
  deriving DecidableEq, Repr

/-- What a response says about a call's cost. **`unreported` is its own constructor and is not a cost of zero.** -/
inductive Reading where
  | unreported
  | reported (u : ReportedUsage)
  deriving DecidableEq, Repr

/-- Why a response was refused, with the path of the field (`copilot_usage.token_details[2].token_count`). -/
inductive DecodeError where
  | missing (path : String)
  | wrongType (path : String)
  | unknownTokenType (path : String) (text : String)
  | zeroBatch (path : String)
  deriving DecidableEq, Repr

/-! ## The decoder (fail-closed) -/

/-- A JSON value is an object. -/
def isObject : Json → Bool
  | .obj _ => true
  | _ => false

/-- A field of an object: a value that is not an object is `wrongType` at its path, an absent key is `missing`. -/
def getField (j : Json) (path k : String) : Except DecodeError Json :=
  if isObject j then
    match j.getObjVal? k with
    | .ok v => .ok v
    | .error _ => .error (.missing s!"{path}.{k}")
  else .error (.wrongType path)

/-- A natural-number field (no default: a missing or mistyped one is a refusal). -/
def natField (j : Json) (path k : String) : Except DecodeError Nat := do
  let v ← getField j path k
  match v.getNat? with
  | .ok n => pure n
  | .error _ => throw (.wrongType s!"{path}.{k}")

/-- A text field. -/
def strField (j : Json) (path k : String) : Except DecodeError String := do
  let v ← getField j path k
  match v.getStr? with
  | .ok s => pure s
  | .error _ => throw (.wrongType s!"{path}.{k}")

/-- The path of the `i`-th line. -/
def idxPath (path : String) (i : Nat) : String := s!"{path}[{i}]"

/-- One line of the bill. -/
def TokenDetail.decode (path : String) (j : Json) : Except DecodeError TokenDetail := do
  let b ← natField j path "batch_size"
  let c ← natField j path "cost_per_batch"
  let m ← strField j path "model"
  let n ← natField j path "token_count"
  let t ← strField j path "token_type"
  match TokenType.ofWire t with
  | none => .error (.unknownTokenType s!"{path}.token_type" t)
  | some ty =>
    if b = 0 then .error (.zeroBatch s!"{path}.batch_size")
    else .ok ⟨b, c, m, n, ty⟩

/-- The lines, each at its index in the path. -/
def decodeDetails (path : String) : Nat → List Json → Except DecodeError (List TokenDetail)
  | _, [] => pure []
  | i, j :: js => do
    let d ← TokenDetail.decode (idxPath path i) j
    let ds ← decodeDetails path (i + 1) js
    pure (d :: ds)

/-- The path of the lines. -/
def detailsPath : String := "copilot_usage.token_details"

/-- The `copilot_usage` object itself. -/
def decode (j : Json) : Except DecodeError ReportedUsage := do
  let path := "copilot_usage"
  let arr ← getField j path "token_details"
  let items ← match arr.getArr? with
    | .ok a => pure a
    | .error _ => throw (.wrongType detailsPath)
  let ds ← decodeDetails detailsPath 0 items.toList
  let t ← natField j path "total_nano_aiu"
  pure ⟨ds, t⟩

/-- **A whole response**: an object without `copilot_usage` is `unreported`; with it, the decoded usage or a refusal;
a response that is not an object is a refusal. -/
def readResponse (resp : Json) : Except DecodeError Reading :=
  if isObject resp then
    match resp.getObjVal? "copilot_usage" with
    | .error _ => .ok .unreported
    | .ok v => (Reading.reported ·) <$> decode v
  else .error (.wrongType "$")

/-! ## The encoder (what a round trip is against) -/

def TokenDetail.toJson (d : TokenDetail) : Json :=
  Json.mkObj [("batch_size", (d.batchSize : Json)), ("cost_per_batch", (d.costPerBatch : Json)), ("model", Json.str d.model),
    ("token_count", (d.tokenCount : Json)), ("token_type", Json.str d.tokenType.wire)]

def ReportedUsage.toJson (u : ReportedUsage) : Json :=
  Json.mkObj [("token_details", Json.arr (u.details.map TokenDetail.toJson).toArray), ("total_nano_aiu", (u.totalNano : Json))]

/-- A line the decoder would accept: a rate per a positive batch. -/
def TokenDetail.WellFormed (d : TokenDetail) : Prop := 0 < d.batchSize

/-- A usage the decoder would accept: every line well formed. -/
def ReportedUsage.WellFormed (u : ReportedUsage) : Prop := ∀ d ∈ u.details, d.WellFormed

theorem isObject_mkObj (l : List (String × Json)) : isObject (Json.mkObj l) = true := by simp [Json.mkObj, isObject]

theorem getField_of {j : Json} {k : String} {v : Json} (path : String) (ho : isObject j = true)
    (h : j.getObjVal? k = .ok v) : getField j path k = .ok v := by
  simp [getField, ho, h]

theorem natField_of {j : Json} {k : String} {n : Nat} (path : String) (ho : isObject j = true)
    (h : j.getObjVal? k = .ok (n : Json)) : natField j path k = .ok n := by
  simp [natField, getField_of path ho h, getNat_coe, bind, Except.bind, pure, Except.pure]

theorem strField_of {j : Json} {k s : String} (path : String) (ho : isObject j = true)
    (h : j.getObjVal? k = .ok (Json.str s)) : strField j path k = .ok s := by
  simp [strField, getField_of path ho h, Json.getStr?, bind, Except.bind, pure, Except.pure]

theorem TokenDetail.get {d : TokenDetail} {k : String} {v : Json}
    (hm : (k, v) ∈ [("batch_size", (d.batchSize : Json)), ("cost_per_batch", (d.costPerBatch : Json)), ("model", Json.str d.model),
      ("token_count", (d.tokenCount : Json)), ("token_type", Json.str d.tokenType.wire)]) :
    d.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get _ ["batch_size", "cost_per_batch", "model", "token_count", "token_type"] rfl (by decide) hm

theorem ReportedUsage.get {u : ReportedUsage} {k : String} {v : Json}
    (hm : (k, v) ∈ [("token_details", Json.arr (u.details.map TokenDetail.toJson).toArray), ("total_nano_aiu", (u.totalNano : Json))]) :
    u.toJson.getObjVal? k = .ok v :=
  Records.mkObj_get _ ["token_details", "total_nano_aiu"] rfl (by decide) hm

/-- **A line the decoder accepts reads back as written**, at any path. -/
theorem TokenDetail.decode_toJson (path : String) (d : TokenDetail) (hw : d.WellFormed) :
    TokenDetail.decode path d.toJson = .ok d := by
  obtain ⟨b, c, m, n, t⟩ := d
  have ho : isObject (TokenDetail.toJson ⟨b, c, m, n, t⟩) = true := isObject_mkObj _
  have e1 := natField_of (n := b) path ho (TokenDetail.get (d := ⟨b, c, m, n, t⟩) (k := "batch_size") (by simp))
  have e2 := natField_of (n := c) path ho (TokenDetail.get (d := ⟨b, c, m, n, t⟩) (k := "cost_per_batch") (by simp))
  have e3 := strField_of (s := m) path ho (TokenDetail.get (d := ⟨b, c, m, n, t⟩) (k := "model") (by simp))
  have e4 := natField_of (n := n) path ho (TokenDetail.get (d := ⟨b, c, m, n, t⟩) (k := "token_count") (by simp))
  have e5 := strField_of (s := t.wire) path ho (TokenDetail.get (d := ⟨b, c, m, n, t⟩) (k := "token_type") (by simp))
  have hb : b ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  simp [TokenDetail.decode, e1, e2, e3, e4, e5, TokenType.ofWire_wire, hb, bind, Except.bind]

theorem decodeDetails_toJson (path : String) (ds : List TokenDetail) (hw : ∀ d ∈ ds, d.WellFormed) (i : Nat) :
    decodeDetails path i (ds.map TokenDetail.toJson) = .ok ds := by
  induction ds generalizing i with
  | nil => simp [decodeDetails, pure, Except.pure]
  | cons d ds ih =>
    have h1 := TokenDetail.decode_toJson (idxPath path i) d (hw d (by simp))
    have h2 := ih (fun x hx => hw x (by simp [hx])) (i + 1)
    simp [decodeDetails, h1, h2, bind, Except.bind, pure, Except.pure]

/-- **DECODING THEN ENCODING ROUND-TRIPS**: what `toJson` wrote for a well-formed usage decodes to that usage. -/
theorem decode_toJson (u : ReportedUsage) (hw : u.WellFormed) : decode u.toJson = .ok u := by
  obtain ⟨ds, t⟩ := u
  have ho : isObject (ReportedUsage.toJson ⟨ds, t⟩) = true := isObject_mkObj _
  have e1 : getField (ReportedUsage.toJson ⟨ds, t⟩) "copilot_usage" "token_details" =
      .ok (Json.arr (ds.map TokenDetail.toJson).toArray) :=
    getField_of _ ho (ReportedUsage.get (u := ⟨ds, t⟩) (k := "token_details") (by simp))
  have e2 := natField_of (n := t) "copilot_usage" ho (ReportedUsage.get (u := ⟨ds, t⟩) (k := "total_nano_aiu") (by simp))
  have e3 := decodeDetails_toJson detailsPath ds hw 0
  simp [decode, e1, e2, e3, Json.getArr?, bind, Except.bind, pure, Except.pure]

/-- **A response carrying the encoded usage reads as `reported`** (the response may hold other fields; here the one the
reader looks at is the one that matters: a response is an object, and its `copilot_usage` decodes). -/
theorem readResponse_wrapped (u : ReportedUsage) (hw : u.WellFormed) :
    readResponse (Json.mkObj [("copilot_usage", u.toJson)]) = .ok (.reported u) := by
  have ho := isObject_mkObj [("copilot_usage", u.toJson)]
  have h : (Json.mkObj [("copilot_usage", u.toJson)]).getObjVal? "copilot_usage" = .ok u.toJson :=
    Records.mkObj_get _ ["copilot_usage"] rfl (by decide) (by simp)
  simp [readResponse, ho, h, decode_toJson u hw, Functor.map, Except.map]

/-- **A response without `copilot_usage` is `unreported`, not an error and not zero.** -/
theorem readResponse_absent (resp : Json) (ho : isObject resp = true) (e : String)
    (h : resp.getObjVal? "copilot_usage" = .error e) : readResponse resp = .ok .unreported := by
  simp [readResponse, ho, h]

/-- A response that is not an object is refused. -/
theorem readResponse_notObject (resp : Json) (h : isObject resp = false) :
    readResponse resp = .error (.wrongType "$") := by
  simp [readResponse, h]

/-- **An unknown token type is refused, never ignored.** -/
theorem decode_unknownType (path : String) (j : Json) (b c n : Nat) (m t : String)
    (hb : natField j path "batch_size" = .ok b) (hc : natField j path "cost_per_batch" = .ok c)
    (hm : strField j path "model" = .ok m) (hn : natField j path "token_count" = .ok n)
    (ht : strField j path "token_type" = .ok t) (hu : TokenType.ofWire t = none) :
    TokenDetail.decode path j = .error (.unknownTokenType s!"{path}.token_type" t) := by
  simp [TokenDetail.decode, hb, hc, hm, hn, ht, hu, bind, Except.bind]

/-- **A batch of zero tokens is refused** (the recomputation would divide by it). -/
theorem decode_zeroBatch (path : String) (j : Json) (c n : Nat) (m t : String) (ty : TokenType)
    (hb : natField j path "batch_size" = .ok 0) (hc : natField j path "cost_per_batch" = .ok c)
    (hm : strField j path "model" = .ok m) (hn : natField j path "token_count" = .ok n)
    (ht : strField j path "token_type" = .ok t) (hu : TokenType.ofWire t = some ty) :
    TokenDetail.decode path j = .error (.zeroBatch s!"{path}.batch_size") := by
  simp [TokenDetail.decode, hb, hc, hm, hn, ht, hu, bind, Except.bind]

/-! ## The provider's total and the recomputation -/

/-- **The cost of the call is the provider's total**, in nano-AIU, as it wrote it. -/
def costNano (u : ReportedUsage) : Nat := u.totalNano

/-- One line recomputed: `token_count * cost_per_batch / batch_size`, in `Nat` (a floor division). -/
def detailNano (d : TokenDetail) : Nat := d.tokenCount * d.costPerBatch / d.batchSize

/-- **The line is exact** exactly when `batch_size` divides `token_count * cost_per_batch`: then no nano-AIU is lost. -/
def detailExact (d : TokenDetail) : Bool := d.tokenCount * d.costPerBatch % d.batchSize == 0

/-- **The recomputed total**: the sum of the lines. Exact integer arithmetic; where a line is not exact it is the floor
of that line, and `consistency` says so (`inexact`) instead of comparing. -/
def recomputedNano (u : ReportedUsage) : Nat := (u.details.map detailNano).sum

/-- Every line is exact. -/
def allExact (u : ReportedUsage) : Bool := u.details.all detailExact

theorem recomputedNano_cons (d : TokenDetail) (ds : List TokenDetail) (t : Nat) :
    recomputedNano ⟨d :: ds, t⟩ = detailNano d + recomputedNano ⟨ds, t⟩ := by
  simp [recomputedNano]

theorem recomputedNano_append (a b : List TokenDetail) (t : Nat) :
    recomputedNano ⟨a ++ b, t⟩ = recomputedNano ⟨a, t⟩ + recomputedNano ⟨b, t⟩ := by
  simp [recomputedNano, List.sum_append]

/-- **The recomputed total is the sum of the parts**, and does not depend on the provider's total. -/
theorem recomputedNano_eq_sum (u : ReportedUsage) : recomputedNano u = (u.details.map detailNano).sum := rfl

theorem recomputedNano_ignores_total (ds : List TokenDetail) (t t' : Nat) :
    recomputedNano ⟨ds, t⟩ = recomputedNano ⟨ds, t'⟩ := rfl

/-- **An exact line is exact**: `detailNano * batch_size = token_count * cost_per_batch`, nothing lost. -/
theorem detailNano_exact (d : TokenDetail) (h : detailExact d = true) :
    detailNano d * d.batchSize = d.tokenCount * d.costPerBatch := by
  simp only [detailExact, beq_iff_eq] at h
  unfold detailNano
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

/-- **An inexact line loses less than one nano-AIU**: `token_count * cost_per_batch < (detailNano + 1) * batch_size`. -/
theorem detailNano_lt (d : TokenDetail) (hb : 0 < d.batchSize) :
    d.tokenCount * d.costPerBatch < (detailNano d + 1) * d.batchSize := by
  unfold detailNano
  have := Nat.div_add_mod (d.tokenCount * d.costPerBatch) d.batchSize
  have := Nat.mod_lt (d.tokenCount * d.costPerBatch) hb
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm (d.tokenCount * d.costPerBatch / d.batchSize)]
  omega

/-- **The floor never exceeds the exact value**: `detailNano * batch_size ≤ token_count * cost_per_batch`. -/
theorem detailNano_le (d : TokenDetail) : detailNano d * d.batchSize ≤ d.tokenCount * d.costPerBatch :=
  Nat.div_mul_le_self _ _

/-- A line with a zero rate costs nothing exactly (a free class is a value the provider wrote, not an absence). -/
theorem detailNano_zero_rate (d : TokenDetail) (h : d.costPerBatch = 0) : detailNano d = 0 ∧ detailExact d = true := by
  simp [detailNano, detailExact, h]

/-! ## The verdict -/

/-- **Does the provider's total agree with its own parts?** `inexact`: some line is not whole in nano-AIU, so the
recomputation is a floor and no equality is claimed. -/
inductive Consistency where
  | agrees
  | differs (total recomputed : Nat)
  | inexact (total recomputed : Nat)
  deriving DecidableEq, Repr

def consistency (u : ReportedUsage) : Consistency :=
  if allExact u then
    if costNano u = recomputedNano u then .agrees else .differs (costNano u) (recomputedNano u)
  else .inexact (costNano u) (recomputedNano u)

/-- **`agrees` iff every line is exact and the two totals are equal**: an inexact usage never agrees. -/
theorem consistency_agrees_iff (u : ReportedUsage) :
    consistency u = .agrees ↔ allExact u = true ∧ costNano u = recomputedNano u := by
  unfold consistency
  by_cases h1 : allExact u = true <;> by_cases h2 : costNano u = recomputedNano u <;> simp [h1, h2]

/-- **When every line is exact, `agrees` iff the provider's total equals the recomputed one.** -/
theorem consistency_agrees_exact (u : ReportedUsage) (h : allExact u = true) :
    consistency u = .agrees ↔ costNano u = recomputedNano u := by
  rw [consistency_agrees_iff]; simp [h]

theorem consistency_differs (u : ReportedUsage) (h : allExact u = true) (hn : costNano u ≠ recomputedNano u) :
    consistency u = .differs (costNano u) (recomputedNano u) := by
  simp [consistency, h, hn]

theorem consistency_inexact (u : ReportedUsage) (h : allExact u = false) :
    consistency u = .inexact (costNano u) (recomputedNano u) := by
  simp [consistency, h]

/-! ## The cost of a call, and the unit -/

/-- Why a reported cost cannot be taken: the response did not report one. -/
inductive CostError where
  | unreported
  deriving DecidableEq, Repr

/-- **The cost function `reported`** (decision 0071 §2): the provider's total for a reported call; for an unreported
call, the error `unreported`. It never prices a call at zero. -/
def costOfReading : Reading → Except CostError Nat
  | .unreported => .error .unreported
  | .reported u => .ok (costNano u)

/-- **An unreported call is refused**, not accounted. -/
theorem unreported_refused : costOfReading .unreported = .error .unreported := rfl

/-- **An unreported call is never a cost**: there is no amount it could be `ok` at, `0` included. -/
theorem unreported_ne_ok (c : Nat) : costOfReading .unreported ≠ .ok c := by simp [costOfReading]

/-- A reported call costs exactly what the provider's total says. -/
theorem reported_ok (u : ReportedUsage) : costOfReading (.reported u) = .ok u.totalNano := rfl

/-- **Reported and unreported are different readings, whatever the total**: a reported zero is a value; absence is not. -/
theorem reported_ne_unreported (u : ReportedUsage) : Reading.reported u ≠ Reading.unreported := by simp

/-- **Picodollars per nano-AIU: 10.** One AI credit (one AIU) is 0.01 USD = 10^10 picodollars and is 10^9 nano-AIU, so one
nano-AIU is 10 picodollars. A unit of the provider's credit, not a price of any model. -/
def picoPerNano : Nat := 10

/-- A nano-AIU amount in picodollars (`Spend.Pico`, 1 USD = 10^12): an exact multiplication. -/
def toPico (nano : Nat) : Nat := nano * picoPerNano

theorem toPico_exact (n : Nat) : toPico n / picoPerNano = n ∧ toPico n % picoPerNano = 0 := by
  simp [toPico, picoPerNano]

theorem toPico_add (a b : Nat) : toPico (a + b) = toPico a + toPico b := by
  simp [toPico, Nat.add_mul]

theorem toPico_mono {a b : Nat} (h : a ≤ b) : toPico a ≤ toPico b := by
  simp only [toPico]; exact Nat.mul_le_mul_right _ h

theorem toPico_injective {a b : Nat} (h : toPico a = toPico b) : a = b := by
  simp only [toPico, picoPerNano] at h; omega

/-- The reported cost of a call in picodollars. -/
def costPico (u : ReportedUsage) : Nat := toPico (costNano u)

/-! ## Non-vacuity: the real call and the cases around it -/

/-- The rates of the measured model: 150 credits per million input tokens, 7.5 cached, 750 output (nano-AIU per 10^6). -/
def rateIn : Nat := 150000000000
def rateCacheRead : Nat := 7500000000
def rateOut : Nat := 750000000000

private def line (ty : TokenType) (rate count : Nat) : TokenDetail := ⟨1000000, rate, "M", count, ty⟩

/-- **Example 1, measured**: 35 input and 16 output tokens, `total_nano_aiu` 17250000 = 35*150e9/1e6 + 16*750e9/1e6. -/
def callMeasured : ReportedUsage :=
  ⟨[line .input rateIn 35, line .cacheRead rateCacheRead 0, line .cacheWrite 0 0, line .output rateOut 16], 17250000⟩

/-- **Example 2** (same rates; a cached prompt): 100 input, 1000 cache_read, 10 output = 15000000 + 7500000 + 7500000. -/
def callCached : ReportedUsage :=
  ⟨[line .input rateIn 100, line .cacheRead rateCacheRead 1000, line .output rateOut 10], 30000000⟩

/-- **Example 3** (same rates; a total that does not match its parts): the provider's total is one nano-AIU high. -/
def callDiffers : ReportedUsage := ⟨callMeasured.details, 17250001⟩

/-- A line that is not whole in nano-AIU: one token at 1 nano-AIU per million. -/
def callInexact : ReportedUsage := ⟨[⟨1000000, 1, "M", 1, .input⟩], 0⟩

example : recomputedNano callMeasured = 17250000 := by decide
example : allExact callMeasured = true := by decide
example : consistency callMeasured = .agrees := by decide
example : costNano callMeasured = 17250000 := by decide
example : costPico callMeasured = 172500000 := by decide
example : recomputedNano callCached = 30000000 := by decide
example : consistency callCached = .agrees := by decide
example : consistency callDiffers = .differs 17250001 17250000 := by decide
example : consistency callInexact = .inexact 0 0 := by decide
example : consistency callInexact ≠ .agrees := by decide
example : callMeasured.WellFormed := by
  intro d hd; simp [callMeasured, line] at hd
  rcases hd with h | h | h | h <;> subst h <;> simp [TokenDetail.WellFormed]

end LungSpec.ReportedUsage
