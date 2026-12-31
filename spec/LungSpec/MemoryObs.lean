import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.MemoryWire
import LungSpec.MemoryRun
import LungSpec.Codec

/-! # MemoryObs: the typed record of one provider call (S1; spec, unwired)

`MemoryWire` is the wire protocol (`lung-memory/1`). This module is the typed OBSERVATION of one provider call (`kind := "memory.call"`), written to the journal as a pure record of what happened:
which operation (`recall | search | retain`), which bank, the SETTLED outcome (`found | empty | unavailable | retained`), the closed reason word when unavailable, the provider's retention attestation
(`attested | unattested | none` when no reply was received), the record count, the reply byte count, the elapsed milliseconds, and the reported cost in picodollars (`none` when unreported, never zero).

* **Fail-closed decoder** (`ofJson`): an unknown word, a missing field, a wrong type, a `reason` present with a non-`unavailable` outcome, an `unavailable` outcome with no `reason`, a record-count mismatch,
  or a `costPico` that is not a decimal string is each a typed `Refusal`: nothing is defaulted.
* **Settled outcome, never raw**: `obsOf` / `obsOfRetain` take the settled outcome that lung acted on, the raw reply, and the measured `ms` and `bytes` as inputs; if ZDR or the scope check rejected a
  raw `found`, the observation records `unavailable` with the refusal's reason (`obsOf_outcome`).
* **No provider prose**: `Obs` has no `detail`, `text`, `source`, `id`, or `date` field (`detail_not_copied`).

**Unwired**: nothing in `impl/` or `LungSpec.TelemetryEvent` imports this module yet. Pure: no I/O, no heuristic, no numeric limit. -/

open LeanJson.Compat

namespace LungSpec.MemoryObs
open LungSpec.Records (mkObj_get)
open LungSpec.MemoryWire (Reason Attestation Outcome RetainOutcome RecallReply RetainReply)

/-- The fixed journal record kind for one provider call. -/
def kind : String := "memory.call"

/-- Which provider operation was called. -/
inductive Op where
  | recall | search | retain
  deriving DecidableEq, Repr

/-- The settled outcome of the call. -/
inductive Out where
  | found | empty | unavailable | retained
  deriving DecidableEq, Repr

/-- The provider's retention claim, or `none` when no reply was received. -/
inductive Retention where
  | attested | unattested | none
  deriving DecidableEq, Repr

/-- Typed record of one provider call. No field holds provider prose (`detail`, `text`, `source`, `id`, `date`). -/
structure Obs where
  op : Op
  bank : String
  outcome : Out
  reason : Option Reason.Kind
  retention : Retention
  records : Nat
  bytes : Nat
  ms : Nat
  costPico : Option String
  deriving DecidableEq, Repr

def Op.word : Op → String
  | .recall => "recall"
  | .search => "search"
  | .retain => "retain"

def Op.ofWord? : String → Option Op
  | "recall" => some .recall
  | "search" => some .search
  | "retain" => some .retain
  | _ => Option.none

def Out.word : Out → String
  | .found => "found"
  | .empty => "empty"
  | .unavailable => "unavailable"
  | .retained => "retained"

def Out.ofWord? : String → Option Out
  | "found" => some .found
  | "empty" => some .empty
  | "unavailable" => some .unavailable
  | "retained" => some .retained
  | _ => Option.none

def Retention.word : Retention → String
  | .attested => "attested"
  | .unattested => "unattested"
  | .none => "none"

def Retention.ofWord? : String → Option Retention
  | "attested" => some .attested
  | "unattested" => some .unattested
  | "none" => some .none
  | _ => Option.none

def Retention.ofAttestation : Attestation → Retention
  | .attested => .attested
  | .unattested => .unattested

/-- A decimal string: non-empty, ASCII digits only. -/
def isDecimal (s : String) : Bool := !s.toList.isEmpty && s.toList.all Char.isDigit

/-- Well-formedness of an `Obs` for JSON round-trip: `reason` iff `unavailable`, `records > 0` iff `found`, and `costPico` absent or decimal. -/
def Obs.wf (o : Obs) : Prop :=
  (o.outcome = .unavailable ↔ o.reason.isSome) ∧
  (0 < o.records ↔ o.outcome = .found) ∧
  (match o.costPico with | some c => isDecimal c = true | none => True)

/-- Why a JSON value is not a valid `Obs`: typed, fail-closed, nothing defaulted. -/
inductive Refusal where
  | notObject
  | missing (field : String)
  | wrongType (field : String)
  | badKind (got : String)
  | unknownOp (word : String)
  | unknownOutcome (word : String)
  | unknownReason (word : String)
  | unknownRetention (word : String)
  | reasonWithoutUnavailable
  | missingReasonForUnavailable
  | recordsMismatch
  | badDecimal (field : String)
  deriving DecidableEq, Repr

def Obs.fields (o : Obs) : List (String × Json) :=
  [ ("kind", Json.str kind)
  , ("op", Json.str o.op.word)
  , ("bank", Json.str o.bank)
  , ("outcome", Json.str o.outcome.word)
  , ("reason", match o.reason with | some r => Json.str r.word | none => Json.null)
  , ("retention", Json.str o.retention.word)
  , ("records", (o.records : Json))
  , ("bytes", (o.bytes : Json))
  , ("ms", (o.ms : Json))
  , ("costPico", match o.costPico with | some c => Json.str c | none => Json.null)
  ]

def Obs.keys : List String :=
  ["kind", "op", "bank", "outcome", "reason", "retention", "records", "bytes", "ms", "costPico"]

def Obs.toJson (o : Obs) : Json := Json.mkObj o.fields

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .error _ => .error (.missing k)
  | .ok (.str s) => .ok s
  | .ok _ => .error (.wrongType k)

private def reqNat (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .error _ => .error (.missing k)
  | .ok v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

private def reqOptStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ => .error (.missing k)
  | .ok .null => .ok Option.none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error (.wrongType k)

private def reqCost (j : Json) (k : String) : Except Refusal (Option String) :=
  match reqOptStr j k with
  | .error e => .error e
  | .ok Option.none => .ok Option.none
  | .ok (some s) => if isDecimal s then .ok (some s) else .error (.badDecimal k)

private def checkReason (outcome : Out) (reason : Option Reason.Kind) : Except Refusal Unit :=
  match outcome, reason with
  | .unavailable, Option.none => .error .missingReasonForUnavailable
  | .found, some _ | .empty, some _ | .retained, some _ => .error .reasonWithoutUnavailable
  | _, _ => .ok ()

private def checkRecords (outcome : Out) (records : Nat) : Except Refusal Unit :=
  match outcome, records with
  | .found, 0 => .error .recordsMismatch
  | .empty, _ + 1 | .unavailable, _ + 1 | .retained, _ + 1 => .error .recordsMismatch
  | _, _ => .ok ()

private def decodeObj (j : Json) : Except Refusal Unit :=
  match j with
  | .obj _ => .ok ()
  | _ => .error .notObject

private def decodeKind (j : Json) : Except Refusal Unit :=
  match reqStr j "kind" with
  | .error e => .error e
  | .ok kd => if kd == kind then .ok () else .error (.badKind kd)

private def decodeOp (j : Json) : Except Refusal Op :=
  match reqStr j "op" with
  | .error e => .error e
  | .ok w => match Op.ofWord? w with | some x => .ok x | Option.none => .error (.unknownOp w)

private def decodeOutcome (j : Json) : Except Refusal Out :=
  match reqStr j "outcome" with
  | .error e => .error e
  | .ok w => match Out.ofWord? w with | some x => .ok x | Option.none => .error (.unknownOutcome w)

private def decodeReason (j : Json) : Except Refusal (Option Reason.Kind) :=
  match reqOptStr j "reason" with
  | .error e => .error e
  | .ok Option.none => .ok Option.none
  | .ok (some w) => match Reason.ofWord? w with | some r => .ok (some r) | Option.none => .error (.unknownReason w)

private def decodeRetention (j : Json) : Except Refusal Retention :=
  match reqStr j "retention" with
  | .error e => .error e
  | .ok w => match Retention.ofWord? w with | some x => .ok x | Option.none => .error (.unknownRetention w)

/-- Fail-closed decoder for `Obs`. -/
def Obs.ofJson (j : Json) : Except Refusal Obs :=
  match decodeObj j with
  | .error e => .error e
  | .ok () => match decodeKind j with
    | .error e => .error e
    | .ok () => match decodeOp j with
      | .error e => .error e
      | .ok op => match reqStr j "bank" with
        | .error e => .error e
        | .ok bank => match decodeOutcome j with
          | .error e => .error e
          | .ok outcome => match decodeReason j with
            | .error e => .error e
            | .ok reason => match checkReason outcome reason with
              | .error e => .error e
              | .ok () => match decodeRetention j with
                | .error e => .error e
                | .ok retention => match reqNat j "records" with
                  | .error e => .error e
                  | .ok records => match reqNat j "bytes" with
                    | .error e => .error e
                    | .ok bytes => match reqNat j "ms" with
                      | .error e => .error e
                      | .ok ms => match checkRecords outcome records with
                        | .error e => .error e
                        | .ok () => match reqCost j "costPico" with
                          | .error e => .error e
                          | .ok costPico => .ok { op, bank, outcome, reason, retention, records, bytes, ms, costPico }

/-! ## Building an observation from the settled outcome and raw reply -/

def Out.ofOutcome : Outcome → Out
  | .found _ => .found
  | .empty => .empty
  | .unavailable _ => .unavailable

def Out.ofRetainOutcome : RetainOutcome → Out
  | .retained _ => .retained
  | .unavailable _ => .unavailable

def retentionOf (settled : Outcome) (a : Attestation) : Retention :=
  match settled with
  | .unavailable .transport | .unavailable .timeout => .none
  | _ => Retention.ofAttestation a

def retentionOfRetain (settled : RetainOutcome) (a : Attestation) : Retention :=
  match settled with
  | .unavailable .transport | .unavailable .timeout => .none
  | _ => Retention.ofAttestation a

/-- Format an optional S6 `cost_pico` natural number as an optional decimal string (`none` stays `none`, never `"0"`). -/
def costPicoOf : Option Nat → Option String := Option.map Nat.repr

/-- Build an `Obs` for a recall or search call from the settled outcome, raw reply, and measured `ms` and `bytes`. -/
def obsOf (op : Op) (bank : String) (settled : Outcome) (raw : RecallReply)
    (ms bytes : Nat) (costPico : Option String := Option.none) : Obs :=
  let (outcome, reason, records) := match settled with
    | .found rs => (.found, Option.none, rs.length)
    | .empty => (.empty, Option.none, 0)
    | .unavailable r => (.unavailable, some r.kind, 0)
  { op
    bank
    outcome
    reason
    retention := retentionOf settled raw.retention
    records
    bytes
    ms
    costPico }

/-- Build an `Obs` for a retain call from the settled outcome, raw reply, and measured `ms` and `bytes`. -/
def obsOfRetain (bank : String) (settled : RetainOutcome) (raw : RetainReply)
    (ms bytes : Nat) (costPico : Option String := Option.none) : Obs :=
  let (outcome, reason) := match settled with
    | .retained _ => (.retained, Option.none)
    | .unavailable r => (.unavailable, some r.kind)
  { op := .retain
    bank
    outcome
    reason
    retention := retentionOfRetain settled raw.retention
    records := 0
    bytes
    ms
    costPico }

/-- Build an `Obs` from an S6 `RecallCostReply`, forwarding `raw.costPico` into `Obs.costPico` (`none` when unreported, never `"0"`). -/
def obsOfCost (op : Op) (bank : String) (settled : Outcome) (raw : MemoryWire.RecallCostReply)
    (ms bytes : Nat) : Obs :=
  obsOf op bank settled raw.reply ms bytes (costPicoOf raw.costPico)

/-- Build an `Obs` from an S6 `RetainCostReply`, forwarding `raw.costPico` into `Obs.costPico` (`none` when unreported, never `"0"`). -/
def obsOfRetainCost (bank : String) (settled : RetainOutcome) (raw : MemoryWire.RetainCostReply)
    (ms bytes : Nat) : Obs :=
  obsOfRetain bank settled raw.reply ms bytes (costPicoOf raw.costPico)

/-- Build an `Obs` from an S6 `ScoredRecallReply`, forwarding `raw.costPico` into `Obs.costPico` (`none` when unreported, never `"0"`). -/
def obsOfScored (op : Op) (bank : String) (settled : Outcome) (raw : MemoryWire.ScoredRecallReply)
    (ms bytes : Nat) : Obs :=
  obsOf op bank settled ⟨.empty, raw.retention⟩ ms bytes (costPicoOf raw.costPico)

private def recallCostReplyOf : Except String String → MemoryWire.RecallCostReply
  | .ok body =>
    match Json.parse body with
    | .ok j => MemoryWire.decodeWithCost j
    | .error _ => ⟨⟨.unavailable .malformed, .unattested⟩, Option.none⟩
  | .error e => ⟨⟨.unavailable (MemoryRun.reasonOfError e), .unattested⟩, Option.none⟩

private def retainCostReplyOf : Except String String → MemoryWire.RetainCostReply
  | .ok body =>
    match Json.parse body with
    | .ok j => MemoryWire.decodeRetainWithCost j
    | .error _ => ⟨⟨.unavailable .malformed, .unattested⟩, Option.none⟩
  | .error e => ⟨⟨.unavailable (MemoryRun.reasonOfError e), .unattested⟩, Option.none⟩

/-- Build an `Obs` from a wire request body, the raw transport result (`Except String String`), and elapsed `ms`,
using `zdr` and `banks` to record the settled outcome (`MemoryWire.settle` / `settleRetain`) and S6 `cost_pico`. -/
def obsOfCall (zdr : Bool) (banks : List String) (reqBody : String) (res : Except String String) (ms : Nat) : Option Obs := do
  let reqJson ← (Json.parse reqBody).toOption
  let req ← MemoryWire.Request.ofJson reqJson
  -- A recovery may be stricter than the current profile.
  let zdr := zdr || MemoryWire.requiresZdr reqJson
  let bytes := match res with | .ok body => body.utf8ByteSize | .error _ => 0
  match req with
  | .recallTask _ bs =>
    let raw := recallCostReplyOf res
    let settled := MemoryWire.settle zdr banks raw.reply
    some (obsOfCost .recall (bs.headD "") settled raw ms bytes)
  | .search _ bs =>
    let raw := recallCostReplyOf res
    let settled := MemoryWire.settle zdr banks raw.reply
    some (obsOfCost .search (bs.headD "") settled raw ms bytes)
  | .retain bank _ _ =>
    let raw := retainCostReplyOf res
    let settled := MemoryWire.settleRetain zdr raw.reply
    some (obsOfRetainCost bank settled raw ms bytes)

/-- Build the journal `Entry` (`.record MemoryObs.kind obs.toJson.compress`) for one provider call, or `none` if `reqBody` is not a wire `Request`. -/
def obsEntryOfCall (zdr : Bool) (banks : List String) (reqBody : String) (res : Except String String) (ms : Nat) : Option LungSpec.Entry :=
  (obsOfCall zdr banks reqBody res ms).map fun o => .record kind o.toJson.compress

/-! ## Theorems -/

theorem Op.ofWord_word (x : Op) : Op.ofWord? x.word = some x := by cases x <;> rfl
theorem Out.ofWord_word (x : Out) : Out.ofWord? x.word = some x := by cases x <;> rfl
theorem Retention.ofWord_word (x : Retention) : Retention.ofWord? x.word = some x := by cases x <;> rfl

private theorem obs_get {o : Obs} {k : String} {v : Json} (hm : (k, v) ∈ o.fields) :
    o.toJson.getObjVal? k = .ok v :=
  mkObj_get o.fields Obs.keys rfl (by decide +kernel) hm

private theorem checkReason_ok (outcome : Out) (reason : Option Reason.Kind) :
    checkReason outcome reason = .ok () ↔ (outcome = .unavailable ↔ reason.isSome) := by
  cases outcome <;> cases reason <;> simp [checkReason]

private theorem checkRecords_ok (outcome : Out) (records : Nat) :
    checkRecords outcome records = .ok () ↔ (0 < records ↔ outcome = .found) := by
  cases outcome <;> cases records <;> simp [checkRecords]

/-- Every decoded observation is well formed (`reason` iff `unavailable`, `records > 0` iff `found`, and `costPico` absent or decimal). -/
theorem ofJson_wf (j : Json) (o : Obs) (h : Obs.ofJson j = .ok o) : o.wf := by
  unfold Obs.ofJson at h
  cases h1 : decodeObj j with | error e => simp [h1] at h | ok u =>
  cases h2 : decodeKind j with | error e => simp [h1, h2] at h | ok u2 =>
  cases h3 : decodeOp j with | error e => simp [h1, h2, h3] at h | ok op =>
  cases h4 : reqStr j "bank" with | error e => simp [h1, h2, h3, h4] at h | ok bank =>
  cases h5 : decodeOutcome j with | error e => simp [h1, h2, h3, h4, h5] at h | ok outcome =>
  cases h6 : decodeReason j with | error e => simp [h1, h2, h3, h4, h5, h6] at h | ok reason =>
  cases h7 : checkReason outcome reason with | error e => simp [h1, h2, h3, h4, h5, h6, h7] at h | ok u7 =>
  cases h8 : decodeRetention j with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8] at h | ok ret =>
  cases h9 : reqNat j "records" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h | ok recs =>
  cases h10 : reqNat j "bytes" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at h | ok bytes =>
  cases h11 : reqNat j "ms" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h | ok ms =>
  cases h12 : checkRecords outcome recs with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h | ok u12 =>
  cases h13 : reqCost j "costPico" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at h | ok cost =>
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Except.ok.injEq] at h
  subst h
  refine ⟨(checkReason_ok outcome reason).1 h7, (checkRecords_ok outcome recs).1 h12, ?_⟩
  unfold reqCost at h13
  cases h14 : reqOptStr j "costPico" with
  | error e => simp [h14] at h13
  | ok opt =>
    simp only [h14] at h13
    cases opt with
    | none => simp at h13; subst h13; trivial
    | some s =>
      simp only at h13
      split at h13
      · simp at h13; subst h13; assumption
      · simp at h13

/-- **Round trip**: any well-formed `Obs` encodes and decodes back identically. -/
theorem ofJson_toJson (o : Obs) (hwf : o.wf) : Obs.ofJson o.toJson = .ok o := by
  obtain ⟨hrsn, hrec, hcost⟩ := hwf
  have hk : decodeKind o.toJson = .ok () := by
    have hg := obs_get (o := o) (k := "kind") (v := Json.str kind) (by simp [Obs.fields])
    simp [decodeKind, reqStr, hg]
  have hop : decodeOp o.toJson = .ok o.op := by
    have hg := obs_get (o := o) (k := "op") (v := Json.str o.op.word) (by simp [Obs.fields])
    simp [decodeOp, reqStr, hg, Op.ofWord_word]
  have hbank : reqStr o.toJson "bank" = .ok o.bank := by
    have hg := obs_get (o := o) (k := "bank") (v := Json.str o.bank) (by simp [Obs.fields])
    simp [reqStr, hg]
  have hout : decodeOutcome o.toJson = .ok o.outcome := by
    have hg := obs_get (o := o) (k := "outcome") (v := Json.str o.outcome.word) (by simp [Obs.fields])
    simp [decodeOutcome, reqStr, hg, Out.ofWord_word]
  have hret : decodeRetention o.toJson = .ok o.retention := by
    have hg := obs_get (o := o) (k := "retention") (v := Json.str o.retention.word) (by simp [Obs.fields])
    simp [decodeRetention, reqStr, hg, Retention.ofWord_word]
  have hrecs : reqNat o.toJson "records" = .ok o.records := by
    have hg := obs_get (o := o) (k := "records") (v := (o.records : Json)) (by simp [Obs.fields])
    simp [reqNat, hg, LungSpec.getNat_coe]
  have hbytes : reqNat o.toJson "bytes" = .ok o.bytes := by
    have hg := obs_get (o := o) (k := "bytes") (v := (o.bytes : Json)) (by simp [Obs.fields])
    simp [reqNat, hg, LungSpec.getNat_coe]
  have hms : reqNat o.toJson "ms" = .ok o.ms := by
    have hg := obs_get (o := o) (k := "ms") (v := (o.ms : Json)) (by simp [Obs.fields])
    simp [reqNat, hg, LungSpec.getNat_coe]
  have hrsn_dec : decodeReason o.toJson = .ok o.reason := by
    have hg := obs_get (o := o) (k := "reason") (v := match o.reason with | some r => Json.str r.word | none => Json.null) (by simp [Obs.fields])
    cases hr : o.reason with
    | none => simp [hr] at hg; simp [decodeReason, reqOptStr, hg]
    | some r => simp [hr] at hg; simp [decodeReason, reqOptStr, hg, MemoryWire.Reason.ofWord_word]
  have hcost_dec : reqCost o.toJson "costPico" = .ok o.costPico := by
    have hg := obs_get (o := o) (k := "costPico") (v := match o.costPico with | some c => Json.str c | none => Json.null) (by simp [Obs.fields])
    cases hc : o.costPico with
    | none => simp [hc] at hg; simp [reqCost, reqOptStr, hg]
    | some c =>
      simp only [hc] at hcost
      simp [hc] at hg
      simp [reqCost, reqOptStr, hg, hcost]
  have hobj : decodeObj o.toJson = .ok () := rfl
  have hcons_rsn : checkReason o.outcome o.reason = .ok () := (checkReason_ok o.outcome o.reason).2 hrsn
  have hcons_rec : checkRecords o.outcome o.records = .ok () := (checkRecords_ok o.outcome o.records).2 hrec
  unfold Obs.ofJson
  simp only [hobj, hk, hop, hbank, hout, hrsn_dec, hcons_rsn, hret, hrecs, hbytes, hms, hcons_rec, hcost_dec]

/-- **`reason` is present if and only if `outcome = .unavailable`** on any decoded observation. -/
theorem reason_iff_unavailable (j : Json) (o : Obs) (h : Obs.ofJson j = .ok o) :
    o.outcome = .unavailable ↔ o.reason.isSome := by
  unfold Obs.ofJson at h
  cases h1 : decodeObj j with | error e => simp [h1] at h | ok u =>
  cases h2 : decodeKind j with | error e => simp [h1, h2] at h | ok u2 =>
  cases h3 : decodeOp j with | error e => simp [h1, h2, h3] at h | ok op =>
  cases h4 : reqStr j "bank" with | error e => simp [h1, h2, h3, h4] at h | ok bank =>
  cases h5 : decodeOutcome j with | error e => simp [h1, h2, h3, h4, h5] at h | ok outcome =>
  cases h6 : decodeReason j with | error e => simp [h1, h2, h3, h4, h5, h6] at h | ok reason =>
  cases h7 : checkReason outcome reason with | error e => simp [h1, h2, h3, h4, h5, h6, h7] at h | ok u7 =>
  cases h8 : decodeRetention j with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8] at h | ok ret =>
  cases h9 : reqNat j "records" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h | ok recs =>
  cases h10 : reqNat j "bytes" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at h | ok bytes =>
  cases h11 : reqNat j "ms" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h | ok ms =>
  cases h12 : checkRecords outcome recs with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h | ok u12 =>
  cases h13 : reqCost j "costPico" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at h | ok cost =>
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Except.ok.injEq] at h
  subst h
  exact (checkReason_ok outcome reason).1 h7

/-- **`obsOf` records the settled outcome**, never a different one (even if ZDR or scope rejected a raw `found`). -/
theorem obsOf_outcome (op : Op) (bank : String) (settled : Outcome) (raw : RecallReply)
    (ms bytes : Nat) (costPico : Option String) :
    (obsOf op bank settled raw ms bytes costPico).outcome = Out.ofOutcome settled := by
  cases settled <;> rfl

/-- **`obsOfRetain` records the settled outcome**, never a different one. -/
theorem obsOfRetain_outcome (bank : String) (settled : RetainOutcome) (raw : RetainReply)
    (ms bytes : Nat) (costPico : Option String) :
    (obsOfRetain bank settled raw ms bytes costPico).outcome = Out.ofRetainOutcome settled := by
  cases settled <;> rfl

/-- **`records > 0` iff `outcome = .found`** on any decoded observation. -/
theorem records_found (j : Json) (o : Obs) (h : Obs.ofJson j = .ok o) :
    0 < o.records ↔ o.outcome = .found := by
  unfold Obs.ofJson at h
  cases h1 : decodeObj j with | error e => simp [h1] at h | ok u =>
  cases h2 : decodeKind j with | error e => simp [h1, h2] at h | ok u2 =>
  cases h3 : decodeOp j with | error e => simp [h1, h2, h3] at h | ok op =>
  cases h4 : reqStr j "bank" with | error e => simp [h1, h2, h3, h4] at h | ok bank =>
  cases h5 : decodeOutcome j with | error e => simp [h1, h2, h3, h4, h5] at h | ok outcome =>
  cases h6 : decodeReason j with | error e => simp [h1, h2, h3, h4, h5, h6] at h | ok reason =>
  cases h7 : checkReason outcome reason with | error e => simp [h1, h2, h3, h4, h5, h6, h7] at h | ok u7 =>
  cases h8 : decodeRetention j with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8] at h | ok ret =>
  cases h9 : reqNat j "records" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at h | ok recs =>
  cases h10 : reqNat j "bytes" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at h | ok bytes =>
  cases h11 : reqNat j "ms" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h | ok ms =>
  cases h12 : checkRecords outcome recs with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h | ok u12 =>
  cases h13 : reqCost j "costPico" with | error e => simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at h | ok cost =>
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Except.ok.injEq] at h
  subst h
  exact (checkRecords_ok outcome recs).1 h12

/-- **An absent cost stays `none`**, never `"0"` or `0`. -/
theorem cost_absent_not_zero (op : Op) (bank : String) (settled : Outcome) (raw : RecallReply) (ms bytes : Nat) :
    (obsOf op bank settled raw ms bytes Option.none).costPico = Option.none := rfl

/-- **`obsOfCost` forwards the reply's `costPico`** (or `none` when unreported). -/
theorem obsOf_cost (op : Op) (bank : String) (settled : Outcome) (raw : MemoryWire.RecallCostReply)
    (ms bytes : Nat) :
    (obsOfCost op bank settled raw ms bytes).costPico = raw.costPico.map Nat.repr := rfl

/-- **`obsOfRetainCost` forwards the reply's `costPico`** (or `none` when unreported). -/
theorem obsOfRetain_cost (bank : String) (settled : RetainOutcome) (raw : MemoryWire.RetainCostReply)
    (ms bytes : Nat) :
    (obsOfRetainCost bank settled raw ms bytes).costPico = raw.costPico.map Nat.repr := rfl

/-- **`obsOfScored` forwards the reply's `costPico`** (or `none` when unreported). -/
theorem obsOfScored_cost (op : Op) (bank : String) (settled : Outcome) (raw : MemoryWire.ScoredRecallReply)
    (ms bytes : Nat) :
    (obsOfScored op bank settled raw ms bytes).costPico = raw.costPico.map Nat.repr := rfl

/-- **Unreported cost on a `RecallCostReply` stays `none`**, never `"0"`. -/
theorem obsOfCost_unreported_not_zero (op : Op) (bank : String) (settled : Outcome) (raw : MemoryWire.RecallCostReply)
    (ms bytes : Nat) (h : raw.costPico = Option.none) :
    (obsOfCost op bank settled raw ms bytes).costPico = Option.none ∧
    (obsOfCost op bank settled raw ms bytes).costPico ≠ some "0" := by
  simp [obsOfCost, obsOf, costPicoOf, h]

/-- **Unreported cost on a `RetainCostReply` stays `none`**, never `"0"`. -/
theorem obsOfRetainCost_unreported_not_zero (bank : String) (settled : RetainOutcome) (raw : MemoryWire.RetainCostReply)
    (ms bytes : Nat) (h : raw.costPico = Option.none) :
    (obsOfRetainCost bank settled raw ms bytes).costPico = Option.none ∧
    (obsOfRetainCost bank settled raw ms bytes).costPico ≠ some "0" := by
  simp [obsOfRetainCost, obsOfRetain, costPicoOf, h]

/-- **Unreported cost on a `ScoredRecallReply` stays `none`**, never `"0"`. -/
theorem obsOfScored_unreported_not_zero (op : Op) (bank : String) (settled : Outcome) (raw : MemoryWire.ScoredRecallReply)
    (ms bytes : Nat) (h : raw.costPico = Option.none) :
    (obsOfScored op bank settled raw ms bytes).costPico = Option.none ∧
    (obsOfScored op bank settled raw ms bytes).costPico ≠ some "0" := by
  simp [obsOfScored, obsOf, costPicoOf, h]

private theorem parseDecimal_isDecimal (s : String) (n : Nat) (h : MemoryWire.parseDecimal? s = some n) :
    isDecimal s = true := by
  unfold MemoryWire.parseDecimal? at h
  split at h
  · rename_i hd; simpa [isDecimal, MemoryWire.isDecimal] using hd
  · simp at h

/-- **Reported `costPico` from `MemoryWire` is a valid decimal string** for `Obs.wf`. -/
theorem costPicoOf_wf (c : Option Nat) :
    match costPicoOf c with | some s => isDecimal s = true | none => True := by
  cases c with
  | none => trivial
  | some n => exact parseDecimal_isDecimal (Nat.repr n) n (MemoryWire.parseDecimal_repr n)

/-- **No provider prose can enter the observation**: two replies whose settled outcome and retention match (whatever `detail`, `text`, `source`, `id`, `date` the provider sent) produce the exact same `Obs`. -/
theorem detail_not_copied (op : Op) (bank : String) (settled : Outcome)
    (r1 r2 : RecallReply) (hret : r1.retention = r2.retention) (ms bytes : Nat) (costPico : Option String) :
    obsOf op bank settled r1 ms bytes costPico = obsOf op bank settled r2 ms bytes costPico := by
  simp [obsOf, retentionOf, hret]

/-! ## Non-vacuity witnesses: one per `op`, per `outcome`, and each refusal -/

private def obsRecallFound : Obs :=
  obsOf .recall "b1" (.found [⟨"b1", "i1", "secret prose", "s1", "d1"⟩]) ⟨.found [], .attested⟩ 42 512 (some "15000")

private def obsSearchEmpty : Obs :=
  obsOf .search "b1" .empty ⟨.empty, .unattested⟩ 12 64 Option.none

private def obsRecallUnavail : Obs :=
  obsOf .recall "b1" (.unavailable ⟨.scope, "unknown bank: b1"⟩) ⟨.unavailable ⟨.scope, "unknown bank: b1"⟩, .attested⟩ 18 96 Option.none

private def obsRetainOk : Obs :=
  obsOfRetain "b1" (.retained "id-1") ⟨.retained "id-1", .attested⟩ 25 48 (some "0")

-- Round trips (one per op and per outcome)
example : Obs.ofJson obsRecallFound.toJson = .ok obsRecallFound := rfl
example : Obs.ofJson obsSearchEmpty.toJson = .ok obsSearchEmpty := rfl
example : Obs.ofJson obsRecallUnavail.toJson = .ok obsRecallUnavail := rfl
example : Obs.ofJson obsRetainOk.toJson = .ok obsRetainOk := rfl

-- Settled outcome overrides raw reply (e.g. ZDR rejection of a raw found)
example : (obsOf .recall "b1" (.unavailable .retention) ⟨.found [⟨"b1", "i1", "t", "s", "d"⟩], .unattested⟩ 10 100 Option.none).outcome = .unavailable := rfl

-- S7: wiring S6 `cost_pico` into `obsOfCost` / `obsOfRetainCost` / `obsOfScored` (reported decimal vs unreported `none`, never `"0"`)
example : (obsOfCost .recall "b1" .empty ⟨⟨.empty, .attested⟩, some 15000⟩ 10 100).costPico = some "15000" := rfl
example : (obsOfCost .recall "b1" .empty ⟨⟨.empty, .attested⟩, Option.none⟩ 10 100).costPico = Option.none := rfl
example : (obsOfCost .recall "b1" .empty ⟨⟨.empty, .attested⟩, Option.none⟩ 10 100).costPico ≠ some "0" := by decide
example : (obsOfRetainCost "b1" (.retained "id-1") ⟨⟨.retained "id-1", .attested⟩, some 250⟩ 25 48).costPico = some "250" := rfl
example : (obsOfRetainCost "b1" (.retained "id-1") ⟨⟨.retained "id-1", .attested⟩, Option.none⟩ 25 48).costPico = Option.none := rfl
example : (obsOfScored .search "b1" .empty ⟨.empty, .unattested, some 900⟩ 12 64).costPico = some "900" := rfl
example : (obsOfScored .search "b1" .empty ⟨.empty, .unattested, Option.none⟩ 12 64).costPico = Option.none := rfl

-- Round-trip of an `obsOfCost` observation with reported cost
example : Obs.ofJson (obsOfCost .recall "b1" .empty ⟨⟨.empty, .attested⟩, some 15000⟩ 10 100).toJson =
    .ok (obsOfCost .recall "b1" .empty ⟨⟨.empty, .attested⟩, some 15000⟩ 10 100) := rfl

-- Provider detail is not copied
example : obsOf .recall "b1" (.unavailable ⟨.scope, "detail A"⟩) ⟨.unavailable ⟨.scope, "detail A"⟩, .attested⟩ 5 10 Option.none =
    obsOf .recall "b1" (.unavailable ⟨.scope, "detail B"⟩) ⟨.unavailable ⟨.scope, "detail B"⟩, .attested⟩ 5 10 Option.none := rfl

/-- **A non-wire request body produces no observation**. -/
theorem obsOfCall_bad_req (zdr : Bool) (banks : List String) (reqBody : String) (e : String)
    (h : Json.parse reqBody = .error e) (res : Except String String) (ms : Nat) :
    obsOfCall zdr banks reqBody res ms = Option.none := by
  simp [obsOfCall, h, Except.toOption]

/-- **Every `obsEntryOfCall` record carries `kind := "memory.call"`**. -/
theorem obsEntryOfCall_kind (zdr : Bool) (banks : List String) (reqBody : String) (res : Except String String) (ms : Nat)
    (e : LungSpec.Entry) (h : obsEntryOfCall zdr banks reqBody res ms = some e) :
    ∃ s, e = .record kind s := by
  unfold obsEntryOfCall at h
  cases h1 : obsOfCall zdr banks reqBody res ms with
  | none => simp [h1] at h
  | some o => simp [h1] at h; subst h; exact ⟨o.toJson.compress, rfl⟩

-- `obsOfCall` / `obsEntryOfCall` witnesses: recall ok with cost, transport error, ZDR rejection, retain ok
example : (obsOfCall false ["b1"] (MemoryWire.Request.recallTask "t" ["b1"]).toJson.compress
    (.ok (MemoryWire.RecallCostReply.toJson ⟨⟨.found [⟨"b1", "i1", "txt", "s1", "d1"⟩], .attested⟩, some 420⟩).compress) 17).map
    (fun o => (o.op, o.bank, o.outcome, o.retention, o.records)) =
    some (.recall, "b1", .found, .attested, 1) := by native_decide

example : (obsOfCall false ["b1"] (MemoryWire.Request.recallTask "t" ["b1"]).toJson.compress
    (.ok (MemoryWire.RecallCostReply.toJson ⟨⟨.found [⟨"b1", "i1", "txt", "s1", "d1"⟩], .attested⟩, some 420⟩).compress) 17).bind
    (·.costPico) = some "420" := by native_decide

example : (obsOfCall false ["b1"] (MemoryWire.Request.recallTask "t" ["b1"]).toJson.compress
    (.error "lung:timeout:-1:no data") 30000) =
    some ⟨.recall, "b1", .unavailable, some .timeout, .none, 0, 0, 30000, Option.none⟩ := by native_decide

example : (obsOfCall true ["b1"] (MemoryWire.Request.search "q" ["b1"]).toJson.compress
    (.ok (MemoryWire.RecallCostReply.toJson ⟨⟨.found [⟨"b1", "i1", "txt", "s1", "d1"⟩], .unattested⟩, Option.none⟩).compress) 12).map
    (fun o => (o.op, o.outcome, o.reason, o.retention, o.records)) =
    some (.search, .unavailable, some .retention, .unattested, 0) := by native_decide

example : (obsOfCall false ["b1"] (MemoryWire.Request.retain "b1" "txt" "k1").toJson.compress
    (.ok (MemoryWire.RetainCostReply.toJson ⟨⟨.retained "id-1", .attested⟩, some 99⟩).compress) 25).map
    (fun o => (o.op, o.bank, o.outcome, o.retention, o.costPico)) =
    some (.retain, "b1", .retained, .attested, some "99") := by native_decide

example : obsEntryOfCall false ["b1"] "not json" (.ok "{}") 1 = Option.none := by native_decide

-- Every refusal witness
example : Obs.ofJson (.str "x") = .error .notObject := rfl
example : Obs.ofJson (Json.mkObj []) = .error (.missing "kind") := rfl
example : Obs.ofJson (Json.mkObj [("kind", Json.num 1)]) = .error (.wrongType "kind") := rfl
example : Obs.ofJson (Json.mkObj [("kind", "other")]) = .error (.badKind "other") := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "delete")]) = .error (.unknownOp "delete") := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "ok")]) = .error (.unknownOutcome "ok") := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "unavailable"), ("reason", "bogus")]) = .error (.unknownReason "bogus") := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "found"), ("reason", "scope")]) = .error .reasonWithoutUnavailable := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "unavailable"), ("reason", Json.null)]) = .error .missingReasonForUnavailable := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "empty"), ("reason", Json.null), ("retention", "maybe")]) = .error (.unknownRetention "maybe") := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "found"), ("reason", Json.null), ("retention", "attested"), ("records", Json.num 0), ("bytes", Json.num 0), ("ms", Json.num 0), ("costPico", Json.null)]) = .error .recordsMismatch := rfl
example : Obs.ofJson (Json.mkObj [("kind", "memory.call"), ("op", "recall"), ("bank", "b"), ("outcome", "empty"), ("reason", Json.null), ("retention", "attested"), ("records", Json.num 0), ("bytes", Json.num 0), ("ms", Json.num 0), ("costPico", "1.5")]) = .error (.badDecimal "costPico") := rfl

end LungSpec.MemoryObs
